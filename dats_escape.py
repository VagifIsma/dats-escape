"""DatsEscape. Командное прохождение лабиринта и эвакуация."""

import argparse
from collections import Counter, deque
from contextlib import contextmanager
from datetime import datetime
from email.utils import parsedate_to_datetime
import getpass
from hashlib import sha256
import heapq
from http.client import HTTPConnection, HTTPException, HTTPSConnection
import json
import logging
import math
import os
from pathlib import Path
import re
import sys
import time
from urllib.parse import urlsplit


SERVERS = {
    "test": "https://games-test.datsteam.dev",
    "prod": "https://games.datsteam.dev",
}
TEAM_REQUESTS_PER_SECOND = 5
UI_REQUESTS_RESERVED = 2
BOT_REQUESTS_PER_SECOND = TEAM_REQUESTS_PER_SECOND - UI_REQUESTS_RESERVED
CODENAME = "ESCAPE"
VERSION = "8.6-escape"
TURN_SEPARATOR = "-" * 64
SCORE_REFRESH_SECONDS = 12
SCORE_TOTAL = re.compile(r"\bpoints\s+\(total\s+(\d+)\)", re.IGNORECASE)
SCORE_CHANGE = re.compile(r"(?:\+(\d+)\s+points\b|\bpoints penalty\s*-(\d+))", re.IGNORECASE)

DIRECTIONS = {"up": (0, -1), "right": (1, 0), "down": (0, 1), "left": (-1, 0)}
VEC_TO_DIR = {v: k for k, v in DIRECTIONS.items()}
OPPOSITE = {"up": "down", "down": "up", "left": "right", "right": "left"}
GEAR_ICONS = {"boots": "👢", "belt": "🎒", "cap": "🧢", "armor": "🛡️"}
KNOWN_ARENA_KEYS = {
    "roundId", "turnNo", "nextTurnIn", "waitingForPlayers", "mice", "enemy",
    "cells", "walls", "coins", "cheese", "bags", "boots", "belts", "armors",
    "caps", "traps", "trapEvents", "moves", "size", "evacuationCells",
}
LOG = logging.getLogger("dats_escape")


def configure_logging(token, file_output=True):
    formatter = logging.Formatter("%(asctime)sZ %(message)s", "%Y-%m-%dT%H:%M:%S")
    formatter.converter = time.gmtime
    LOG.setLevel(logging.INFO)
    LOG.propagate = False
    for h in list(LOG.handlers):
        LOG.removeHandler(h)
    handlers = [logging.StreamHandler(sys.stdout)]
    if file_output:
        path = Path(__file__).resolve().with_suffix(".log")
        handlers.append(logging.FileHandler(path, encoding="utf-8"))
    for handler in handlers:
        handler.setFormatter(formatter)
    if file_output:
        # Медленная консоль PyCharm не должна задерживать отправку хода.
        import atexit
        from logging.handlers import QueueHandler, QueueListener
        from queue import SimpleQueue
        queue = SimpleQueue()
        listener = QueueListener(queue, *handlers)
        listener.start()
        atexit.register(listener.stop)
        LOG.addHandler(QueueHandler(queue))
    else:
        LOG.addHandler(handlers[0])

    if token:
        def redact_token(record):
            record.msg = record.getMessage().replace(token, "[токен скрыт]")
            record.args = ()
            return True

        LOG.addFilter(redact_token)


@contextmanager
def turn_session(token):
    """Keep a second copy from submitting turns with the same token on Windows."""
    if os.name != "nt":
        yield True
        return

    import ctypes
    from ctypes import wintypes

    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel.CreateMutexW.argtypes = (ctypes.c_void_p, wintypes.BOOL, wintypes.LPCWSTR)
    kernel.CreateMutexW.restype = wintypes.HANDLE
    kernel.CloseHandle.argtypes = (wintypes.HANDLE,)
    kernel.CloseHandle.restype = wintypes.BOOL
    name = "Local\\DatsEscape-" + sha256(token.encode()).hexdigest()
    ctypes.set_last_error(0)
    handle = kernel.CreateMutexW(None, False, name)
    error = ctypes.get_last_error()
    if not handle:
        raise ctypes.WinError(error)
    try:
        yield error != 183  # ERROR_ALREADY_EXISTS
    finally:
        kernel.CloseHandle(handle)


def distance(a, b):
    return abs(a[0] - b[0]) + abs(a[1] - b[1])


def chunk_of(cell):
    return (cell[0] >> 3, cell[1] >> 3)


def neighbors(cell):
    x, y = cell
    yield x, y - 1
    yield x + 1, y
    yield x, y + 1
    yield x - 1, y


def gear_badge(equipment):
    if not equipment:
        return "-"
    return "".join(icon for key, icon in GEAR_ICONS.items() if equipment.get(key)) or "-"


class Arena:
    def __init__(self, exit_cell=None, last_turn=None, ball_speed=6):
        self.last_turn = last_turn
        self.ball_speed = ball_speed
        self.exit_cells = {exit_cell} if exit_cell is not None else set()
        self.map_size = None
        self.logged_extra_keys = False
        self.floor = set()
        self.safe_walked = set()
        self.walls = set()
        self.spawn_cells = {}             # cell -> expire_turn
        self.spawn_last_blocked = {}
        self.frontiers = set()
        self.mouse_visits = {}
        self.recent_pos = {}
        self.stuck_counter = {}
        self.macro_goal = {}
        self.failed_chunks = {}
        self.traps = {}
        self.known_traps = set()
        self.teleports = set()
        self.active_traps = set()
        self.trap_kinds = {}
        self.cheese_seen = {}
        self.gear_seen = {}
        self.previous = {}
        self.mouse_health = {}
        self.observed_turn = None
        self.ball_tracks = []
        self.uncertain_ball_tracks = []
        self.uncertain_ball_danger = set()
        self.ball_buffer = set()
        self.ball_memory = []
        self.ball_lanes = set()   # Здесь нет люков и телепортов. Сам шар остаётся угрозой.
        self.ball_axes = {}       # Клетка -> горизонтальная или вертикальная ось
        self.ghost_ball_danger = set()
        self.hot_ball_cells = {}

        self.enemy_mice = []
        self.enemy_strike_zones = {}
        self.enemy_next_turn_zones = set()
        self.enemy_threat_count = Counter()
        self.current_spawn_center = None
        self.spawn_tiles = set()
        self.spawn_turn = 0
        self.unknown_bags = set()
        self.inspected_bags = set()
        self.bag_seen = {}
        self.suspected = {}            # Неясная гибель от trap: возможен люк или шар
        self.solo_since = None
        self.last_cargo = {}
        self.sector_visits = {}
        self.team_visits = Counter()  # В отличие от личной истории переживает респаун.
        self.survey = {}
        self.gate_dist = {}
        self.sweepers = set()
        self.relocate = {}
        self.sector_anchor = None
        self.ally_starts = set()
        self.turn = 0
        self.coin_seen = {}

        self.progress = {}
        self.direction = {}
        self.edge_use = Counter()
        # Общая память живёт до смены roundId, включая повторные появления отряда.
        self.trails = {}
        self.confirmed = set()
        self.saved_next = {}
        self.saved_targets = set()
        self.unsafe_bags = set()
        self.connections = {}
        self.solo_area = deque(maxlen=24)
        self.groups = {}
        self.guides = {}
        self.escort = {}
        self.lanes = {}
        self.cheese_owner = {}
        self.cheese_progress = {}
        self.cheese_skip = {}
        self.failed_probes = Counter()
        self.gain = {}
        self.returns = Counter()
        self.risk_until = {}
        self.claims = {}
        self.cool_goal = {}
        self.probes = {}
        self.openings = Counter()
        self.closures = Counter()
        self.peak = math.inf
        self.still = Counter()
        self.last_pos = {}
        self.delivered = 0

    def on_map(self, cell):
        ms = self.map_size
        return ms is None or (0 <= cell[0] < ms[0] and 0 <= cell[1] < ms[1])

    def map_center(self, fallback=(0, 0)):
        if self.map_size is not None:
            return (self.map_size[0] // 2, self.map_size[1] // 2)
        if self.sector_anchor is not None:
            return (int(self.sector_anchor[0]), int(self.sector_anchor[1]))
        return fallback

    def update_frontiers(self, touched):
        check = set()
        for c in touched:
            check.add(c)
            for nb in neighbors(c):
                check.add(nb)
        walls = self.walls
        spawns = self.spawn_cells
        exits = self.exit_cells
        floor = self.floor
        on_map = self.on_map
        frontiers = self.frontiers
        for c in check:
            if c in floor and c not in walls and c not in spawns and c not in exits:
                if any(nb not in floor and nb not in walls and nb not in spawns and on_map(nb) for nb in neighbors(c)):
                    frontiers.add(c)
                else:
                    frontiers.discard(c)
            else:
                frontiers.discard(c)

    def mark_spawn_safe_radius(self, center, radius=14):
        cx, cy = center
        for dx in range(-radius, radius + 1):
            rem = radius - abs(dx)
            for dy in range(-rem, rem + 1):
                pt = (cx + dx, cy + dy)
                if self.on_map(pt):
                    self.safe_walked.add(pt)

    def clear_spawn_blocks_around(self, center, radius=14):
        removed = [c for c in self.spawn_cells if distance(c, center) <= radius]
        for c in removed:
            del self.spawn_cells[c]
        return removed

    def ban_goal_chunk(self, mouse_id, goal_cell, duration=24):
        if goal_cell is not None:
            self.failed_chunks.setdefault(mouse_id, {})[chunk_of(goal_cell)] = self.turn + duration

    def learn_ball_lanes(self, traps, touched):
        """Расширяем известную полосу шара только по непрерывному видимому полу."""
        pending = []
        for trap in traps:
            if trap.get("type") != "ball" or trap.get("active") is False:
                continue
            p = tuple(trap.get("position") or ())
            if len(p) != 2 or p in self.walls or not self.on_map(p):
                continue
            if p not in self.floor:
                self.floor.add(p)
                touched.add(p)
            self.ball_lanes.add(p)
            direction = DIRECTIONS.get(trap.get("facing"))
            if direction:
                pending.append((p, (abs(direction[0]),abs(direction[1]))))
        # Продолжаем разметку и после ухода шара из обзора. Повороты коридора
        # и неизученные разрывы не подтверждают отсутствие стационарных ловушек.
        if self.ball_axes:
            for x,y in touched:
                if (x,y) not in self.floor or (x,y) in self.walls:
                    continue
                for dx,dy in ((1,0),(0,1)):
                    if (self.ball_axes.get((x-dx,y-dy)) == (dx,dy)
                            or self.ball_axes.get((x+dx,y+dy)) == (dx,dy)):
                        pending.append(((x,y),(dx,dy)))
        while pending:
            p,axis = pending.pop()
            if p in self.ball_axes or p in self.walls or p not in self.floor:
                continue
            if self.trap_kinds.get(p) in ("hatch","teleport"):
                continue
            self.ball_axes[p] = axis
            self.ball_lanes.add(p)
            x,y = p
            dx,dy = axis
            pending.extend((((x+dx,y+dy),axis), ((x-dx,y-dy),axis)))

    def bounded_lane(self, pos, facing):
        """Пара границ однозначно задаёт полосу независимо от направления шара."""
        dx,dy = DIRECTIONS[facing]
        ends = []
        for sign in (-1,1):
            x,y = pos
            while True:
                x,y = x+sign*dx, y+sign*dy
                if (x,y) in self.walls or not self.on_map((x,y)):
                    ends.append((x,y))
                    break
                if (x,y) not in self.floor:
                    return None
        return tuple(sorted(ends))

    def simulate_ball_step(self, bx, by, facing, steps):
        dx, dy = DIRECTIONS[facing]
        x, y = bx, by
        track = {(x, y)}
        walls = self.walls
        on_map = self.on_map
        for _ in range(steps):
            nx, ny = x + dx, y + dy
            if (nx, ny) in walls or not on_map((nx, ny)):
                dx, dy = -dx, -dy
                nx, ny = x + dx, y + dy
            if (nx, ny) in walls or not on_map((nx, ny)):
                break
            x, y = nx, ny
            track.add((x, y))
        return (x, y), VEC_TO_DIR[(dx, dy)], track

    def ball_bounce_risk(self, start, facing, steps):
        pending = {(start, facing, False)}
        risk = set()
        for _ in range(steps):
            following = set()
            for (x, y), head, uncertain in pending:
                dx, dy = DIRECTIONS[head]
                front = (x + dx, y + dy)
                if front in self.walls or not self.on_map(front):
                    options = ((OPPOSITE[head], uncertain),)
                elif front not in self.floor:
                    options = ((head, uncertain), (OPPOSITE[head], True))
                else:
                    options = ((head, uncertain),)
                for direction, guessed in options:
                    vx, vy = DIRECTIONS[direction]
                    nxt = (x + vx, y + vy)
                    if nxt in self.walls or not self.on_map(nxt):
                        continue
                    following.add((nxt, direction, guessed))
                    if guessed:
                        risk.add(nxt)
            pending = following
        return risk

    def mark_hot_ball_corridor(self, pos, turn):
        expire = turn + 6
        self.hot_ball_cells[pos] = max(self.hot_ball_cells.get(pos, 0), expire)
        for dx, dy in DIRECTIONS.values():
            x, y = pos
            for _ in range(6):
                x += dx
                y += dy
                if (x, y) in self.walls or not self.on_map((x, y)):
                    break
                self.hot_ball_cells[(x, y)] = max(self.hot_ball_cells.get((x, y), 0), expire)

    def compute_enemy_threats(self):
        self.enemy_strike_zones = {}
        self.enemy_next_turn_zones = set()
        self.enemy_threat_count = Counter()
        walls = self.walls
        on_map = self.on_map
        for enemy in self.enemy_mice:
            eid = enemy.get("id")
            if not eid:
                continue
            cd = enemy.get("dashCooldown", 0)
            if cd > 1:
                continue
            head = DIRECTIONS.get(enemy.get("facing"))
            if head is None:
                continue
            start = tuple(enemy["position"])
            e_eq = enemy.get("equipment") or {}
            e_cheese = (enemy.get("pocket") or {}).get("cheese", 0) > 0
            max_range = (11 if e_cheese else 8) + (2 if e_eq.get("boots") else 0)
            if cd == 1:
                max_range = min(max_range, 7)

            visited = {start: 0}
            queue = deque([start])
            strike_cells = set()
            hx, hy = head
            while queue:
                cell = queue.popleft()
                d = visited[cell]
                tc = (cell[0] + hx, cell[1] + hy)
                if (tc[0] - start[0]) * hx + (tc[1] - start[1]) * hy >= 0 and tc not in walls and on_map(tc):
                    strike_cells.add(tc)
                if d >= max_range:
                    continue
                for nxt in neighbors(cell):
                    if nxt in visited or nxt in walls or not on_map(nxt):
                        continue
                    visited[nxt] = d + 1
                    queue.append(nxt)

            if cd == 0:
                self.enemy_strike_zones[eid] = strike_cells
                for c in strike_cells:
                    self.enemy_threat_count[c] += 1
            else:
                self.enemy_next_turn_zones.update(strike_cells)

    def learn_path(self, mid, start, path, steps, reason, turn):
        """Отмечаем только фактические шаги принятой команды, без скачков телепорта."""
        trail = self.trails.setdefault(mid, deque(maxlen=28))
        if not trail or trail[-1] != start:
            trail.clear()
            trail.append(start)
        probe = self.probes.get(mid)
        if probe and probe[0] == turn - 1 and path and path[-1] == probe[1]:
            if steps == len(path):
                self.openings[probe[2]] += 1
            elif steps == len(path) - 1 and reason in ("wall", "border"):
                self.closures[probe[2]] += 1
                self.failed_probes[chunk_of(probe[1])] += 1
        center = self.map_center()
        for cell in path[:max(0, steps - int(reason in ("trap", "teleport")))]:
            p = trail[-1]
            if distance(p, cell) != 1:
                trail.clear()
                break
            self.edge_use[p, cell] += 1
            self.confirmed.add(p)
            self.confirmed.add(cell)
            if cell in trail:
                while trail[-1] != cell:
                    q = trail.pop()
                    self.returns[trail[-1], q] += 1
            else:
                trail.append(cell)
            # Даже если первая часть пути шла вбок, запоминаем выигрыш за поворотом.
            radius = math.dist(cell, center)
            for a, b in zip(trail, list(trail)[1:]):
                gain = math.dist(a, center) - radius
                if gain >= 4 and gain > self.gain.get((a, b), 0):
                    self.gain[a, b] = gain
        if reason in ("teleport", "trap", "dead"):
            trail.clear()
        if reason == "collision" and steps < len(path):
            self.risk_until[path[steps]] = max(turn + 2, self.risk_until.get(path[steps], 0))
        if reason == "trap" and steps and steps <= len(path):
            # У погибшей мыши reason=trap сам по себе не различает люк и шар.
            self.risk_until[path[steps-1]] = turn + 18

    def probe_key(self, p, q):
        # Статистика для похожих выходов из коридора, общая для всей команды.
        back = 2*p[0]-q[0], 2*p[1]-q[1]
        sides = ((p[0]+q[1]-p[1], p[1]+p[0]-q[0]),
                 (p[0]+p[1]-q[1], p[1]+q[0]-p[0]))
        return back in self.floor, sum(s in self.walls for s in sides)

    def opening_probability(self, key):
        # Сглаженная доля успешных проб. Это оценка открытой клетки, не всего пути.
        return (2+self.openings[key]) / (4+self.openings[key]+self.closures[key])

    def update(self, state, turn):
        size = state.get("size") or ()
        if len(size) == 2 and all(isinstance(n, int) and n > 0 for n in size):
            new_size = (int(size[0]), int(size[1]))
            if new_size != self.map_size:
                self.map_size = new_size
                LOG.info(f"📐 Размер карты: {self.map_size[0]}×{self.map_size[1]} · [{CODENAME}] v{VERSION}")

        touched = set()

        # Истечение TTL чужих спавнов — они не должны вечно резать карту
        expired_sp = [c for c, exp in self.spawn_cells.items() if exp <= turn]
        if expired_sp:
            for c in expired_sp:
                del self.spawn_cells[c]
            touched.update(expired_sp)

        reported_exits = {tuple(cell) for cell in (state.get("evacuationCells") or []) if len(cell) == 2}
        if reported_exits - self.exit_cells:
            self.exit_cells.update(reported_exits)
            touched.update(reported_exits)

        if not self.logged_extra_keys:
            extra = sorted(set(state.keys()) - KNOWN_ARENA_KEYS)
            if extra:
                LOG.info(f"🧩 Доп. поля арены: {extra}")
            self.logged_extra_keys = True

        for p in (tuple(c) for c in state.get("walls") or [] if len(c) == 2):
            if p not in self.walls:
                self.walls.add(p)
                touched.add(p)

        for p in (tuple(c) for c in state.get("cells") or [] if len(c) == 2):
            if p not in self.floor:
                self.floor.add(p)
                touched.add(p)

        for enemy in state.get("enemy") or []:
            epos = tuple(enemy.get("position") or ())
            if len(epos) == 2:
                if epos not in self.floor:
                    self.floor.add(epos)
                    touched.add(epos)
                self.safe_walked.add(epos)
            for cell in enemy.get("walked") or []:
                if len(cell) == 2:
                    pt = (int(cell[0]), int(cell[1]))
                    if pt not in self.floor:
                        self.floor.add(pt)
                        touched.add(pt)
                    self.safe_walked.add(pt)

        mice = [m for m in (state.get("mice") or []) if m.get("id") and len(m.get("position") or ()) == 2]
        health = {mouse["id"]: mouse.get("hp", 100) for mouse in mice}
        positions_by_id = {mouse["id"]: tuple(mouse["position"]) for mouse in mice}
        self.safe_walked.update(positions_by_id.values())
        for pos in positions_by_id.values():
            if pos in self.spawn_cells:
                del self.spawn_cells[pos]
                touched.add(pos)
            if pos not in self.floor:
                self.floor.add(pos)
                touched.add(pos)

        is_respawn = bool(mice) and (
            not self.mouse_health or (len(mice) >= 5 and len(self.mouse_health) <= 3)
        )
        if is_respawn:
            self.solo_since = None
            self.sector_visits.clear()
            self.survey.clear()
            self.relocate.clear()
            self.trails.clear()
            self.groups.clear()
            self.guides.clear()
            self.cheese_owner.clear()
            self.cheese_progress.clear()
            self.cheese_skip.clear()
            self.claims.clear()

            self.progress.clear()
            self.direction.clear()
            self.last_pos.clear()
            self.still.clear()
            self.recent_pos.clear()
            self.mouse_visits.clear()
            self.macro_goal.clear()
            self.failed_chunks.clear()
            self.stuck_counter.clear()
            self.spawn_turn = turn
            is_fresh_spawn = all(
                m.get("hp", 100) == 100 and not any((m.get("pocket") or {}).values()) for m in mice
            )
            xs = [m["position"][0] for m in mice]
            ys = [m["position"][1] for m in mice]
            anchor = (round(sum(xs) / len(xs)), round(sum(ys) / len(ys)))
            touched.update(self.clear_spawn_blocks_around(anchor, radius=14))
            if is_fresh_spawn:
                self.spawn_tiles = {tuple(m["position"]) for m in mice}
                self.current_spawn_center = anchor
                self.mark_spawn_safe_radius(anchor, radius=14)
            else:
                self.spawn_tiles = set()
            if self.sector_anchor is None:
                self.sector_anchor = anchor
        self.learn_ball_lanes(state.get("traps") or (), touched)
        resolved = set()
        trap_events = state.get("trapEvents") or []
        ball_hits = {
            event.get("mouseId"): tuple(event["position"])
            for event in trap_events
            if event.get("type") == "ball" and len(event.get("position") or ()) == 2
        }
        trap_hit_ids = set()
        recent_obs = self.observed_turn == turn - 1
        for result in state.get("moves") or []:
            mouse_id = result.get("mouseId")
            short_id = (mouse_id or "?")[:6]
            saved = self.previous.get(mouse_id)
            reason = result.get("reason") or ""
            steps = result.get("steps", 0)
            position = tuple(result.get("position") or ())
            survived = mouse_id in health
            disappeared = recent_obs and mouse_id in self.mouse_health and not survived
            if disappeared:
                if reason == "recalled" or result.get("action") == "recall":
                    LOG.info(f"↩️ Ход {turn - 1} · {short_id} · отозвана")
                elif result.get("alive") is True and position in self.exit_cells:
                    self.delivered += 1
                    LOG.info(f"🚪 Ход {turn - 1} · {short_id} · эвакуация в {position} · ждём сверки счёта")
                elif result.get("alive") is False or reason == "dead":
                    LOG.info(f"💀 Ход {turn - 1} · {short_id} · ГИБЕЛЬ в {position} ({reason or 'бой'})"
                             f" · груз C{self.last_cargo.get(mouse_id, 0)}")
                    if reason == "trap" and position in self.ball_lanes:
                        self.mark_hot_ball_corridor(position, turn)
                    elif reason == "trap" and mouse_id not in ball_hits and len(position) == 2:
                        self.suspected[position] = turn + 5
                        LOG.info(f"⚠️ Подозрение на люк {position} · сохраняем до проверки")
                else:
                    LOG.info(f"🚪 Ход {turn - 1} · {short_id} · покинула карту в {position}")
                resolved.add(mouse_id)

            if not saved or saved[0] != turn - 1:
                continue
            _, start, path = saved

            # Не приписываем мыши маршрут при рассинхронизации ответа сервера.
            if (not isinstance(steps, int) or not 0 <= steps <= len(path)
                    or (len(position) == 2 and reason != "teleport"
                        and position != (path[steps-1] if steps else start))):
                self.trails.pop(mouse_id, None)
                LOG.info(f"⚠️ Ход {turn-1} · {short_id} · маршрут не подтверждён")
                continue
            self.learn_path(mouse_id, start, path, steps, reason, turn)
            if reason or result.get("completed") is False:
                LOG.info(f"⚠️ Ход {saved[0]} · {short_id} · шаги {steps}/{len(path)} · {result.get('position')} {reason}")
            for p in path[:steps]:
                if p not in self.floor:
                    self.floor.add(p)
                    touched.add(p)

            is_stationary_trap = (
                reason == "teleport"
                or (reason == "trap" and mouse_id not in ball_hits and position not in self.ball_lanes
                    and (survived or result.get("alive") is True))
            )
            if is_stationary_trap and 0 <= steps <= len(path):
                trap_hit_ids.add(mouse_id)
                if steps > 1:
                    self.safe_walked.update(path[:steps - 1])
                entrance = path[steps - 1] if steps > 0 else start
                self.known_traps.add(entrance)
                # На тестовой арене один вход повторно сработал на N+5.
                # turn — снимок N+1. Закрываем проход на ход раньше расчётного N+6.
                self.traps[entrance] = turn + 4
                self.trap_kinds[entrance] = reason
                LOG.info(f"🪤 Ход {turn - 1} · {reason} в {entrance} · обходим с {turn + 4}")
            elif reason not in ("trap", "teleport"):
                self.safe_walked.update(path[:steps])
                # Успешное пересечение после возможной перезарядки обычной мышью.
                if mouse_id in health and health[mouse_id] >= self.mouse_health.get(mouse_id, 101):
                    for p in path[:steps]:
                        if p in self.suspected and turn - 1 >= self.suspected[p]:
                            self.suspected.pop(p)

            if 0 <= steps < len(path):
                if reason in ("wall", "border"):
                    w = path[steps]
                    self.walls.add(w)
                    touched.add(w)
                elif reason == "spawn":
                    sp = path[steps]
                    previous_block = self.spawn_last_blocked.get(sp)
                    # Повтор от сервера в том же снимке не считается новой попыткой.
                    ttl = 60 if previous_block is not None and previous_block < turn else 22
                    self.spawn_last_blocked[sp] = turn
                    self.spawn_cells[sp] = max(self.spawn_cells.get(sp, 0), turn + ttl)
                    touched.add(sp)
                    self.mark_spawn_safe_radius(sp, radius=10)
                    LOG.info(f"🎯 Чужой спавн у {sp} · обход до хода {self.spawn_cells[sp]}")

        for mouse_id, previous_hp in self.mouse_health.items():
            current_hp = health.get(mouse_id)
            short_id = mouse_id[:6]
            if current_hp is None and mouse_id not in resolved:
                LOG.info(f"❔ Ход {turn} · {short_id} · покинула карту")
            elif current_hp is not None and current_hp < previous_hp:
                delta = previous_hp - current_hp
                pos = positions_by_id.get(mouse_id)
                if delta == 75 and mouse_id not in trap_hit_ids and mouse_id not in ball_hits:
                    LOG.info(f"⚪ Ход {turn} · {short_id} · УДАР ШАРОМ (-75) в {pos} · HP {previous_hp}→{current_hp}")
                    if pos:
                        self.mark_hot_ball_corridor(pos, turn)
                else:
                    LOG.info(f"💔 Ход {turn} · {short_id} · HP {previous_hp} → {current_hp} (-{delta})")
                    if delta == 10 and pos:
                        self.spawn_tiles.add(pos)
                        self.current_spawn_center = pos
                        self.spawn_turn = min(self.spawn_turn, turn - 10)
                        touched.update(self.clear_spawn_blocks_around(pos, radius=14))

        self.mouse_health = health
        for mid, pos in positions_by_id.items():
            mv = self.mouse_visits.setdefault(mid, Counter())
            hist = self.recent_pos.setdefault(mid, deque(maxlen=10))
            if hist and hist[-1] == pos:
                continue
            mv[pos] += 1
            hist.append(pos)
            short_loop = len(hist) >= 6 and max(distance(p, pos) for p in list(hist)[-6:]) <= 4
            repeated_loop = len(hist) == hist.maxlen and len(set(hist)) <= 5 and hist.count(pos) >= 2
            if short_loop or repeated_loop:
                self.stuck_counter[mid] = self.stuck_counter.get(mid, 0) + 1
                old_goal = self.macro_goal.pop(mid, None)
                if old_goal is not None:
                    self.ban_goal_chunk(mid, old_goal, duration=24)
                    self.cool_goal[old_goal] = turn + 8
            elif len(hist) >= 4 and distance(hist[-4], pos) >= 6:
                self.stuck_counter[mid] = 0

        self.recent_pos = {mid: h for mid, h in self.recent_pos.items() if mid in positions_by_id}
        self.mouse_visits = {mid: c for mid, c in self.mouse_visits.items() if mid in positions_by_id}
        self.stuck_counter = {mid: v for mid, v in self.stuck_counter.items() if mid in positions_by_id}
        self.macro_goal = {mid: g for mid, g in self.macro_goal.items() if mid in positions_by_id}
        self.failed_chunks = {mid: fc for mid, fc in self.failed_chunks.items() if mid in positions_by_id}
        self.observed_turn = turn

        if touched:
            self.update_frontiers(touched)

        for event in trap_events:
            pos_raw = event.get("position") or ()
            if len(pos_raw) != 2:
                continue
            cell = tuple(pos_raw)
            kind = event.get("type")
            LOG.info(f"🪤 Ход {turn - 1} · {(event.get('mouseId') or '?')[:6]} · {kind} · {cell}")
            if kind in ("hatch", "teleport"):
                self.known_traps.add(cell)
                self.traps[cell] = turn + 4
                self.trap_kinds[cell] = kind
            elif kind == "ball":
                self.mark_hot_ball_corridor(cell, turn)

        # На полосе шара снимаем прежнее предположение о люке. Явно
        # сообщённые сервером hatch и teleport всегда имеют приоритет.
        for p in self.ball_lanes.intersection(self.suspected):
            self.suspected.pop(p)
        for p in self.ball_lanes.intersection(self.known_traps):
            if self.trap_kinds.get(p) == "trap":
                self.known_traps.discard(p)
                self.traps.pop(p,None)
                self.trap_kinds.pop(p,None)
        self.active_traps = {c for c in self.known_traps if self.traps.get(c, 0) <= turn}
        danger = set(self.active_traps)

        self.ball_tracks = []
        self.uncertain_ball_tracks = []
        self.uncertain_ball_danger = set()
        self.ball_buffer = set()
        visible_balls = []
        for trap in state.get("traps") or []:
            t_type = trap.get("type")
            t_pos = tuple(trap.get("position") or ())
            if t_type != "ball":
                if len(t_pos) == 2 and t_type in ("hatch", "trap", "teleport"):
                    self.known_traps.add(t_pos)
                    self.trap_kinds[t_pos] = t_type
                    if trap.get("active", True):
                        self.active_traps.add(t_pos)
                        danger.add(t_pos)
                    else:
                        self.active_traps.discard(t_pos)
                        danger.discard(t_pos)
                continue
            if trap.get("active") is False or len(t_pos) != 2:
                continue
            facing = trap.get("facing")
            visible_balls.append((t_pos, facing))
            bx, by = t_pos
            dirs = (facing,) if facing in DIRECTIONS else tuple(DIRECTIONS.keys())
            track, uncertain = {(bx, by)}, set()
            for d_name in dirs:
                uncertain.update(self.ball_bounce_risk(t_pos, d_name, self.ball_speed))
                end_pos, end_face, t_cells = self.simulate_ball_step(bx, by, d_name, self.ball_speed)
                track.update(t_cells)
                _, _, buf_cells = self.simulate_ball_step(end_pos[0], end_pos[1], end_face, self.ball_speed)
                self.ball_buffer.update(buf_cells)
            self.ball_tracks.append(track)
            if uncertain - track:
                self.uncertain_ball_tracks.append(uncertain - track)
                self.uncertain_ball_danger.update(uncertain - track)
            danger.update(track)

        if visible_balls:
            LOG.info(f"⚪ Шары ({len(visible_balls)}): " + " | ".join(f"{pos}/{f}" for pos, f in visible_balls[:6]))

        next_memory = []
        self.ghost_ball_danger = set()
        observed_balls = {pos for pos,_ in visible_balls}
        bounds = {(pos,f):self.bounded_lane(pos,f) for pos,f in visible_balls if f in DIRECTIONS}
        refreshed = set(bounds.values()) - {None}
        visible_floor = {tuple(p) for p in state.get("cells") or () if len(p) == 2}
        for mem in self.ball_memory:
            if mem["bounded"] in refreshed:
                # Новый снимок исправляет накопленную ошибку в положении шара.
                continue
            if 0 < turn - mem["turn"] and (mem["bounded"] or turn-mem["turn"] <= 5):
                elapsed = turn - mem.get("estimated_at", mem["turn"])
                new_pos, new_face, _ = self.simulate_ball_step(*mem["pos"], mem["facing"], self.ball_speed * elapsed)
                if new_pos in observed_balls or new_pos in visible_floor:
                    continue
                following, head, ghost_track = self.simulate_ball_step(*new_pos, new_face, self.ball_speed)
                self.ghost_ball_danger.update(ghost_track)
                self.ghost_ball_danger.update(self.ball_bounce_risk(new_pos, new_face, self.ball_speed))
                if mem["bounded"]:
                    self.ball_buffer.update(self.simulate_ball_step(*following, head, self.ball_speed)[2])
                next_memory.append(dict(mem, pos=new_pos, facing=new_face, estimated_at=turn))
        for (pos, f), lane in bounds.items():
            next_memory.append({"pos": pos, "facing": f, "turn": turn, "bounded": lane})
        self.ball_memory = next_memory

        self.hot_ball_cells = {c: exp for c, exp in self.hot_ball_cells.items() if turn < exp}
        self.teleports.update(c for c, kind in self.trap_kinds.items() if kind == "teleport")
        for cell in self.known_traps:
            self.suspected.pop(cell, None)
        self.safe_walked.difference_update(self.known_traps)
        self.safe_walked.difference_update(self.suspected)
        self.confirmed.difference_update(self.known_traps)
        self.confirmed.difference_update(self.suspected)
        if is_respawn:
            self.remember_routes()
        return danger

    def update_coins(self, state, visible):
        coins = Counter()
        for item in state.get("coins") or ():
            p = item.get("position") if isinstance(item, dict) else item
            if p and len(p) >= 2:
                coins[tuple(p[:2])] += item.get("amount", 1) if isinstance(item, dict) else 1
        for bag in state.get("bags") or ():
            if bag.get("coins") and len(bag.get("position") or ()) == 2:
                coins[tuple(bag["position"])] += bag["coins"]
        self.coin_seen = {p: info for p, info in self.coin_seen.items()
                          if p not in visible and self.turn - info[0] <= 70}
        self.coin_seen.update({p: (self.turn, count) for p, count in coins.items() if count > 0})
        added = (coins.keys() | self.exit_cells) - self.floor
        for p in added:
            self.floor.add(p)
        if added:
            self.update_frontiers(added)


    def exit_field(self, starts, blocked, deadline):
        # Один обратный поиск для семи маршрутов, с ценой риска на каждом ребре.
        costs = {p: 0 for p in self.exit_cells if p not in blocked}
        heap = [(0, p) for p in costs]
        heapq.heapify(heap)
        pending = set(starts)
        while heap and pending and time.monotonic() < deadline:
            g, p = heapq.heappop(heap)
            if g != costs[p]:
                continue
            pending.discard(p)
            cost = g + 1 + 0.45 * (p not in self.safe_walked and p not in self.ball_lanes) + 5 * (p in self.hot_ball_cells)
            cost += 4 * (p in self.risk_until)
            for q in neighbors(p):
                if q in self.floor and q not in blocked and cost < costs.get(q, math.inf):
                    costs[q] = cost
                    heapq.heappush(heap, (cost, q))
        return costs

    def gate_field(self, starts, blocked, deadline):
        """Расстояния по коридорам к разведанной бреши, даже если разведчик погиб."""
        if not self.map_size or min(self.map_size) < 320:
            return {}
        center = self.map_center()
        ring = min(self.map_size)/4
        # Длинный обзор может открыть внутренний коридор ещё до входа в него.
        if self.peak > ring + 20:
            return {}
        # Тупик без неизвестных соседей перестаёт притягивать отряд.
        limit = min(ring - 22, self.peak + 12)
        sources = [p for p in self.frontiers if math.dist(p, center) <= limit
                   and p not in blocked and p not in self.cool_goal
                   and any(self.on_map(q) and q not in self.floor and q not in blocked
                           for q in neighbors(p))]
        if not sources:
            return {}
        pending = set(starts)
        dist = dict.fromkeys(sources, 0)
        queue = deque(sources)
        expanded = 0
        while queue and pending:
            if expanded % 64 == 0 and time.monotonic() >= deadline:
                break
            expanded += 1
            p = queue.popleft()
            pending.discard(p)
            for q in neighbors(p):
                if q in self.floor and q not in blocked and q not in dist:
                    dist[q] = dist[p]+1
                    queue.append(q)
        return dist

    def remember_routes(self):
        """Обратный BFS только по рёбрам, которые прошла команда в этом раунде."""
        self.saved_next.clear()
        self.saved_targets.clear()
        if not self.map_size or not self.confirmed:
            return
        center = self.map_center()
        unsafe = self.walls | self.known_traps | self.suspected.keys() | self.spawn_cells.keys()
        walked = self.confirmed - unsafe
        # Цель — подойти к глубокой развилке. Последние клетки до границы
        # обзора проверяем заново, чтобы не копировать поход в закрытый тупик.
        depth = min(self.map_size)*0.36
        sources = {p for p in walked if math.dist(p,center) <= depth
                   and (p in self.frontiers or any(q in self.frontiers for q in neighbors(p)))}
        if not sources:
            return
        best = min(math.dist(p,center) for p in sources)
        queue = deque(sorted(p for p in sources if math.dist(p,center) <= best+15))
        self.saved_targets.update(queue)
        seen = set(queue)
        while queue:
            p = queue.popleft()
            for q in neighbors(p):
                if q in seen or q not in walked:
                    continue
                if (q,p) not in self.edge_use and (p,q) not in self.edge_use:
                    continue
                seen.add(q)
                queue.append(q)
                self.saved_next[q] = p
        LOG.info(f"🗺️ Повторный проход · рёбер {len(self.saved_next)} · до R{best:.0f}")

    def connect_routes(self, starts, blocked, deadline):
        """Один обратный поиск для всех групп, включая новые подходы к старому следу."""
        self.connections.clear()
        if not self.saved_targets or not starts:
            return
        center = self.map_center()
        goals = {p for p in self.saved_targets if p not in blocked and
                 (p in self.frontiers or any(q in self.frontiers for q in neighbors(p)))}
        if not goals:
            return
        dist = dict.fromkeys(goals, 0)
        heap = [(0,p) for p in goals]
        heapq.heapify(heap)
        pending = set(starts)
        following = {}
        target = {p:p for p in goals}
        while heap and pending and time.monotonic() < deadline:
            cost,p = heapq.heappop(heap)
            if cost != dist[p]:
                continue
            if p in pending:
                pending.remove(p)
                gain = math.dist(p,center)-math.dist(target[p],center)
                if gain >= 24 and cost <= 4*gain:
                    self.connections[p] = following
            for q in neighbors(p):
                if q not in self.floor or q in blocked:
                    continue
                step = 1 if self.saved_next.get(q) == p else (1.3 if p in self.confirmed else 3)
                if cost+step < dist.get(q, math.inf):
                    dist[q] = cost+step
                    following[q] = p
                    target[q] = target[p]
                    heapq.heappush(heap,(cost+step,q))

    def saved_leg(self, start, speed, blocked, occupied, protected=False):
        leg = []
        p = start
        routes = self.connections.get(start,self.saved_next)
        while p in routes and len(leg) < speed:
            q = routes[p]
            if (q in blocked or q in self.known_traps or q in self.unsafe_bags or q in self.ball_buffer
                    or q in self.risk_until or q in self.hot_ball_cells or self.enemy_threat_count[q]):
                break
            if q not in self.confirmed and q not in self.ball_lanes:
                if routes is self.saved_next or protected:
                    break
            leg.append(q)
            p = q
        while leg and leg[-1] in occupied:
            leg.pop()
        return tuple(leg)

    def assign_squads(self, mice, center):
        """До внутреннего кольца отряд идёт по двум или трём направлениям."""
        self.escort.clear()
        self.lanes.clear()
        if not self.map_size or min(self.map_size) < 320 or len(mice) < 2:
            return
        ring = min(self.map_size)/4
        outer = [m for m in mice if math.dist(m["position"], center) > ring+28]
        if len(outer) < 2:
            return
        if not self.groups:
            cx, cy = center
            dx = sum(m["position"][0]-cx for m in outer)
            dy = sum(m["position"][1]-cy for m in outer)
            outer.sort(key=lambda m: (dx*(m["position"][1]-cy)-dy*(m["position"][0]-cx), m["id"]))
            n = len(outer)
            lanes = (-1,0,1) if n >= 6 and self.left > 180 else ((-1,1) if n >= 4 else (0,))
            for i,m in enumerate(outer):
                self.groups[m["id"]] = lanes[(2*i+1)*len(lanes)//(2*n)]
        for lane in sorted(set(self.groups.values())):
            team = [m for m in outer if self.groups.get(m["id"]) == lane]
            if not team:
                continue
            old = self.guides.get(lane)
            def rank(m):
                hp = m.get("hp",100)
                coins = (m.get("pocket") or {}).get("coins",0)
                cap = bool((m.get("equipment") or {}).get("cap"))
                return (hp < 100, not cap, -hp, coins >= 3, self.still[m["id"]] >= 2,
                        m["id"] != old, math.dist(m["position"], center), m["id"])
            scout = min(team,key=rank)
            sid = scout["id"]
            self.guides[lane] = sid
            self.lanes[sid] = lane
            if old != sid:
                LOG.info(f"🔭 Группа {lane:+} · проводник {(old or '—')[:6]} → {sid[:6]} · HP {scout.get('hp',100)}")
            for m in team:
                mid = m["id"]
                if mid != sid and distance(m["position"], scout["position"]) <= 32:
                    self.escort[mid] = sid
        # После потерь одиночка может идти по уже проложенному следу соседей.
        for m in outer:
            mid = m["id"]
            if mid in self.escort or m.get("hp",100) == 100:
                continue
            nearby = [(distance(m["position"], self.last_pos[k]), k) for k in self.lanes
                      if self.mouse_health[k] == 100 and k != mid]
            if nearby and min(nearby)[0] <= 15:
                self.escort[mid] = min(nearby)[1]

    def follow_trail(self, mid, start, speed, blocked, occupied, reserved):
        """Войти в подтверждённую колею по проверенным клеткам и повторить её изгибы."""
        sid = self.escort.get(mid)
        if not sid or self.still[mid] >= 2 or self.still[sid] >= 2:
            return ()
        trail = list(self.trails.get(sid, ()))
        if len(trail) < 2 or trail[-1] != self.last_pos[sid]:
            return ()
        if math.dist(start,self.map_center()) + 5 < math.dist(trail[-1], self.map_center()):
            return ()
        def allowed(q):
            return (q in self.confirmed and q not in blocked and q not in self.known_traps
                    and q not in self.suspected and q not in self.ball_buffer
                    and q not in self.hot_ball_cells and q not in self.risk_until
                    and not self.enemy_threat_count[q])
        # Ведущий мог свернуть или вернуться назад. Ищем первое место соединения,
        # без срезания углов по видимому, но непроверенному полу.
        index = {p:i for i,p in enumerate(trail)}
        parent = {start:None}
        queue = deque([start])
        while queue:
            p = queue.popleft()
            if p in index:
                break
            if len(parent) >= 220:
                return ()
            for q in neighbors(p):
                if q not in parent and allowed(q):
                    parent[q] = p
                    queue.append(q)
        else:
            return ()
        leg = []
        i = index[p]
        while p != start:
            leg.append(p)
            p = parent[p]
        leg.reverse()
        for q in trail[i+1:]:
            if not allowed(q):
                break
            leg.append(q)
        leg = leg[:speed]
        while leg and (leg[-1] in occupied or leg[-1] in reserved):
            leg.pop()
        return tuple(leg)

    def assign_arcs(self, mice, center):
        """Крайние на одной дуге раскрывают её в разные стороны, даже после потерь."""
        self.sweepers.clear()
        if not self.map_size or min(self.map_size) < 320 or len(mice) < 2:
            return
        ring = min(self.map_size)/4
        group = []
        for m in mice:
            radius = math.dist(m["position"], center)
            best = min(radius, self.progress.get(m["id"], (radius,))[0])
            if ring-22 <= best <= ring+18 and radius <= ring+55:
                group.append(m)
        if not group:
            return
        # Сортируем относительно направления на группу, без разрыва на ±π.
        ax = sum(m["position"][0]-center[0] for m in group)
        ay = sum(m["position"][1]-center[1] for m in group)

        def angular(m):
            x, y = m["position"][0]-center[0], m["position"][1]-center[1]
            return math.atan2(ax*y-ay*x, ax*x+ay*y), m["id"]

        group.sort(key=angular)
        left, right = group[0]["id"], group[-1]["id"]
        if left != right:
            self.direction[left], self.direction[right] = -1, 1
        self.sweepers.update((left, right))

    def route(self, m, blocked, field, occupied, reserved, picked, branches, leader, deadline):
        mid, start = m["id"], tuple(m["position"])
        eq, bag = m.get("equipment") or {}, m.get("pocket") or {}
        coins, ch = bag.get("coins", 0), bag.get("cheese", 0)
        if coins and self.teleports:
            blocked = blocked | self.teleports
        hp = m.get("hp", 100)
        cap, belt = bool(eq.get("cap")), bool(eq.get("belt"))
        fragile = hp <= 50 and not cap
        if (hp <= 50 or coins) and not cap and self.unsafe_bags:
            blocked = blocked | self.unsafe_bags
        room = 5 + 2 * belt - coins
        speed = max(1, m.get("speed", 5 + 2 * bool(eq.get("boots"))))
        immunity = max(0, min(8, m.get("immunityTurns") or 0))
        center = self.map_center()
        r = math.dist(start, center)
        prev_best, since = self.progress.get(mid, (math.inf, self.turn))
        if r < prev_best - 1:
            prev_best, since = r, self.turn
        self.progress[mid] = prev_best, since
        stalled = self.turn - since >= 6
        sign = self.direction[mid]
        dx, dy = start[0]-center[0], start[1]-center[1]
        visits = self.mouse_visits[mid]
        ring = min(self.map_size)/4 if self.map_size else 0
        # Для поиска вдоль кольца важен угол. Выход на более глубокую ветку
        # сразу возвращает приоритет радиальному продвижению.
        solo_fast = len(self.mouse_health) == 1 and speed >= 8
        inner = (len(self.mouse_health) > 1 or solo_fast) and ring >= 80 and ring-22 <= prev_best <= ring+18
        sweep = ring >= 40 and abs(prev_best-ring) <= 0.12*ring and stalled
        sectors = self.sector_visits[mid]
        history = self.recent_pos[mid]
        window = self.survey[mid]
        # Широкая петля часто не содержит повторов точных координат.
        circling = (len(window) == 18 and self.turn-since >= 14
                    and len(set(window)) <= 9 and len(set(window[-6:]) - set(window[:-6])) <= 2)
        # Цель в 21+ клетках имеет смысл только на достаточно широком кольце.
        local_loop = (ring >= 40 and len(history) >= 8 and self.turn - since >= 14 and
                      ((circling and (inner or not sweep)) or sum(visits[p] > 1 for p in history) >= 4))
        old_target, expires = self.relocate.get(mid, (None, -1))
        if (expires < self.turn or old_target not in self.frontiers or not stalled
                or old_target in self.cool_goal or old_target in blocked
                or any(distance(old_target, other) < 12 for other in branches)):
            self.relocate.pop(mid, None)
            old_target = None
        remote = None
        pioneer = inner and (solo_fast or mid in self.sweepers)
        advancing = False
        # В момент срабатывания люк уже нанёс урон. Один ход лечения до
        # повторного включения безопасен, если сюда не катится шар.
        unsafe = (start in blocked or start in self.ball_buffer
                  or (start in self.known_traps and self.traps.get(start, 0) <= self.turn + 1))
        urgent = self.left <= 2 + math.ceil(field.get(start, r) / speed)
        immediate = start in field and field[start] <= speed * 1.5
        if (ch and hp <= 75 and not unsafe and not (immediate and (urgent or (coins and hp > 50)))
                and not (start in self.spawn_tiles and self.turn-self.spawn_turn >= 8)):
            return "🧀 лечение", (), {"heal": min(ch, 2 if hp < 50 else 1)}

        track = ()
        trail_name = ""
        if start not in field and start not in self.gate_dist and not inner:
            track = self.follow_trail(mid, start, speed, blocked, occupied, reserved)
            if track:
                trail_name = f"👣 след {self.escort[mid][:6]}"
            elif (start in self.connections and r > ring+28 and self.still[mid]<2
                  and (coins or fragile or stalled or self.groups.get(mid,0) == 0 or self.left <= 180)):
                track = self.saved_leg(start, speed, blocked, occupied, fragile or coins >= 3)
                trail_name = "🗺️ маршрут прошлой вылазки" if start in self.saved_next else "🧵 подход к маршруту"
        if track and not (self.cheese_seen or self.coin_seen or self.gear_seen):
            return f"{trail_name}→{track[-1]}", track, {"path": [list(p) for p in track]}

        # Несколько целей за один ограниченный поиск. Разные ветки получают
        # независимые оценки, а носители могут повторять проверенный путь.
        heap = [(0, 0, start)]
        cost, prev, route_gain = {start: 0}, {}, {start: 0}
        untested = {start: 0}
        rescue_detour = fragile and coins and not ch and any(distance(start, p) <= 14 for p in self.cheese_seen)
        best = separate = loot = escape = follow = fallback = hatch = gate = None
        gate_steps = self.gate_dist.get(start, 0)
        converge = gate_steps >= 14 and (coins or stalled) and start not in field
        explored = 0
        limit = 1750 if stalled else 950
        if start in field:
            limit = 550
        if track:
            limit = 240
        while heap and explored < limit:
            if explored >= 8 and explored % 8 == 0 and time.monotonic() >= deadline:
                break
            g, d, p = heapq.heappop(heap)
            if g != cost[p]:
                continue
            explored += 1
            inward = r - math.dist(p, center)
            if p in self.exit_cells:
                # Дейкстра извлекает самый дешёвый выход первым. Не заменяем
                # его дальней клеткой зоны, если продолжаем искать добычу.
                if p not in occupied and p != start and escape is None:
                    escape = (g, p, d)
                    if urgent or not room or coins >= 5 or (coins and d <= speed):
                        break
                continue
            if p in field and p != start:
                val = g + field[p]
                if follow is None or (val, -d) < (follow[0], -follow[2]):
                    follow = val, p, d
            if p != start and p not in occupied and d <= speed:
                if converge and self.gate_dist.get(p, math.inf) < gate_steps:
                    # Поле подсказывает направление. Первый отрезок выбирает
                    # локальный поиск с учётом ловушек, шаров и занятых клеток.
                    val = 3*(gate_steps-self.gate_dist[p]) - (g-d)
                    if gate is None or val > gate[0]:
                        gate = val, p
                score = 2 * inward + d - g - 5 * visits[p] - 3 * (p in reserved)
                score -= 20 * (p in self.ball_buffer) + 15 * (p in self.spawn_tiles)
                if fallback is None or score > fallback[0]:
                    fallback = score, p, "🐾 обход"
            if p not in picked and p != start and p not in occupied and d <= (48 if fragile else 32):
                items = self.gear_seen.get(p, (0, ()))[1]
                value, name = 0, ""
                if room > 0 and p in self.coin_seen:
                    value = 35 + min(3, self.coin_seen[p][1]) * 10 + 3 * coins
                    name = "🪙 монета"
                if (ch < 2 + 2*belt and p in self.cheese_seen
                        and (mid,p) not in self.cheese_skip and self.cheese_owner.get(p,mid) == mid):
                    heal = 135 if hp <= 50 and not ch else (75 if not ch else 35)
                    if not ch and mid in self.lanes and d <= speed:
                        heal += 20
                    if p in track:
                        heal += 30
                    if heal > value:
                        value, name = heal, "🧀 сыр"
                for item, price in (("belt", 38 + 5*coins), ("cap", 104 if fragile else 55),
                                    ("boots", 48), ("armor", 22)):
                    if item in items and not eq.get(item) and price > value:
                        value, name = price, "🎒 " + item
                if not value and p in self.bag_seen and p not in self.inspected_bags:
                    # Закрытый мешок — основной источник снаряжения. Не рискуем
                    # полным грузом ради неизвестного содержимого в стороне от пути.
                    if (not coins and (cap or hp == 100)) or (p in self.confirmed and not fragile and coins < 3):
                        value = (42 if not ch and not cap else 32) - 0.4*(self.turn-self.bag_seen[p])
                        name = "🛍 мешок"
                if value:
                    extra = max(0, d + field.get(p, 0) - field.get(start, 0)) if start in field else max(0, -inward)
                    val = value - 1.35*g - 1.5*extra - 4 * (p in reserved)
                    if track and p not in track:
                        val -= 6*untested[p] + (12 if fragile or coins else 4)
                    if name == "🧀 сыр":
                        val -= 1.5*(self.turn-self.cheese_seen[p])
                    if val > 0 and (loot is None or val > loot[0]):
                        loot = val, p, name
            if p in self.frontiers and p not in blocked:
                probes = [q for q in neighbors(p) if q not in self.floor and q not in blocked
                          and q not in self.suspected and self.on_map(q)]
                if probes:
                    tip = min(probes, key=lambda q: math.dist(q, center) - 3*self.probe_odds(p, q))
                    drift = sign * (dx*(p[1]-start[1]) - dy*(p[0]-start[0])) / max(1, r)
                    val = 2.6*(r-math.dist(tip, center)) - 1.05*g - 3*visits[p]
                    val += 10 * (self.probe_odds(p, tip) - 0.5)
                    val += min(16, route_gain[p]) * (1.15 if coins else 0.5)
                    if p in self.cool_goal:
                        val -= 35
                    owner = self.claims.get(p)
                    if owner and owner[0] != mid:
                        val -= 30
                    if stalled:
                        val += (2.8 if sweep else 1.15)*max(-18, min(18, drift)) + 3.5*max(0, inward)
                    if mid in self.lanes and not inner and not field and not converge:
                        side = self.lanes[mid]
                        lateral = drift * sign
                        val += (1.8 if self.left > 450 else 1.1)*max(-12, min(15,side*lateral))
                        if not side:
                            val += 1.4*inward
                        val -= 2*min(6,self.failed_probes[chunk_of(p)])
                        if not self.team_visits[chunk_of(p)]:
                            val += 9
                    if inner:
                        # Продолжаем дугу через мелкие тупики. Бонус за глубину
                        # относится к цели, отрезок пути может временно идти наружу.
                        depth = ring - math.dist(tip, center)
                        val -= 3*max(0, -depth-6)
                        val += 3*max(0, depth-2) + 14*(self.probe_odds(p, tip)-0.5)
                        if depth > 12:
                            val += 70
                        if pioneer:
                            # Крайние мыши вскрывают новые дуги, остальные
                            # проверяют оставшиеся за ними ответвления.
                            val += 14*max(-10, min(21, drift)) - 2*abs(depth)
                            # Не проскакивать поперечный коридор на полном ходу.
                            # Сервер даёт обзор только из конечной клетки.
                            if (0 <= drift <= 6 and 0.5 <= depth <= 7 and d <= 6 and not visits[p]
                                    and math.dist(tip, center) < math.dist(p, center) - 0.55):
                                val += 95
                            # На дуге можно за ход проскочить вход. Проверяем
                            # близкий отрезок из трёх клеток, направленный внутрь.
                            if (solo_fast and not fragile and d <= speed+1 and depth > 0.5
                                    and not visits[p] and math.dist(tip,center) < math.dist(p,center)-0.60):
                                vx,vy = tip[0]-p[0],tip[1]-p[1]
                                if all((p[0]-j*vx,p[1]-j*vy) in self.floor for j in (1,2)):
                                    val = max(val, 250 + 5*depth - 2*d - 0.3*g)
                            if depth >= 16:
                                val += 100
                        else:
                            val -= 0.7*g
                            if depth > 1 and math.dist(tip, center) < math.dist(p, center):
                                val += 48 + 2 * min(10, depth)
                    elif sweep:
                        # Следуем вдоль кольца, пока не виден более глубокий ход.
                        depth = prev_best - math.dist(tip, center)
                        val -= 2.8 * max(0, -depth - 4)
                        val += 3.2 * max(-12, min(16, drift))
                        val -= 2 * min(10, sectors[chunk_of(p)])
                        val += 18 * (self.probe_odds(p, tip) - 0.5)
                        if depth >= 3:
                            val += 40 + 3 * min(10, depth)
                    if self.failed_chunks.get(mid, {}).get(chunk_of(p), 0) > self.turn:
                        val -= 48
                    # Резервируем район, а не одну клетку. Штраф не закрывает
                    # единственный проход и не действует при доставке к выходу.
                    gap = min((distance(p, other) for other in branches), default=99)
                    if inner and drift >= (6 if circling else -2) and depth >= -24 and p not in self.cool_goal:
                        advancing = True
                    crowd = max(0, 14-gap) * (6 if inner or stalled else 3)
                    chunk = chunk_of(p)
                    repeat = 0 if sweep and not inner else min(8, self.team_visits[chunk]) * (3 if inner or circling else 1)
                    val -= crowd + repeat
                    if p == self.macro_goal.get(mid) and p != start:
                        val += 6
                    if p == old_target:
                        remote = math.inf, p, tip
                    elif local_loop and distance(start, p) >= 21 and p not in self.cool_goal:
                        # Дальний участок с незакрытым обзором. Расстояние по
                        # пройденным коридорам не должно перевешивать тупик.
                        alt = (2 * inward - 0.30*g + min(30, abs(drift))
                               - 7 * min(8, sectors[chunk]) + 12*self.probe_odds(p,tip)
                               - crowd - repeat)
                        if inner:
                            alt += 1.8*max(-18, min(36, drift)) - 4*max(0, -depth-8)
                        if self.failed_chunks.get(mid, {}).get(chunk, 0) > self.turn:
                            alt -= 48
                        if owner and owner[0] != mid:
                            alt -= 40
                        if gap >= 12 and (remote is None or alt > remote[0]):
                            remote = alt, p, tip
                    if best is None or val > best[0]:
                        best = val, p, tip
                    if (inner and gap >= 12 and depth >= -22 and p not in self.cool_goal
                            and (separate is None or val > separate[0])):
                        separate = val, p, tip
            for q in neighbors(p):
                # Единственный известный проход через люк. Проверяем, что за
                # ним есть продолжение, и завершаем ход на самом люке.
                if (cap and q in self.crossable and q not in occupied
                        and d < speed and any(n in self.floor and n not in blocked and
                            math.dist(n, center) < math.dist(q, center) for n in neighbors(q) if n != p)):
                    if hatch is None or g < hatch[0]:
                        hatch = g, p, q
                if q in blocked or q not in self.floor:
                    continue
                if q in self.suspected:
                    continue
                gain = self.gain.get((p,q), 0)
                weight = 1 + 0.6 * (q in reserved)
                if q in self.risk_until:
                    weight += 6 if coins else 3
                if q in self.unsafe_bags and not cap:
                    weight += 14
                if not field and not gain:
                    weight += min(5, self.returns[p,q] * 1.8)
                    if not coins:
                        weight += 0.25 * min(4, self.edge_use[p,q])
                if gain and coins:
                    weight -= 0.25
                if q in self.confirmed and (p,q) in self.gain and not inner and not field:
                    weight -= 0.18
                unverified = q not in self.safe_walked and q not in self.ball_lanes
                if unverified and not cap:
                    if fragile and coins:
                        weight += 5.5 if rescue_detour else 3.2
                        if coins >= 3 and not inner and not field:
                            weight += 1.5
                    elif fragile or coins >= 3:
                        weight += 1.7
                    else:
                        weight += 0.12
                if q in self.ball_buffer or q in self.hot_ball_cells:
                    weight += 8 if not cap else 2
                if q in self.known_traps and self.traps.get(q, 0) <= self.turn + d // speed:
                    continue
                if immunity <= 1 + d // speed:
                    weight += min(28, 6*self.enemy_threat_count[q]) + 2*(q in self.enemy_next_turn_zones)
                if g+weight < cost.get(q, math.inf):
                    cost[q], prev[q] = g+weight, p
                    untested[q] = untested[p] + unverified
                    route_gain[q] = max(route_gain[p], gain)
                    heapq.heappush(heap, (g+weight, d+1, q))

        tip = None
        route_known = escape or follow
        rescue = loot and fragile and loot[2] in ("🧀 сыр", "🎒 cap")
        if coins and escape and escape[2] <= speed:
            _, goal, _ = escape
            label = "🚪 сдача"
        elif rescue and not (route_known and (urgent or immediate)):
            _, goal, label = loot
            picked.add(goal)
        elif (loot and (not urgent or (not route_known and loot[2] == "🧀 сыр" and not ch))
              and not (route_known and coins >= 5 and loot[2] not in ("🪙 монета", "🎒 belt"))):
            _, goal, label = loot
            picked.add(goal)
        elif route_known:
            _, goal, _ = route_known
            label = "🚪 сдача"
        elif gate and gate[0] > 0:
            goal, label = gate[1], "🗺️ к найденному проходу"
        elif track:
            return f"{trail_name}→{track[-1]}", track, {"path": [list(p) for p in track]}
        elif (not inner and leader in prev and coins and r - math.dist(leader, center) >= 16
              and cost[leader] < 5*(r-math.dist(leader, center)) and self.still[mid] < 3):
            goal, label = leader, "🧵 за лидером"
        elif best:
            if separate and separate[0] >= best[0]-55 and any(distance(best[1], q) < 8 for q in branches):
                best = separate
            if remote and not advancing and math.dist(best[1], center) > prev_best-3:
                best = remote
                if best[1] != old_target:
                    self.relocate[mid] = best[1], self.turn + min(36, 6 + math.ceil(cost[best[1]]/speed))
                    offset = dx*(best[1][1]-start[1])-dy*(best[1][0]-start[0])
                    if abs(offset) > 10*r:
                        self.direction[mid] = 1 if offset > 0 else -1
                    LOG.info(f"🔀 {mid[:6]} · петля у {start} · новый участок {best[1]} · "
                             f"секторов за {len(window)} ходов {len(set(window))}")
            _, goal, tip = best
            if inner and not advancing and sign*(dx*(goal[1]-start[1])-dy*(goal[0]-start[0])) < -6*r:
                self.direction[mid] = -sign
            branches.append(goal)
            self.macro_goal[mid] = goal
            if goal != start:
                forward = (2*goal[0]-prev[goal][0], 2*goal[1]-prev[goal][1])
                if (forward not in self.floor and forward not in blocked and forward not in self.suspected and self.on_map(forward)
                        and self.probe_odds(goal, forward) + 0.15 >= self.probe_odds(goal, tip)):
                    tip = forward
            if self.claims.get(goal, (mid,))[0] == mid:
                self.claims[goal] = mid, self.turn + 3
            label = "🧭 обход кольца" if stalled else "🧭 прорыв"
            if inner:
                label = ("🧭 дуга " + ("↻" if sign > 0 else "↺")) if pioneer else "🧭 проверка ветки"
            elif mid in self.lanes:
                label += f" · разведка {self.lanes[mid]:+}"
            label += f" · шанс открытой клетки {self.probe_odds(goal, tip):.0%}"
        elif hatch and not heap:
            # Прерванный по времени поиск не доказывает, что обхода нет.
            _, goal, tip = hatch
            label = "🧢 проход через люк"
        elif fallback:
            _, goal, label = fallback
        else:
            return "⏸ проход закрыт", (), {}
        if label == "🧀 сыр":
            self.cheese_owner[goal] = mid
        path = [tip] if tip else []
        p = goal
        while p != start:
            path.append(p)
            p = prev[p]
        leg = list(reversed(path))[:speed]
        if fragile and coins and len(leg) > 1 and leg[-1] not in self.floor and not (sweep and not inner):
            # Сначала открываем обзор с края, затем решаем, нужен ли шаг вслепую.
            leg.pop()
        while leg and (leg[-1] in occupied or leg[-1] in self.ball_buffer and leg[-1] not in self.exit_cells
                       or leg[-1] in self.teleports or self.traps.get(leg[-1]) == self.turn + 1):
            leg.pop()
        if not leg and fallback:
            p = fallback[1]
            if p not in self.ball_buffer and p not in self.teleports and self.traps.get(p) != self.turn + 1:
                while p != start:
                    leg.append(p)
                    p = prev[p]
                leg.reverse()
                label, goal = "🐾 разведение", leg[-1]
        if leg and tip == leg[-1] and tip not in self.floor:
            self.probes[mid] = self.turn, tip, self.probe_key(goal, tip)
        return f"{label}→{goal}", tuple(leg), {"path": [list(p) for p in leg]} if leg else {}

    def probe_odds(self, p, q):
        edge = p, q
        if edge not in self.odds:
            self.odds[edge] = self.opening_probability(self.probe_key(p, q))
        return self.odds[edge]

    def plan(self, state, deadline=math.inf, team_score=0):
        t0 = time.monotonic()
        cpu_start = time.process_time()
        plan_deadline = min(deadline, t0 + 0.22)
        turn = state["turnNo"]
        if self.observed_turn != turn-1:
            self.solo_since = None
        self.turn = turn
        danger = self.update(state, turn)
        updated_at = time.monotonic()
        self.odds = {}
        self.probes.clear()
        self.trails = {mid: path for mid, path in self.trails.items() if mid in self.mouse_health}
        self.risk_until = {p: end for p, end in self.risk_until.items() if end > turn}
        self.cool_goal = {p: end for p, end in self.cool_goal.items() if end > turn}
        self.claims = {p: owner for p, owner in self.claims.items()
                       if owner[1] > turn and owner[0] in self.mouse_health and p in self.frontiers
                       and self.macro_goal.get(owner[0]) == p and p not in self.cool_goal}
        mice = [m for m in (state.get("mice") or []) if m.get("id") and len(m.get("position") or ()) == 2]
        self.ally_starts = {tuple(m["position"]) for m in mice}
        self.enemy_mice = [e for e in (state.get("enemy") or []) if len(e.get("position") or ()) == 2]
        self.compute_enemy_threats()
        self.unknown_bags = set()
        cheese, gear = Counter(), {}

        for entry in state.get("cheese") or []:
            if isinstance(entry, dict):
                pos = entry.get("position") or ()
                if len(pos) == 2:
                    cheese[(int(pos[0]), int(pos[1]))] += int(entry.get("amount", 1))
            elif len(entry) >= 2:
                cheese[(int(entry[0]), int(entry[1]))] += int(entry[2]) if len(entry) >= 3 else 1

        for bag in state.get("bags") or []:
            pos = bag.get("position") or ()
            if len(pos) != 2:
                continue
            cell = (int(pos[0]), int(pos[1]))
            cheese[cell] += int(bag.get("cheese", 0))
            for item in GEAR_ICONS:
                if bag.get(item):
                    gear.setdefault(cell, set()).add(item)
            if not any(bag.get(k) for k in (*GEAR_ICONS, "coins", "cheese")):
                self.unknown_bags.add(cell)

        for field, item in (("boots", "boots"), ("belts", "belt"), ("armors", "armor"), ("caps", "cap")):
            for entry in state.get(field) or []:
                pos = entry.get("position") if isinstance(entry, dict) else entry
                if pos and len(pos) == 2:
                    gear.setdefault((int(pos[0]), int(pos[1])), set()).add(item)

        new_loot_floor = (cheese.keys() | gear.keys()) - self.floor
        if new_loot_floor:
            for pt in new_loot_floor:
                self.floor.add(pt)
            self.update_frontiers(new_loot_floor)
        starts = Counter(tuple(m["position"]) for m in mice)
        visible = {tuple(cell) for cell in state.get("cells") or [] if len(cell) == 2} | starts.keys() | self.walls
        self.update_coins(state, visible)
        for cell, last_seen in list(self.cheese_seen.items()):
            if (cell in visible and cheese[cell] == 0) or turn - last_seen > 30:
                del self.cheese_seen[cell]
        self.cheese_seen.update((cell, turn) for cell, amount in cheese.items() if amount > 0)
        # Держим заявку, пока мышь сближается с сыром. После трёх ходов
        # простоя даём другой мыши шанс зайти с иной стороны.
        self.cheese_skip = {k:v for k,v in self.cheese_skip.items() if v > turn}
        positions = {m["id"]: tuple(m["position"]) for m in mice}
        for p,mid in list(self.cheese_owner.items()):
            if p not in self.cheese_seen or mid not in positions or positions[mid] == p:
                self.cheese_owner.pop(p)
                self.cheese_progress.pop(p,None)
                continue
            old, since = self.cheese_progress.get(p, (math.inf,turn))
            d = distance(positions[mid],p)
            if d < old:
                self.cheese_progress[p] = d,turn
            elif turn-since >= 3:
                self.cheese_skip[mid,p] = turn+6
                self.cheese_owner.pop(p)
                self.cheese_progress.pop(p,None)
        for cell, (last_seen, _) in list(self.gear_seen.items()):
            if (cell in visible and cell not in gear) or turn - last_seen > 35:
                del self.gear_seen[cell]
        for cell, items in gear.items():
            if items:
                self.gear_seen[cell] = (turn, set(items))

        self.inspected_bags.update(self.unknown_bags & starts.keys())
        self.inspected_bags.difference_update(visible - self.unknown_bags)
        self.bag_seen = {p: t for p, t in self.bag_seen.items() if p not in visible and turn-t <= 45}
        self.bag_seen.update((p, turn) for p in self.unknown_bags)
        self.unsafe_bags = self.bag_seen.keys() - self.confirmed - self.ball_lanes
        self.left = max(1, (899 if self.last_turn is None else self.last_turn) - turn + 1)
        center = self.map_center()
        for mid in sorted(self.mouse_health):
            if mid not in self.direction:
                self.direction[mid] = 1 if len(self.direction) % 2 == 0 else -1
        for m in mice:
            mid, pos = m["id"], tuple(m["position"])
            chunk = chunk_of(pos)
            self.sector_visits.setdefault(mid, Counter())[chunk] += 1
            self.team_visits[chunk] += 1
            window = self.survey.setdefault(mid, [])
            window.append(chunk)
            del window[:-18]
            self.still[mid] = self.still[mid]+1 if self.last_pos.get(mid) == pos else 0
            self.last_pos[mid] = pos
            if self.still[mid] and self.still[mid] % 3 == 0:
                self.direction[mid] *= -1
                if mid in self.macro_goal:
                    abandoned = self.macro_goal.pop(mid)
                    self.ban_goal_chunk(mid, abandoned, 12)
                    self.cool_goal[abandoned] = turn + 6

        leader = min(starts, key=lambda p: (math.dist(p, center), p), default=None)
        radius = math.dist(leader, center) if leader else math.inf
        if len(mice) != 1:
            self.solo_since = None
            self.solo_area.clear()
        elif self.solo_since is None:
            self.solo_since = turn
            self.solo_area.clear()
        if len(mice) == 1:
            self.solo_area.append(self.team_visits[chunk_of(leader)] == 1)
        self.peak = min(radius, self.peak)
        total = sum((m.get("pocket") or {}).get("coins", 0) for m in mice)
        self.last_cargo = {m["id"]: (m.get("pocket") or {}).get("coins", 0) for m in mice}
        LOG.info(f"🧠 Память · пройдено рёбер {len(self.edge_use)} · вглубь {len(self.gain)} · "
                 f"возвратов {sum(self.returns.values())} · пробы открыто/стена "
                 f"{sum(self.openings.values())}/{sum(self.closures.values())} · активных ловушек {len(self.active_traps)}"
                 f" · опасных мест гибели {len(self.suspected)} · мешков {len(self.bag_seen)}"
                 f" · секторов {len(self.team_visits)} · клетки на пути шаров {len(self.ball_lanes)}")
        LOG.info(f"🧭 Ход {turn} · R {radius:.0f} · рекорд {self.peak:.0f} · монет {total} · "
                 f"видно {len(state.get('coins') or [])} · выходов {len(self.exit_cells)} · "
                 f"эвакуаций подтверждено {self.delivered} · ловушек {len(self.known_traps)}")
        blocked = (self.walls | set(self.spawn_cells) | danger | self.uncertain_ball_danger
                   | self.ghost_ball_danger | self.suspected.keys())
        balls = set().union(*self.ball_tracks) | self.ghost_ball_danger | self.uncertain_ball_danger | self.ball_buffer
        self.crossable = {p for p in self.active_traps if self.trap_kinds.get(p) in ("hatch", "trap")
                          and p not in balls and p not in self.spawn_cells and p not in self.walls}
        hazards = blocked | self.known_traps | self.unsafe_bags
        field = self.exit_field(starts, hazards, min(plan_deadline, t0+0.042))
        self.gate_dist = self.gate_field(starts, hazards, min(plan_deadline, t0+0.060)) if mice and not field else {}
        self.assign_arcs(mice, center)
        self.assign_squads(mice, center)
        self.connect_routes([p for p in starts if p not in field and p not in self.gate_dist],
                            hazards | self.hot_ball_cells.keys() | self.risk_until.keys(),
                            min(plan_deadline,t0+0.078,time.monotonic()+0.024))
        # Одиночка без груза не должна тратить весь оставшийся раунд у спавна.
        if (len(mice) == 1 and not total and self.map_size and not self.exit_cells
                and self.left >= max(100,min(self.map_size)*0.20) and turn-self.solo_since >= 28):
            solo = mice[0]
            best_r, improved = self.progress.get(solo["id"], (radius, turn))
            nearby = any(distance(leader,p) <= 18 for p in self.coin_seen.keys() | self.bag_seen.keys() | self.cheese_seen.keys()
                         if p not in self.inspected_bags and p not in blocked and p not in self.suspected)
            far = best_r > min(self.map_size)*0.34
            exhausted = (turn-self.solo_since >= 36 and turn-improved >= 32
                         and best_r >= min(self.map_size)/4-8 and radius >= best_r+10
                         and sum(self.solo_area) <= 3 and solo.get("hp",100) <= 25)
            if (not nearby and turn-improved >= 24 and (far or exhausted)
                    and leader not in self.connections and leader not in self.gate_dist
                    and (self.left > min(self.map_size)*0.50 or sum(self.solo_area) <= 3)
                    and radius >= best_r-1 and solo.get("hp",100) <= 50
                    and not (solo.get("pocket") or {}).get("cheese")
                    and not (solo.get("equipment") or {}).get("cap")):
                LOG.info(f"↩️ Отзыв · без груза, без продвижения {turn-improved} ходов · R {radius:.0f}")
                return {"roundId": state["roundId"], "turnNo": turn, "mice": [], "recall": True}, {}
        occupied = set(starts) | {tuple(e["position"]) for e in self.enemy_mice}
        picked, reserved, branches = set(), set(), []
        planned, commands = {}, []
        routes_at = time.monotonic()
        def priority(m):
            coins = (m.get("pocket") or {}).get("coins", 0)
            return (m["id"] not in self.sweepers and not field and not self.gate_dist,
                    m["id"] in self.escort and not field and not self.gate_dist,
                    -coins, math.dist(tuple(m["position"]), center), m["id"])
        for i, m in enumerate(sorted(mice, key=priority)):
            mid, start = m["id"], tuple(m["position"])
            now = time.monotonic()
            budget = max(0, plan_deadline-now) / (len(mice)-i)
            label, leg, action = self.route(m, blocked, field, occupied, reserved, picked,
                                             branches, leader, now + budget)
            end = leg[-1] if leg else start
            occupied.add(end)
            reserved.update(leg)
            if action:
                commands.append(dict(id=mid, **action))
                planned[mid] = turn, start, leg
            bag = m.get("pocket") or {}
            LOG.info(f"{label} · {mid[:6]} {start}→{end} ({len(leg)}ш) · R {math.dist(start, center):.0f}"
                     f" · HP {m.get('hp',100)} · C{bag.get('coins',0)}/Ch{bag.get('cheese',0)}"
                     f" · {gear_badge(m.get('equipment'))} · иммунитет {m.get('immunityTurns',0)}/8")
        finished = time.monotonic()
        LOG.info(f"⏱️ Расчёт хода {turn}: {1000*(finished-t0):.1f} мс · команд {len(commands)}")
        if finished-t0 > 0.20:
            LOG.info(f"⏳ Ход {turn} · карта {1000*(updated_at-t0):.0f} мс · подготовка "
                     f"{1000*(routes_at-updated_at):.0f} мс · маршруты {1000*(finished-routes_at):.0f} мс"
                     f" · CPU процесса {1000*(time.process_time()-cpu_start):.0f} мс")
        return {"roundId": state["roundId"], "turnNo": turn, "mice": commands}, planned


def run_simulations():
    def test(title, ok):
        if not ok:
            raise AssertionError(title)
        LOG.info("✅ " + title)

    def mouse(mid, x, y, coins=0):
        return dict(id=mid, position=(x,y), hp=100, immunityTurns=8, pocket=dict(coins=coins))

    def snapshot(mice, **extra):
        return dict(roundId="sim", turnNo=100, size=[81,81], mice=mice,
                    cells=[(x,y) for x in range(2,42) for y in range(35,46)], **extra)

    pack = [mouse(str(i), 5, 36+i) for i in range(7)]
    cmd, p = Arena().plan(snapshot(pack, enemy=[dict(mouse("e",9,36),seenBy=["0"])]))
    test("Семь команд без расходования иммунитета", len(p)==7 and all("target" not in m for m in cmd["mice"]))
    test("Разные конечные клетки", len({route[-1] for _,_,route in p.values()})==7)
    cargo = mouse("c",36,40,5)
    cmd,p = Arena().plan(snapshot([cargo], evacuationCells=[[40,40]]))
    test("Доставка пяти монет", p["c"][2][-1]==(40,40))
    cmd,p = Arena().plan(snapshot([mouse("a",36,40,2)],coins=[[38,40]]))
    test("Остановка на монете", p["a"][2][-1]==(38,40))
    a = Arena()
    cmd,p = a.plan(snapshot([cargo], evacuationCells=[[40,40]], traps=[dict(position=[38,40],type="teleport")]))
    test("Обход телепорта", (38,40) not in p["c"][2])
    cmd,p = Arena().plan(snapshot([dict(cargo,hp=50,pocket=dict(cheese=1,coins=3))]))
    test("Лечение носителя", cmd["mice"][0].get("heal")==1)
    a = Arena()
    for turn in range(30):
        state = snapshot([mouse("a",5,40,1)])
        state["turnNo"] = turn
        cmd,_ = a.plan(state)
    test("Носитель остаётся в игре", not cmd.get("recall"))
    line = snapshot([dict(mouse("c", 36, 40, 4), equipment={"cap": 1})],
                    evacuationCells=[[40,40]], traps=[dict(position=[38,40],type="hatch")])
    line["cells"] = [(x,40) for x in range(36,41)]
    line["walls"] = [(x,y) for x in range(36,42) for y in (39,41)] + [(35,40)]
    plain = dict(mouse("c",36,40),pocket={"cheese":1})
    _, unprotected = Arena().plan(dict(line,mice=[plain]))
    test("Запас сыра не разрешает шаг на активный люк",
         (38,40) not in unprotected.get("c",(0,0,()))[2])
    a = Arena()
    _, a.previous = a.plan(line)
    test("Кепка при единственном проходе через люк", a.previous["c"][2][-1] == (38,40))
    line.update(turnNo=101, traps=[], moves=[dict(mouseId="c",steps=2,reason="trap",position=[38,40],alive=True)])
    line["mice"] = [mouse("c",38,40,4)]
    _, p = a.plan(line)
    test("Проход после срабатывания люка", a.traps[38,40] == 105 and p["c"][2][-1] == (40,40))
    line.update(turnNo=102, mice=[], moves=[dict(mouseId="c",steps=2,position=[40,40],alive=True)])
    a.previous = p
    a.plan(line)
    test("Сверка эвакуации", a.delivered == 1)
    shared = Arena()
    shared.plan(snapshot([mouse("a",34,40), mouse("b",35,40,3)]))
    shared.previous = {"a": (100, (34,40), ((35,40),(36,40),(37,40)))}
    snap = snapshot([mouse("a",33,41), mouse("b",35,40,3)], evacuationCells=[[40,40]],
                    moves=[dict(mouseId="a",steps=2,reason="teleport",position=[33,41],alive=True)])
    snap["turnNo"] = 101
    _, p = shared.plan(snap)
    test("Чужая находка защищает носителя сразу", (36,40) in shared.teleports
         and (36,40) not in p["b"][2] and (33,41) not in shared.teleports)
    test("Скачок и неисполненный хвост не входят в память", len(shared.edge_use) == 1)
    shared.plan(dict(snapshot([]),turnNo=102))
    shared.plan(dict(snapshot(pack),turnNo=105))
    test("После респавна вход закрыт на N+5", (36,40) in shared.active_traps)
    test("На следующей карте знания пусты", not Arena().known_traps)
    key = (True, 2)
    shared.probes["x"] = (105, (9,40), key)
    shared.learn_path("x", (8,40), ((9,40),), 0, "collision", 106)
    test("Столкновение не считается стеной", shared.opening_probability(key) == 0.5)
    shared.learn_path("x", (8,40), ((9,40),), 0, "wall", 106)
    test("Стена снижает оценку похожих проходов", shared.opening_probability(key) < 0.5)
    shared.learn_path("y", (12,40), tuple((x,40) for x in range(13,19)), 6, "", 107)
    shared.learn_path("y", (18,40), ((17,40),), 1, "", 108)
    test("Память продвижения и возвратов", shared.gain[(12,40),(13,40)] == 6
         and shared.returns[(17,40),(18,40)] == 1)
    hurt = dict(mouse("carrier", 34, 40), hp=50, pocket=dict(coins=4, cheese=2))
    a = Arena()
    a.previous = {"carrier": (99, (33,40), ((34,40),))}
    state = snapshot([hurt], moves=[dict(mouseId="carrier", steps=1, alive=True,
                                         reason="trap", position=[34,40])], bags=[dict(position=[37,40])])
    cmd, _ = a.plan(state)
    test("Ход 484. После люка сначала лечимся", cmd["mice"][0].get("heal") == 1)
    a = Arena()
    a.plan(snapshot([mouse("lost",35,40)]))
    state = snapshot([], moves=[dict(mouseId="lost", reason="trap", alive=False, position=[36,40])])
    a.plan(dict(state,turnNo=101))
    state = snapshot([dict(mouse("second",34,40,3),hp=50)], evacuationCells=[[40,40]])
    _, plans = a.plan(dict(state,turnNo=239))
    test("Подозрение на люк сохраняется через 138 ходов", (36,40) in a.suspected
         and (36,40) not in plans["second"][2] and plans["second"][2])
    a = Arena()
    bag = (38,40)
    a.plan(snapshot([mouse("a",32,40)], bags=[dict(position=bag)]))
    state = snapshot([mouse("b",36,40)])
    state["cells"].remove(bag)
    _, plans = a.plan(dict(state,turnNo=101))
    test("Союзник помнит закрытый мешок вне обзора", plans["b"][2][-1] == bag)
    state["cells"].append(bag)
    a.plan(dict(state,turnNo=102))
    test("Исчезнувший мешок удаляется после повторного обзора", bag not in a.bag_seen)
    solo = dict(mouse("solo",5,40), hp=50)
    state = dict(snapshot([solo]), size=[823,823], cells=[(x,40) for x in range(1,12)])
    a = Arena()
    for t in range(100,129):
        cmd,_ = a.plan(dict(state,turnNo=t))
    test("Застрявшая пустая одиночка далеко от центра", cmd.get("recall"))
    solo["pocket"]["coins"] = 1
    cmd,_ = a.plan(dict(state,turnNo=129))
    test("Одна монета запрещает отзыв даже при простое", not cmd.get("recall"))

    # Аналог хода 800. Три носителя у развилки, две дуги и коридор внутрь.
    floor = {(x,616) for x in range(377,446)} | {(411,y) for y in range(602,617)}
    tips = {(376,616),(446,616),(411,601)}
    walls = {q for p in floor for q in neighbors(p)} - floor - tips
    group = [mouse("a",406,616,7), mouse("b",411,616,5), mouse("c",416,616,4)]
    state = dict(roundId="arc", turnNo=800, size=[823,823], cells=list(floor), walls=list(walls), mice=group)
    a = Arena()
    _, plans = a.plan(state)
    test("Две стороны кольца и отдельная проверка ветки",
         plans["a"][2][0] == (405,616) and plans["c"][2][0] == (417,616)
         and plans["b"][2][0] == (411,615))
    a.plan(dict(state, turnNo=801, mice=[]))
    test("Командная история секторов переживает потерю отряда",
         a.team_visits[chunk_of((411,616))] > 0 and not Arena().team_visits)

    # Разведчик открыл продолжение, затем исчез. Для носителя путь к
    # нему начинается с бокового отрезка, противоположного ближайшей щели.
    floor.update((411,y) for y in range(580,602))
    walls = {q for p in floor for q in neighbors(p)} - floor - {(376,616),(446,616),(411,579)}
    state.update(cells=list(floor), walls=list(walls), mice=[mouse("s",411,581),mouse("b",435,616,5)])
    a = Arena()
    a.plan(state)
    _, plans = a.plan(dict(state, turnNo=801, mice=state["mice"][1:]))
    test("Проход запомнен после потери разведчика",
         a.gate_dist.get((435,616)) == 60 and plans["b"][2][0] == (434,616))
    trap = dict(type="teleport", position=[420,616])
    _, plans = a.plan(dict(state, turnNo=802, mice=state["mice"][1:], traps=[trap]))
    test("Новый телепорт разрывает общий маршрут", (435,616) not in a.gate_dist)

    # Ход 839. Добавляем проверенный обход на четыре шага длиннее.
    a = Arena()
    safe = {(607,267),(607,266),(606,266),(605,266),(604,266),(604,267),(604,268)}
    a.safe_walked.update(safe)
    wounded = dict(mouse("b",607,268,7), hp=25, equipment={"belt":True})
    state = dict(roundId="hurt",turnNo=839,size=[823,823],mice=[wounded],
                 cells=list(safe | {(607,268),(606,268),(605,268)}),cheese=[[604,268]])
    a.safe_walked.add((605,268))
    _, plans = a.plan(state)
    test("Раненый носитель идёт за сыром по проверенному обходу",
         plans["b"][2] and set(plans["b"][2]) <= safe)

    outer = [dict(mouse(str(i),408+i,795),speed=8) for i in range(7)]
    state = dict(roundId="groups", turnNo=30, size=[823,823], mice=outer,
                 cells=[(x,y) for x in range(400,424) for y in range(785,797)])
    a = Arena()
    a.plan(state)
    test("Семь мышей разделены на три группы", sorted(Counter(a.groups.values()).values()) == [2,2,3])
    old = a.guides[0]
    outer[int(old)]["hp"] = 50
    a.plan(dict(state,turnNo=31))
    test("Проводника с 50 HP сменяет здоровая мышь", a.guides[0] != old and a.escort.get(old) == a.guides[0])

    # Подтверждены пять шагов, шестой упёрся в стену. Срезать изгиб нельзя.
    a = Arena()
    path = ((12,40),(12,41),(13,41),(14,41),(14,40),(15,40))
    a.escort["b"] = "s"
    a.last_pos["s"] = path[4]
    a.learn_path("s",(11,40),path,5,"wall",20)
    trail = a.follow_trail("b",(11,40),8,set(),{path[4]},set())
    test("Идём точно по следу без срезания угла", trail == path[:4] and path[5] not in a.confirmed)
    a.known_traps.add(path[2])
    test("Люк обрывает след до опасного шага",
         a.follow_trail("b",(11,40),8,set(),{path[4]},set()) == path[:2])
    a.known_traps.clear()
    a.ghost_ball_danger.add(path[1])
    test("След перекрыт прогнозом шара",
         a.follow_trail("b",(11,40),8,a.ghost_ball_danger,{path[4]},set()) == path[:1])

    a = Arena()
    a.map_size = (823,823)
    path = tuple((411,y) for y in range(719,678,-1))
    a.learn_path("s",(411,720),path,len(path),"",10)
    a.floor.update(a.confirmed)
    a.frontiers.add(path[-1])
    a.remember_routes()
    test("Обратный поиск по пройденному коридору", a.saved_leg((411,720),8,set(),set()) == path[:8])
    test("Новая опасность перекрывает старый маршрут", a.saved_leg((411,720),8,{path[3]},set()) == path[:3])
    start = (411,725)
    a.floor.update((411,y) for y in range(720,726))
    a.connect_routes([start],set(),math.inf)
    test("Выход на след с соседней ветки", a.saved_leg(start,8,set(),set()) ==
         tuple((411,y) for y in range(724,716,-1)))
    test("Носитель не копирует непроверенный подход", not a.saved_leg(start,8,set(),set(),True))
    a.connect_routes([start],{(411,710)},math.inf)
    test("Разрыв дальше одного хода отменяет подход", start not in a.connections)
    a.frontiers.clear()
    a.connect_routes([start],set(),math.inf)
    test("Изученный тупик исключён", not a.connections)

    a = Arena()
    solo = dict(mouse("last",411,645),hp=25)
    state = dict(snapshot([solo]),size=[823,823],cells=[(411,645)])
    for t in range(649,691):
        solo["position"] = (411,625 if t == 658 else 645)
        cmd,_ = a.plan(dict(state,turnNo=t,cells=[solo["position"]]))
    test("Отзыв раненой одиночки после петли у кольца", cmd.get("recall"))
    solo["pocket"]["coins"] = 5
    cmd,_ = a.plan(dict(state,turnNo=691))
    test("Сохраняем пять монет у кольца", not cmd.get("recall"))
    solo["pocket"]["coins"] = 0
    a.solo_area.extend([True]*8)
    cmd,_ = a.plan(dict(state,turnNo=692))
    test("Исследование новых секторов защищает от отзыва", not cmd.get("recall"))

    a = Arena()
    state = snapshot([dict(mouse("c",36,40,5),hp=50)],bags=[dict(position=[37,40])],
                     evacuationCells=[[40,40]])
    _,plans = a.plan(state)
    test("Ход 809. Носитель пяти монет обходит неизвестный мешок",
         plans["c"][2] and (37,40) not in plans["c"][2])
    a = Arena()
    a.suspected[(37,40)] = 10
    _,plans = a.plan(snapshot([mouse("a",36,40)],bags=[dict(position=[37,40])]))
    test("Здоровый разведчик не проверяет мешок на месте гибели", (37,40) not in plans["a"][2])
    a = Arena()
    state = snapshot([mouse("a",30,40),mouse("b",30,41)],cheese=[[37,40]])
    a.plan(state)
    owner = a.cheese_owner.get((37,40))
    a.plan(dict(state,turnNo=101,mice=list(reversed(state["mice"]))))
    test("Сыр закреплён за одной мышью", owner and a.cheese_owner.get((37,40)) == owner)
    a.plan(dict(state,turnNo=102,mice=[m for m in state["mice"] if m["id"] != owner]))
    test("Потерянная заявка на сыр передана соседу", a.cheese_owner.get((37,40)) in {"a","b"}-{owner})

    a = Arena()
    ball = dict(type="ball", position=(11,40), facing="right")
    corridor = [(x,40) for x in range(10,31)]
    state = dict(roundId="balls",turnNo=100,size=[81,81],mice=[mouse("b",30,41,4)],
                 cells=corridor+[(20,39),(20,38),(32,40)], walls=[(9,40),(31,40)],traps=[ball])
    a.suspected[(24,40)] = 103
    a.suspected[(20,39)] = 103
    a.plan(state)
    test("До обеих стен нет стационарных ловушек, за поворотом статус неизвестен",
         a.ball_lanes == set(corridor) and (24,40) not in a.suspected and (20,39) in a.suspected)
    test("Прогноз шара не выдаёт коридор за пройденный след",
         not a.confirmed and (14,40) in a.ball_tracks[0] and (22,40) in a.ball_buffer)
    a.plan(dict(state,turnNo=106,cells=[],traps=[]))
    # Шесть ходов по шесть клеток из x=11 с отскоками у 30 и 10.
    test("Скрытый шар после шести ходов и двух отскоков",
         a.ghost_ball_danger == {(x,40) for x in range(10,14)} and (19,40) in a.ball_buffer)
    a.plan(dict(state,turnNo=107,cells=corridor,traps=[]))
    test("Противоречие в обзоре отменяет прогноз, геометрия сохраняется",
         not a.ghost_ball_danger and a.ball_lanes == set(corridor))
    a.plan(dict(state,turnNo=108))
    a.plan(dict(state,turnNo=109,cells=[],traps=[dict(ball,position=(29,40),facing="left")]))
    test("Новое наблюдение на той же полосе заменяет старый прогноз",
         not a.ghost_ball_danger and len(a.ball_memory)==1)
    a = Arena()
    a.plan(dict(state,cells=corridor[:4]+corridor[5:]))
    test("Неизвестный участок разрывает разметку", (15,40) not in a.ball_lanes)
    a.plan(dict(state,turnNo=101,cells=[(14,40)],traps=[]))
    test("Общая карта продлевает полосу после открытия разрыва", (30,40) in a.ball_lanes)
    a = Arena()
    a.plan(dict(state,traps=[dict(ball,facing="up")],cells=[(11,40),(11,39),(11,38),(12,40)]))
    test("Вертикальный шар не очищает боковые ветки", a.ball_lanes == {(11,40),(11,39),(11,38)})
    a = Arena()
    a.plan(dict(state,traps=[dict(type="ball",position=(11,40))]))
    test("Без направления известно только положение шара", a.ball_lanes == {(11,40)})
    state = snapshot([dict(mouse("b",36,40,4),speed=8)],
                     evacuationCells=[(38,40),(36,45)],cheese=[(36,39)])
    _,plans = Arena().plan(state)
    test("Четыре монеты сдаём на ближайшем выходе без крюка за сыром",
         plans["b"][2][-1] == (38,40))
    state["traps"] = [dict(type="ball",position=(38,38),facing="down")]
    _,plans = Arena().plan(state)
    test("Путь шара закрывает ближайший выход", plans["b"][2][-1] == (36,45))
    return 0


def request(connection, token, path, payload, timeout):
    headers = {"X-Auth-Token": token, "Accept": "application/json"}
    body = None
    if payload is not None:
        body = json.dumps(payload).encode()
        headers["Content-Type"] = "application/json"
    connection.timeout = timeout
    if connection.sock is not None:
        connection.sock.settimeout(timeout)
    try:
        connection.request("GET" if payload is None else "POST", path, body=body, headers=headers)
        response = connection.getresponse()
        raw = response.read()
    except (HTTPException, OSError):
        connection.close()
        raise
    try:
        data = json.loads(raw)
    except (ValueError, UnicodeError):
        data = None
    return response.status, data, response.getheader("Retry-After")


def retry_delay(header):
    if header is not None:
        try:
            seconds = float(header)
        except ValueError:
            try:
                seconds = parsedate_to_datetime(header).timestamp() - time.time()
            except (ValueError, TypeError, OverflowError, OSError):
                seconds = 0
        if math.isfinite(seconds):
            return max(1.1, seconds)
    return 1.1


def timestamp(value):
    try:
        return datetime.fromisoformat(value).timestamp()
    except (TypeError, ValueError, OverflowError, OSError):
        return None


class RoundScore:
    def __init__(self, round_id, official, first_turn):
        self.round_id = round_id
        self.official = official
        self.period = None
        self.points = 0 if official and first_turn <= 1 else None
        self.local_score = 0
        self.table = ""
        self.checked_turn = None
        self.seen = set()

    @property
    def route(self):
        if not self.official:
            return "/api/scoreboard"
        return "/api/rounds" if self.period is None else "/api/logs"

    def current_score(self):
        return self.points if self.points is not None else self.local_score

    def update(self, route, data, turn):
        if route == "/api/scoreboard" and isinstance(data, dict):
            if data.get("roundId") != self.round_id:
                return
            teams = [
                row for row in data.get("teams") or []
                if isinstance(row, dict) and isinstance(row.get("team"), str) and type(row.get("score")) is int
            ]
            if teams:
                self.local_score = teams[0]["score"]
                self.table = " · ".join(f"{row['team']} {row['score']}" for row in teams)
                self.checked_turn = data.get("turnNo", turn)
        elif route == "/api/rounds" and isinstance(data, dict):
            for entry in data.get("rounds") or []:
                if isinstance(entry, dict) and entry.get("status") == "active":
                    start, end = timestamp(entry.get("startAt")), timestamp(entry.get("endAt"))
                    if start is not None and end is not None and start < end:
                        self.period = start, end
                    break
        elif route == "/api/logs" and isinstance(data, list) and self.period is not None:
            start, end = self.period
            for event in data:
                if not isinstance(event, dict):
                    continue
                event_time, message = event.get("time"), event.get("message")
                when = timestamp(event_time)
                if when is None or not start <= when <= end or not isinstance(message, str):
                    continue
                key = event_time, message
                if key in self.seen:
                    continue
                total, change = SCORE_TOTAL.search(message), SCORE_CHANGE.search(message)
                if total:
                    self.points = int(total[1])
                elif change and self.points is not None:
                    self.points = max(0, self.points + int(change[1] or 0) - int(change[2] or 0))
                if total or change:
                    self.seen.add(key)
            if self.points is not None:
                self.checked_turn = turn

    def label(self):
        if self.table:
            score = self.table
        elif self.points is not None:
            score = f"{self.points} · по журналу команды"
        else:
            return "🏆 Очки · ожидаю данные сервера"
        suffix = f" · сверено на ходу {self.checked_turn}" if self.checked_turn is not None else ""
        return f"🏆 Очки · {score}{suffix}"


def play(token, exit_cell, check_only, url, last_turn=None, ball_speed=6):
    address = urlsplit(url)
    connection_type = HTTPSConnection if address.scheme == "https" else HTTPConnection
    connection = connection_type(address.hostname, address.port, timeout=3.5)
    try:
        return run_arena(connection, token, exit_cell, check_only, url, last_turn, ball_speed)
    finally:
        connection.close()


def run_arena(connection, token, exit_cell, check_only, url, last_turn=None, ball_speed=6):
    arena = None
    score = None
    next_score_poll = -math.inf
    last_state = None
    conflicts = 0
    requests = deque(maxlen=BOT_REQUESTS_PER_SECOND)
    official = url in (SERVERS["test"], SERVERS["prod"])

    def call(path, payload=None, deadline=math.inf):
        now = time.monotonic()
        wait_until = max(now, requests[0] + 1.03) if len(requests) == requests.maxlen else now
        if path == "/api/arena" and not check_only and len(requests) >= BOT_REQUESTS_PER_SECOND - 1:
            wait_until = max(wait_until, requests[-(BOT_REQUESTS_PER_SECOND - 1)] + 1.03)
        if wait_until + 0.05 >= deadline:
            return 0, {}, None
        if wait_until > now:
            time.sleep(wait_until - now)
        sent_at = time.monotonic()
        if sent_at + 0.05 >= deadline:
            return 0, {}, None
        requests.append(sent_at)
        timeout = max(0.15, min(3.5, deadline - sent_at))
        return request(connection, token, path, payload, timeout)

    LOG.info(f"🌐 DatsEscape [{CODENAME}] v{VERSION} · сервер {url}")
    if not check_only:
        LOG.info(
            f"📶 Лимит команды {TEAM_REQUESTS_PER_SECOND}/с · бот до {BOT_REQUESTS_PER_SECOND}/с · "
            f"резерв для UI {UI_REQUESTS_RESERVED}/с"
        )
    while True:
        try:
            status, state, retry_after = call("/api/arena")
            if status in (401, 403):
                LOG.info(f"❌ Сервер отклонил токен (HTTP {status}).")
                return 1
            if status == 429:
                pause = retry_delay(retry_after)
                LOG.info(f"📶 Общий лимит команды · GET получил HTTP 429 · пауза {pause:.2f} с")
                if check_only:
                    return 1
                time.sleep(pause)
                continue
            if status != 200 or not isinstance(state, dict):
                LOG.info(f"⚠️ Арена · HTTP {status} · {state}")
                if check_only:
                    return 1
                time.sleep(1.2)
                continue
            if check_only:
                LOG.info(
                    f"✅ Подключение подтверждено · раунд {state.get('roundId')} · ход {state.get('turnNo')} · "
                    f"мышей {len(state.get('mice') or [])}"
                )
                if state.get("waitingForPlayers"):
                    LOG.info("⏸️ Арена ждёт подключения игроков.")
                return 0
            if not state.get("roundId") or "turnNo" not in state:
                LOG.info("⏸️ Ожидаю активный раунд.")
                time.sleep(1.2)
                continue

            key = state["roundId"], state["turnNo"]
            seconds = state.get("nextTurnIn", 0.6)
            deadline = time.monotonic() + max(0, seconds if isinstance(seconds, (int, float)) else 0.6)
            fresh = last_state is None or key[0] != last_state[0] or key[1] > last_state[1]
            if fresh:
                LOG.info(TURN_SEPARATOR)
                if last_state is None or key[0] != last_state[0]:
                    arena = Arena(exit_cell, last_turn, ball_speed)
                    LOG.info("🧠 Только прохождение · иммунитет до 8 ходов")
                    score = RoundScore(key[0], official, key[1])
                    next_score_poll = -math.inf
                    conflicts = 0
                    LOG.info(f"🏁 Раунд {key[0]} · запуск [{CODENAME}]")
                last_state = key
                LOG.info(f"🗺️ Ход {key[1]} · мышей {len(state.get('mice') or [])}")
                LOG.info(score.label())
                network_margin = min(0.12, max(0.055, (deadline - time.monotonic()) * 0.25))
                commands, planned = arena.plan(state, deadline - network_margin, score.current_score())
                arena.previous = {}
                if commands["mice"] or commands.get("recall"):
                    status, reply, retry_after = call("/api/move", commands, deadline)
                    errors = (reply.get("errors") or []) if isinstance(reply, dict) else []
                    if status == 200 and isinstance(reply, dict) and reply.get("code") == 0 and not errors:
                        conflicts = 0
                        arena.previous = planned
                        LOG.info(f"📨 Принято команд: {len(planned)}")
                    elif "command already submitted this turn" in str(errors).lower():
                        conflicts += 1
                        LOG.info(f"🚦 Ход {key[1]} · сервер уже принял пакет для команды ({conflicts}/3)")
                        if conflicts >= 3:
                            LOG.info("🛑 Сервер трижды сообщил, что ход занят. Проверь, не отправляет ли UI POST /api/move.")
                            return 1
                    elif status == 0:
                        LOG.info("⌛ До следующего хода не хватило времени на отправку.")
                    elif status in (401, 403):
                        LOG.info(f"❌ Команды отклонены (HTTP {status}). Проверь токен.")
                        return 1
                    elif status == 429:
                        pause = retry_delay(retry_after)
                        LOG.info(f"📶 Общий лимит команды · POST получил HTTP 429 · пауза {pause:.2f} с")
                        time.sleep(pause)
                        continue
                    else:
                        LOG.info(f"⚠️ Команды отклонены · HTTP {status} · {reply}")

                now = time.monotonic()
                slot_free = len(requests) < requests.maxlen or requests[0] + 1.03 <= now
                if now >= next_score_poll and slot_free and deadline - now >= 0.25:
                    route = score.route
                    next_score_poll = now + SCORE_REFRESH_SECONDS
                    try:
                        status, data, retry_after = call(route, deadline=min(deadline - 0.06, now + 0.6))
                    except (HTTPException, OSError, ValueError):
                        LOG.info("🏆 Не удалось обновить очки · в логе остаётся последняя сверка")
                    else:
                        if status == 429:
                            pause = retry_delay(retry_after)
                            LOG.info(f"📶 Обновление счёта получило HTTP 429 · пауза {pause:.2f} с")
                            time.sleep(pause)
                            continue
                        if status == 200:
                            before = score.label()
                            score.update(route, data, key[1])
                            if route == "/api/rounds" and score.period is not None:
                                next_score_poll = now
                            elif score.label() != before:
                                LOG.info(score.label())
            time.sleep(max(0.10 if fresh else 0.26, deadline + 0.06 - time.monotonic()))
        except (HTTPException, OSError, ValueError) as error:
            LOG.info(f"⚠️ Ошибка соединения или ответа сервера · {type(error).__name__}")
            if check_only:
                return 1
            time.sleep(1.2)


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    parser = argparse.ArgumentParser(description=f"Агент DatsEscape [{CODENAME}] v{VERSION}")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--demo", action="store_true", help="Пример хода без подключения")
    mode.add_argument("--sim", action="store_true", help="Запустить локальные симуляции")
    mode.add_argument("--check", action="store_true", help="Только проверить подключение")
    parser.add_argument(
        "--server",
        choices=SERVERS,
        default="test",
        help="test/prod — официальные серверы",
    )
    parser.add_argument("--strategy", choices=("escape", "hybrid", "pvp"), default="escape",
                        help="Прохождение. Устаревшие режимы запускают тот же алгоритм.")
    parser.add_argument("--url", help="Явный URL сервера (перекрывает --server)")
    parser.add_argument("--token", help="Явный X-Auth-Token (иначе берётся из окружения)")
    parser.add_argument("--exit", nargs=2, type=int, metavar=("X", "Y"), help="Известная клетка выхода")
    parser.add_argument("--last-turn", type=int, help="Известный номер последнего хода")
    parser.add_argument("--ball-speed", type=int, choices=(4, 6), default=6, help="Скорость шара по версии правил")
    args = parser.parse_args()
    offline = args.demo or args.sim
    url = (args.url or SERVERS[args.server]).rstrip("/")
    token_var = "DATSESCAPE_TOKEN" if args.server in ("test", "prod") else "DATSESCAPE_LOCAL_TOKEN"
    token = (args.token or os.environ.get(token_var, "")).strip() if not offline else ""
    if not offline and not token and sys.stdin.isatty():
        token = getpass.getpass(f"Токен для {url}: ").strip()
    configure_logging(token, file_output=not offline)

    if args.sim:
        return run_simulations()

    if args.demo:
        LOG.info(f"🧪 Локальное демо [{CODENAME}] v{VERSION}")
        LOG.info(TURN_SEPARATOR)
        Arena().plan({
            "roundId": "demo", "turnNo": 10, "size": [20, 20],
            "mice": [
                {"id": "Авангард", "position": [2, 2], "hp": 100, "facing": "right", "equipment": {"cap": 1}},
                {"id": "Ударник1", "position": [6, 5], "hp": 100, "facing": "up"},
                {"id": "Ударник2", "position": [4, 2], "hp": 100, "facing": "right"},
            ],
            "enemy": [{"id": "Одиночка", "position": [6, 2], "hp": 70, "facing": "right", "equipment": {"armor": 1}, "seenBy": ["Авангард", "Ударник1", "Ударник2"]}],
            "cells": [[x, y] for x in range(10) for y in range(8)],
        })
        return 0

    if not token:
        LOG.info(f"🔑 Для {url} укажи {token_var} в PyCharm или введи токен в терминале.")
        return 1
    exit_cell = tuple(args.exit) if args.exit else None
    if args.check:
        return play(token, exit_cell, True, url, args.last_turn, args.ball_speed)
    with turn_session(f"{token_var}:{token}") as acquired:
        if not acquired:
            LOG.info("🔒 Агент с этим токеном уже запущен на этом компьютере.")
            return 1
        return play(token, exit_cell, False, url, args.last_turn, args.ball_speed)


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except KeyboardInterrupt:
        if LOG.handlers:
            LOG.info("🛑 Агент остановлен.")
        else:
            print("🛑 Агент остановлен.")
