"""Interactive local demo. Run from this folder with Python 3.12."""
import json
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path
from urllib.parse import urlsplit, parse_qs

PORT = 8784
from dats_escape import Arena


def render(q):
    cells = [(x,y) for x in range(35,42) for y in range(38,43)]
    traps = [dict(position=[35+i%7,38+i//7], type="teleport")
             for i in range(2,32) if q["mask"] & (1 << (i-2)) and i not in (15,19)]
    mouse = dict(id="c", position=(36,40), hp=100, immunityTurns=8, pocket=dict(coins=5))
    state = dict(roundId="demo", turnNo=100, size=[81,81], mice=[mouse],
                 cells=cells, evacuationCells=[[40,40]], traps=traps,
                 walls=[(x,y) for x in range(34,43) for y in range(37,44) if (x,y) not in cells])
    _, paths = Arena().plan(state)
    return paths.get("c",(0,0,[]))[2]


class Handler(BaseHTTPRequestHandler):
    def do_GET(self):
        if self.headers.get("Host") not in (f"127.0.0.1:{PORT}", f"localhost:{PORT}"):
            return self.send_error(403)
        request = urlsplit(self.path)
        if request.path == "/":
            body = Path(__file__).with_name("demo.html").read_bytes()
            mime = "text/html"
        elif request.path == "/data" and self.headers.get("X-Demo") == "local":
            try:
                params = {k: int(v[0]) for k, v in parse_qs(request.query).items()}
                body = json.dumps(render(params)).encode()
                mime = "application/json"
            except (ValueError, IndexError, KeyError, TypeError):
                return self.send_error(400)
        else:
            return self.send_error(404)
        self.send_response(200)
        self.send_header("Content-Type", mime+"; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


if __name__ == "__main__":
    print(f"Open http://127.0.0.1:{PORT}", flush=True)
    HTTPServer(("127.0.0.1", PORT), Handler).serve_forever()

