# DatsEscape

A team competition bot that coordinates mice through a maze. It has to route several agents to the exit while predicting where a moving ball could intercept them.

## Interactive demo

Run `python demo.py` and open [the planner](http://127.0.0.1:8784/). Toggle traps around the courier and replay the next route calculated by Arena.plan. The board uses a synthetic turn and the actual competition planner. The preview stops at the end of a single turn, which may be short of the exit.

```mermaid
flowchart LR
    Turn --> Map --> Prediction[Ball trajectory] --> Routes --> Moves
```

## Run with Python 3.12

```sh
python dats_escape.py --demo
python dats_escape.py --sim
```

Both commands work offline. The demo shows a turn and the simulator exercises the decision logic without a game account. To repeat the simulations in Docker run `docker build -t escape . && docker run --rm escape`.

## License

[MIT](LICENSE) for the author’s original contributions only. This permission applies only to original material owned by Vagif Ismayilov. It does not cover other contributors' work, third-party code, competition frameworks, datasets, models, artwork or external services. Their respective terms continue to apply.
