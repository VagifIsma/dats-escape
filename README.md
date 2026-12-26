# DatsEscape

A team competition bot that coordinates mice through a maze. It has to route several agents to the exit while predicting where a moving ball could intercept them.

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
