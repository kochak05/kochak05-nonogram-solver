# Nonogram Solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/kochak05/kochak05-nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/kochak05/kochak05-nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram (paint-by-numbers) solver written from scratch in plain
TypeScript, no dependencies, for the make.fun bounty "Build the best
nonogram solver, 2 December 2026".

## How it works

- **Exact line solving:** each row and column is solved with a
  forward/backward dynamic program over its block placements. Every cell
  all placements agree on is forced; a line with no placement is a
  contradiction. Lines are re-solved to a fixed point.
- **Search:** when line solving stalls, the solver branches on the whole
  placement of the most constrained line (fewest placements), or on a
  single cell of the line with the fewest unknown cells as a fallback.
- **Deterministic:** the search is budgeted by counted work (line solves),
  never by the wall clock, so two runs write the same bytes.

## Run it

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` reads `/input/<id>/puzzle.txt` for each instance and writes
`/output/<id>/solution.txt` (`#` filled, `.` empty, one row a line).
It answers 10 instances in one run, inside a 60-second wall budget.
