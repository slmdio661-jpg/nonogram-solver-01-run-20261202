# Nonogram Solver — make.fun nonogram-solver-01-run-20261202

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/slmdio661-jpg/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/slmdio661-jpg/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A deterministic Nonogram solver in a single TypeScript file (`main.ts`), Node 22, standard library only. No network, no randomness, no wall clock — two runs write the same bytes.

## Approach

A from-scratch CDCL SAT solver over an interval-offset encoding of the puzzle:

- **Encoding**: each row/column clue list is turned into CNF with an interval-offset scheme (compact — no pairwise at-most-one blowup), so a 60–70 puzzle stays at a manageable clause count instead of the ~860k clauses a naive encoding produces.
- **CDCL core**: watched literals, unit propagation, conflict analysis (1-UIP) with learned clauses, VSIDS variable ordering, and restarts — the machinery that lets it crack the 60–70 puzzles where line-DP + probing + backtracking stalls (the earlier line-DP solver solved 6/10 and failed every 60–70 puzzle).
- **Determinism**: no wall clock, no randomness; the same input always produces the same output bytes.

## Practice set (kit)

```
i001 22x17  SOLVED     i006 49x40  SOLVED
i002 23x20  SOLVED     i007 61x66  SOLVED
i003 30x24  SOLVED     i008 60x67  SOLVED
i004 26x21  SOLVED     i009 65x69  SOLVED
i005 44x43  SOLVED     i010 65x68  SOLVED
```

Score **1000000 / 1000000** (house baseline line-guess: 200000). Runtime ~1.8 s of the 60 s wall; two executions reproduce byte for byte. Eligible: ranked yes, prize yes.

It also scores 1000000 on three freshly drawn sets (10/10 each, 1.1–2.5 s per set), including every fresh 60–70 puzzle — the final ranking runs on a fresh set drawn from drand round 34527612 after the deadline, and this solver is built for exactly that.

## Usage

```sh
MAKEFUN_INPUT_DIR=<dir with <id>/puzzle.txt> MAKEFUN_OUTPUT_DIR=<out> node main.ts
```

Writes `<out>/<id>/solution.txt` (`#` filled, `.` empty) for every puzzle in the input directory.
