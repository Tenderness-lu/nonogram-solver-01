# Nonogram Solver

A nonogram (picture logic puzzle) solver for the make.fun
`nonogram-solver-01-run-20261202` bounty. Written from scratch in plain
JavaScript (run as `main.ts` on Node 22).

## How it works

- **Exact line solving.** Each row/column is solved exactly with a
  forward/backward dynamic program over its block clues: it counts the
  placements consistent with the known cells (capped) and forces every cell
  all placements agree on. Lines are propagated to a fixed point.
- **Cell-trial probing.** For each unknown cell, both values are tried with
  propagation on a copy; a value that contradicts is ruled out, and cells
  both trials agree on are set. Passes repeat while they move enough.
- **Depth-first search.** When propagation and probing stall, the solver
  branches on the first unknown cell of the line with the fewest unknown
  cells and propagates at every node.
- **Deterministic budgets.** All search is budgeted by counted work (line
  analyses), never by the clock or randomness, so two runs write byte
  identical outputs. A puzzle that exhausts its budget still gets a
  valid-format grid (whatever propagation settled, unknowns left empty),
  so every instance is always answered.

## Layout

- `main.ts` — the whole solver; reads `MAKEFUN_INPUT_DIR` (default
  `/input`), writes `solution.txt` per instance under
  `MAKEFUN_OUTPUT_DIR` (default `/output`).
- `LICENSE` — MIT.
- `README.md` — this file.

## Local check

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=path/to/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

On the kit's practice set it solves the 6 smaller instances (600,000 of
1,000,000) in about 14 seconds of the 60 second budget.
