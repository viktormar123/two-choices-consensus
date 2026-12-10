# The sharp worst-case consensus time of 2-Choices

Final project for CS 2242 (Probabilistic Analysis and Algorithms), Harvard, Fall 2026.

In synchronous 2-Choices on the complete graph, each of `n` agents samples two agents uniformly at random in every
round and adopts their opinion if the two agree. The report proves that the worst-case expected consensus time is
`(π²/4 + o(1)) · n / log n`. Any start whose largest group has `o(log n)` holders attains this bound.

**Read the report:** [`report/report.pdf`](report/report.pdf)

## Contents

- [`report/`](report): the report source, figures and bibliography.
- [`report/experiments/`](report/experiments): the simulator and the scripts behind the Experiments section. See its
  [README](report/experiments/README.md).
- [`lean/`](lean): a Lean 4 + Mathlib formalization of the report's results. It builds with no `sorry` and uses only
  Lean's standard axioms. Its [README](lean/README.md) maps each Lean theorem to the report.
- [`manuscript/`](manuscript): the longer working draft the report was condensed from. It has not been reviewed like
  the report.

## Building

From the repository root:

```bash
(cd report && tectonic -X compile -Z shell-escape report.tex)   # needs tectonic and pygments
(cd lean && lake exe cache get && lake build)                     # needs elan
(cd report/experiments && python3 validate.py)                    # needs numpy and scipy
```

## Use of AI

AI systems helped write the proofs, the text, the simulations and the Lean code. The report's "Use of AI" section
describes how.

## License

Code (`report/experiments/`, `lean/`) is under the [MIT License](LICENSE). The report, manuscript,
figures and bibliography are under [CC BY 4.0](LICENSE-CC-BY-4.0.md). `report/latex/arxiv.sty` is from
[kourgeorge/arxiv-style](https://github.com/kourgeorge/arxiv-style) under its own
[MIT license](report/latex/LICENSE-arxiv-style).
