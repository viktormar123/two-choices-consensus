# Experiments for the CS 2242 report

Exact synchronous 2-Choices simulations and finite-n predictions (Section 5).

| File | Purpose |
|---|---|
| `sim.py` | exact sparse simulator (adoption is independent of the adopter's own opinion) |
| `brute.py`, `validate.py` | agent-by-agent reference simulator and the comparison against `sim.py` |
| `sweep.py` → `results.json` | adversarial start-profile sweep, n = 2^16, 2^18, 2^20 |
| `predict.py`, `compare.py` → `compare.log` | birth–death and pure-birth predictions vs. simulation (`groups.json` = profile group counts). `groups.json` lacks the staircase start, so its three rows at n = 2^16, 2^18 and 2^20 were computed later with the same `predict` call (L = 600) and the profile from `sweep.profiles`. They are appended at the end of `compare.log` |
| `distinct_curve.py` → `distinct_curve.json` | all-distinct medians, n = 2^10 … 2^22 (Figure 3(a)) |
| `extrap.py` → `extrap.json` | predictions up to n = 2^200 (Figure 3(a)). It absorbs at 1,200 holders instead of 600. Where both exist, its predictions differ from those with L = 600 by less than 0.001 |
| `overnight.py` → `overnight_results.jsonl` | larger sizes (2026-12-07): the sweep at n = 2^22 and 2^24 (40 runs per start), all-distinct batches at n = 2^24 and 2^26 (100 runs each). Stage E (n = 2^28) did not run |
| `overnight_predict.py` → `overnight_pred.json` | birth–death predictions for the `overnight.py` starts |
| `overnight_summary.py` | medians, bootstrap intervals and gaps to the prediction for `overnight_results.jsonl` (Table 2, columns 2^22 and 2^24) |
| `overnight_figdata.py` | rewrites the rows n ≥ 2^24 of `../figures/simulation.dat` from the all-distinct batches |
| `seed_winner.py` → `seed_winner.json` | how often one seed of M holders wins at n = 2^18, 80 runs per M (Section 5) |
| `trajectory.py` → `../figures/trajectory.dat` | one all-distinct run at n = 2^20, winner / largest / survivors every 200 rounds (no longer plotted) |
| `race.py` → `../figures/race.dat` | the same run as `trajectory.py`, group sizes over time (Figure 1(a)) |
| `balance_probability.py` → `../figures/balance_probability.dat` | probability that one of n pure birth processes has exploded by c · n/log n (Figure 1(b)) |
| `seed.py` → `../figures/seed.dat`, `../figures/seed_pred.dat` | one seed of M holders at n = 2^18, medians and predictions (Figure 3(b)) |

Run from this folder with Python 3 + numpy + scipy, e.g. `python3 validate.py`, `python3 sweep.py`,
or `uv run --with numpy --with scipy python3 overnight.py`.
`../figures/prediction.dat` was converted from `extrap.json` by hand. The rows of `../figures/simulation.dat` below
n = 2^24 were converted from `distinct_curve.json` by hand, and `overnight_figdata.py` writes the others.
Figure 2 (`../figures/split.dat`) is a schematic, not simulation output.
`results.json` holds 46 keys (n = 2^16, 2^18, 2^20) and `overnight_results.jsonl` the sweep at n = 2^22 and 2^24
(30 keys). At n = 2^16 the 0.80 and 0.95 seeds both have M = 4, so the 76 keys cover the 75 distinct
combinations of Section 5.
Predictions use a time grid of 1600 points with linear interpolation of the median (step ≈ 0.004 in T log n / n).
`validate.py` checks the two profiles quoted in Section 5 with 30,000 runs each.
