"""Seed sweep with the winner recorded (2026-12-07). Same starts and random streams as seed.py:
one seed of M holders (opinion 0), every other opinion distinct, n = 2^18, 80 runs per M.
run_winner is sim.run with the index of the winning opinion returned as well.
Writes seed_winner.json: per M, the number of runs won by the seed and a 95% Wilson interval.
"""
import json
import numpy as np
from math import log, sqrt
from multiprocessing import Pool

E = 18; N = 2**E; RUNS = 80
SIM_M = [1, 3, 5, 6, 7, 9, 12, 18, 25, 37]

def run_winner(sizes, rng, max_rounds=None):
    sizes = np.asarray(sizes, dtype=np.int64)
    n = int(sizes.sum())
    lab = np.repeat(np.arange(sizes.size), sizes)
    c = sizes.copy()
    sq = int((c * c).sum())
    cmax = int(c.max())
    t = 0
    while cmax < n:
        if max_rounds and t >= max_rounds: return None
        t += 1
        A = rng.binomial(n, sq / (n * n))
        if A == 0: continue
        adopters = rng.choice(n, size=A, replace=False) if A < n else np.arange(n)
        # sample A labels proportional to c^2 from the OLD configuration
        new = np.empty(0, dtype=np.int64)
        need = A
        while need:
            k = max(need * 2, 16)
            u = lab[rng.integers(0, n, size=k)]
            acc = u[rng.random(k) * cmax < c[u]]
            new = np.concatenate([new, acc[:need]]); need = A - new.size
        old = lab[adopters]
        np.subtract.at(c, old, 1); np.add.at(c, new, 1)
        lab[adopters] = new
        touched = np.concatenate([old, new])
        # incremental sum of squares is cheaper to recompute on touched labels
        sq = int((c * c).sum()) if A > 2000 else sq_update(sq, c, old, new)
        m = int(c[touched].max())
        if m > cmax: cmax = m
        elif t % 512 == 0: cmax = int(c.max())
    return t, int(np.argmax(c))

def sq_update(sq, c, old, new):
    # c already updated; recompute contribution of touched labels
    d = {}
    for i in old: d[i] = d.get(i, 0) + 1
    for i in new: d[i] = d.get(i, 0) - 1
    for i, delta in d.items():   # delta = before - after
        after = int(c[i]); before = after + delta
        sq += after * after - before * before
    return sq


def job(a):
    M, r = a
    t, w = run_winner([M] + [1] * (N - M), np.random.default_rng((2242, E, M, r)))
    return M, r, t * log(N) / N, w == 0


def wilson(k, n, z=1.96):
    p = k / n; d = 1 + z * z / n
    c = (p + z * z / (2 * n)) / d; h = z * sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return c - h, c + h


if __name__ == "__main__":
    res = {}
    with Pool(3) as pool:
        for M, r, y, won in pool.imap_unordered(job, [(M, r) for M in SIM_M for r in range(RUNS)], chunksize=4):
            res.setdefault(M, []).append((y, bool(won)))
    out = {}
    for M in SIM_M:
        k = sum(w for _, w in res[M]); lo, hi = wilson(k, RUNS)
        out[M] = {"lambda": M / log(N), "wins": k, "runs": RUNS, "lo": lo, "hi": hi,
                  "median": float(np.median([y for y, _ in res[M]]))}
        print(M, out[M], flush=True)
    json.dump(out, open("seed_winner.json", "w"), indent=1)
