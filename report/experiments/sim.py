"""Exact synchronous q=2 unanimity-retention dynamics, sparse-event simulator.
Each agent independently adopts label i w.p. (c_i/n)^2 (two uniform samples with
replacement agree on i), regardless of its own label. So per round:
  A ~ Bin(n, S), S = sum c_i^2 / n^2;  adopters = A distinct uniform agents;
  each adopter's new label ~ c_i^2 (old config), sampled by uniform-agent + accept c/cmax.
"""
import numpy as np

def run(sizes, rng, max_rounds=None):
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
    return t

def sq_update(sq, c, old, new):
    # c already updated; recompute contribution of touched labels
    d = {}
    for i in old: d[i] = d.get(i, 0) + 1
    for i in new: d[i] = d.get(i, 0) - 1
    for i, delta in d.items():   # delta = before - after
        after = int(c[i]); before = after + delta
        sq += after * after - before * before
    return sq
