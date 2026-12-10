# Data for the race figure (fig:race): the all-distinct run of trajectory.py
# (n = 2^20, seed 2026), replayed with the same random stream.
# Pass 1 finds the winner and, for every opinion, its largest size during the run.
# Pass 2 records every 200 rounds the holder counts of the winner (w), of the K
# opinions with the largest peaks besides it (r1..rK), the size of the 100th
# largest group (k100) and the fraction of opinions still present (alive).
# The rows are checked against ../figures/trajectory.dat, which records the same run.
import numpy as np
from math import log
import sim


def replay(n, seed, every=None, watch=None, rank=100):
    """The round loop of trajectory.trace, unchanged, with extra recording."""
    rng = np.random.default_rng(seed)
    lab = np.arange(n); c = np.ones(n, dtype=np.int64)
    peak = np.ones(n, dtype=np.int64)
    sq, cmax, t, rows = n, 1, 0, []
    while cmax < n:
        t += 1
        A = rng.binomial(n, sq / (n * n))
        if A:
            adopters = rng.choice(n, size=A, replace=False) if A < n else np.arange(n)
            new = np.empty(0, dtype=np.int64); need = A
            while need:
                k = max(need * 2, 16)
                u = lab[rng.integers(0, n, size=k)]
                acc = u[rng.random(k) * cmax < c[u]]
                new = np.concatenate([new, acc[:need]]); need = A - new.size
            old = lab[adopters]
            np.subtract.at(c, old, 1); np.add.at(c, new, 1)
            lab[adopters] = new
            sq = int((c * c).sum()) if A > 2000 else sim.sq_update(sq, c, old, new)
            m = int(c[np.concatenate([old, new])].max())
            if m > cmax: cmax = m
            elif t % 512 == 0: cmax = int(c.max())
            peak[new] = np.maximum(peak[new], c[new])  # only gainers can set a new peak
        if watch is not None and (t % every == 0 or cmax >= n):
            kth = int(np.partition(c, n - rank)[n - rank])
            rows.append((t, int(c.max()), [int(x) for x in c[watch]], kth,
                         int((c > 0).sum())))
    return int(np.argmax(c)), t, peak, rows


if __name__ == "__main__":
    n, seed, every, K = 2**20, 2026, 200, 30
    w, T, peak, _ = replay(n, seed)
    peak[w] = -1
    runners = np.argsort(-peak, kind="stable")[:K]
    watch = np.concatenate([[w], runners])
    w2, T2, _, rows = replay(n, seed, every, watch)
    assert (w, T) == (w2, T2)
    ref = np.loadtxt("../figures/trajectory.dat", skiprows=1)
    assert len(rows) == len(ref)
    for (t, m, xs, _, a), (_, m0, x0, a0) in zip(rows, ref):
        assert m == m0 and max(xs[0], 1) == x0 and abs(a / n - a0) < 1e-6
    l = log(n)
    print("winner", w, "T =", T, "T/a_n = %.4f" % (T * l / n))
    print("runner peaks", peak[runners].tolist())
    print("present at round %d: %.4f" % (rows[-2][0], rows[-2][4] / n))
    with open("../figures/race.dat", "w") as f:
        f.write("u w " + " ".join("r%d" % i for i in range(1, K + 1)) + " k100 alive\n")
        for t, m, xs, kth, a in rows:
            f.write("%.5f " % (t * l / n) + " ".join("%d" % x for x in xs)
                    + " %d %.6f\n" % (kth, a / n))
