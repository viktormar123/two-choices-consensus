# One all-distinct run at n = 2^20, recorded twice with the same seed:
# pass 1 finds the winning opinion, pass 2 records its size, the largest size
# and the number of surviving opinions every `every` rounds (Section 4 text).
import numpy as np
from math import log
import sim

def trace(n, seed, every, watch=None):
    rng = np.random.default_rng(seed)
    lab = np.arange(n); c = np.ones(n, dtype=np.int64)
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
        if watch is not None and (t % every == 0 or cmax >= n):
            rows.append((t, int(c.max()), int(c[watch]), int((c > 0).sum())))
    return int(np.argmax(c)), t, rows

if __name__ == "__main__":
    n, seed = 2**20, 2026
    w, T, _ = trace(n, seed, 1)
    _, T2, rows = trace(n, seed, 200, watch=w)
    assert T == T2
    l = log(n)
    print("winner", w, "T log n / n = %.3f" % (T * l / n))
    with open("../figures/trajectory.dat", "w") as f:
        f.write("s maxsize winner survivors\n")
        for t, m, x, k in rows:
            f.write("%.4f %d %d %.6f\n" % (t * l / n, m, max(x, 1), k / n))
