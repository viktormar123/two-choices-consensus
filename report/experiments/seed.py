"""One seed of M holders, every other opinion distinct, at n = 2^18.

Writes ../figures/seed.dat       (simulated median of T/a_n per seed size M, with a
                                  bootstrap 95% interval of the median as in distinct_curve.py)
   and ../figures/seed_pred.dat  (birth-death prediction of predict.py, L = 600 as in compare.py)
The x coordinate is lambda = M / log n. M = 1 is the all-distinct start.
Run from this folder: python3 seed.py   (about 11 CPU minutes, 2 minutes on 8 cores)
"""
import numpy as np, sim, time, resource
from math import log
from multiprocessing import Pool
from predict import predict

E = 18
N = 2**E
RUNS = 80
SIM_M = [1, 3, 5, 6, 7, 9, 12, 18, 25, 37]                        # lambda ~ 0.08 ... 2.97
PRED_M = list(range(1, 13)) + [14, 16, 18, 21, 25, 30, 37]


def start(M):
    return [M] + [1] * (N - M)


def groups(M):
    return {1: N} if M == 1 else {M: 1, 1: N - M}


def job(task):
    kind, M, r = task
    if kind == "pred":
        return kind, M, r, predict(groups(M), N, L=600)
    T = sim.run(start(M), np.random.default_rng((2242, E, M, r)))
    return kind, M, r, T * log(N) / N


if __name__ == "__main__":
    t0 = time.time()
    tasks = [("pred", M, 0) for M in PRED_M] + [("sim", M, r) for M in SIM_M for r in range(RUNS)]
    sims, preds = {}, {}
    with Pool(8) as pool:
        for i, (kind, M, r, y) in enumerate(pool.imap_unordered(job, tasks, chunksize=1)):
            if kind == "pred": preds[M] = y
            else: sims.setdefault(M, {})[r] = y
            if i % 200 == 0: print(i, len(tasks), f"{time.time() - t0:.0f}s", flush=True)
    ln = log(N)
    rng = np.random.default_rng(0)
    with open("../figures/seed.dat", "w") as f:
        f.write("M lambda median lo hi runs\n")
        for M in SIM_M:
            y = np.array([sims[M][r] for r in range(RUNS)])
            b = [np.median(rng.choice(y, len(y))) for _ in range(2000)]
            lo, hi = np.quantile(b, [.025, .975])
            f.write(f"{M} {M / ln:.4f} {np.median(y):.4f} {lo:.4f} {hi:.4f} {RUNS}\n")
            print(f"sim  M={M:2d} lambda={M / ln:.3f} median={np.median(y):.3f} [{lo:.3f}, {hi:.3f}]")
    with open("../figures/seed_pred.dat", "w") as f:
        f.write("M lambda pred\n")
        for M in PRED_M:
            f.write(f"{M} {M / ln:.4f} {preds[M]:.4f}\n")
            print(f"pred M={M:2d} lambda={M / ln:.3f} pred={preds[M]:.3f}")
    cpu = sum(getattr(resource.getrusage(w), a) for w in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN)
              for a in ("ru_utime", "ru_stime"))
    print(f"done, wall {time.time() - t0:.0f}s, CPU {cpu:.0f}s")
