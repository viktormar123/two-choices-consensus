import numpy as np, sim, json
from math import log
from multiprocessing import Pool
def job(a):
    e, r = a; n = 2**e
    return e, sim.run([1]*n, np.random.default_rng(10**6*e + r)) * log(n) / n
if __name__ == "__main__":
    tasks = [(e, r) for e in (10, 12, 14, 16, 18, 20, 22) for r in range(100)]
    out = {}
    with Pool() as p:
        for e, y in p.imap_unordered(job, tasks, chunksize=2): out.setdefault(e, []).append(y)
    rng = np.random.default_rng(0); res = {}
    for e in sorted(out):
        y = np.array(out[e]); b = [np.median(rng.choice(y, len(y))) for _ in range(2000)]
        res[e] = [float(np.median(y)), *map(float, np.quantile(b, [.025, .975]))]
        print(e, res[e], flush=True)
    json.dump(res, open("distinct_curve.json", "w"))
