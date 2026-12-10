import numpy as np, sim, json, sys, time
from math import log, pi
from multiprocessing import Pool
KAP = 4 / pi**2

def fill(groups, n):
    """groups: list of sizes; remaining agents become singletons."""
    s = int(sum(groups)); assert s <= n
    return list(groups) + [1] * (n - s)

def equal(m, n):
    k, r = divmod(n, m); return [m] * k + ([r] if r else [])

def profiles(n):
    L = log(n); P = {}
    P["distinct"] = [1] * n
    for m in sorted({2, 3, 4, 6, 8, max(2, round(.25 * L)), max(2, round(.5 * L)), round(L), round(1.5 * L)}):
        P[f"equal m={m} ({m/L:.2f} l)"] = equal(m, n)
    for f in (.5, .8, .95):
        m = max(2, round(f * KAP * L)); P[f"1 seed m={m} ({f:.2f} kappa l)"] = fill([m], n)
    m = max(2, round(.9 * KAP * L))
    P[f"half mass in seeds m={m} (.9 kappa l)"] = fill([m] * (n // (2 * m)), n)
    P["half pairs, half singletons"] = fill([2] * (n // 4), n)
    m = round(L); P[f"10% mass in groups m={m} (l)"] = fill([m] * (n // (10 * m)), n)
    stair, s, sz = [], 0, 1
    sizes = [2**k for k in range(int(np.log2(L)) + 1)]
    for sz in sizes: stair += [sz] * ((n // len(sizes)) // sz)
    P["staircase 1,2,4,..,~l equal mass"] = fill(stair, n)
    return P

from functools import lru_cache
@lru_cache(maxsize=4)
def cached(n): return profiles(n)

def job(a):
    name, n, seed = a
    T = sim.run(cached(n)[name], np.random.default_rng(seed))
    return name, n, T * log(n) / n

if __name__ == "__main__":
    plan = [(2**16, 200), (2**18, 100), (2**20, 40)]
    tasks = []
    for n, R in plan:
        for name in profiles(n):
            tasks += [(name, n, (n * 1000003 + r * 7919 + len(name) * 104729 + sum(map(ord, name))) % 2**32) for r in range(R)]
    out = {}
    t0 = time.time()
    with Pool() as pool:
        for i, (name, n, y) in enumerate(pool.imap_unordered(job, tasks, chunksize=4)):
            out.setdefault(f"{n}|{name}", []).append(y)
            if i % 500 == 0: print(i, len(tasks), f"{time.time()-t0:.0f}s", flush=True)
    json.dump(out, open("results.json", "w"))
    print("done", f"{time.time()-t0:.0f}s")
