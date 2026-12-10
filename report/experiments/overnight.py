"""Overnight extension of the sweeps (2026-12-07): larger population sizes.

Stages run in order and each task result is appended to overnight_results.jsonl as soon
as it finishes, so partial output is usable.
  A  sweep, all start profiles of sweep.py, n = 2^22, 40 runs each
  B  all-distinct, n = 2^24, 100 runs
  C  sweep, all start profiles, n = 2^24, 40 runs each
  D  all-distinct, n = 2^26, 100 runs
  E  all-distinct, n = 2^28, 24 runs
Run: caffeinate -i uv run --with numpy --with scipy python3 overnight.py
"""
import json, sys, time
from math import log
from multiprocessing import Pool
import numpy as np
import sim, sweep

OUT = "overnight_results.jsonl"


def sweep_job(a):
    name, n, seed = a
    t0 = time.time()
    T = sim.run(sweep.cached(n)[name], np.random.default_rng(seed))
    return {"kind": "sweep", "name": name, "n": n, "seed": seed, "y": T * log(n) / n, "sec": time.time() - t0}


def distinct_job(a):
    e, r = a
    n = 2**e
    t0 = time.time()
    T = sim.run(np.ones(n, dtype=np.int64), np.random.default_rng(10**6 * e + r))
    return {"kind": "distinct", "e": e, "r": r, "y": T * log(n) / n, "sec": time.time() - t0}


def run_stage(label, fn, tasks, procs):
    t0 = time.time()
    print(f"stage {label}: {len(tasks)} tasks, {procs} processes", flush=True)
    with Pool(procs, maxtasksperchild=8) as pool, open(OUT, "a") as f:
        for i, res in enumerate(pool.imap_unordered(fn, tasks, chunksize=1)):
            res["stage"] = label
            f.write(json.dumps(res) + "\n"); f.flush()
            if i % 20 == 0:
                print(f"  {label} {i + 1}/{len(tasks)} {time.time() - t0:.0f}s", flush=True)
    print(f"stage {label} done {time.time() - t0:.0f}s", flush=True)


def sweep_tasks(n, R):
    return [(name, n, (n * 1000003 + r * 7919 + len(name) * 104729 + sum(map(ord, name))) % 2**32)
            for name in sweep.profiles(n) for r in range(R)]


if __name__ == "__main__":
    only = set(sys.argv[1:]) or set("ABCDE")
    if "A" in only: run_stage("A", sweep_job, sweep_tasks(2**22, 40), 10)
    if "B" in only: run_stage("B", distinct_job, [(24, r) for r in range(100)], 8)
    if "C" in only: run_stage("C", sweep_job, sweep_tasks(2**24, 40), 5)
    if "D" in only: run_stage("D", distinct_job, [(26, r) for r in range(100)], 5)
    if "E" in only: run_stage("E", distinct_job, [(28, r) for r in range(24)], 2)
    print("all done", flush=True)
