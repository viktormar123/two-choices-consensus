"""Birth-death predictions for the overnight sweep sizes (same settings as compare.py: L=600)."""
import json
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import sweep
from predict import predict

def row(a):
    n, name = a
    g = dict(Counter(int(x) for x in sweep.profiles(n)[name]))
    return f"{n}|{name}", predict(g, n, L=600)

if __name__ == "__main__":
    tasks = [(n, name) for n in (2**22, 2**24) for name in sweep.profiles(n)]
    tasks += [(2**e, "distinct") for e in (26, 28)]
    out = {}
    with ProcessPoolExecutor(3) as ex:
        for k, p in ex.map(row, tasks):
            out[k] = p; print(k, round(p, 3), flush=True)
            json.dump(out, open("overnight_pred.json", "w"), indent=1)
