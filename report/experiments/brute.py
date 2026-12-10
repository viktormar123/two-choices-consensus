import numpy as np
def run(sizes, rng):
    lab = np.repeat(np.arange(len(sizes)), sizes); n = lab.size; t = 0
    while not (lab == lab[0]).all():
        t += 1
        a = lab[rng.integers(0, n, n)]; b = lab[rng.integers(0, n, n)]
        lab = np.where(a == b, a, lab)
    return t
