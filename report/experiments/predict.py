# Finite-n scalar predictions for q=2 (time in units of n rounds: s = t/n).
#  model 'birth': pure birth rate j^2 (the explosion model, losses ignored)
#  model 'bd'   : birth j^2, death j*D with D = sum c^2/n frozen at its initial value
# Groups treated as independent; T ~ min over groups of (hit time of L) + n*tail(L).
import numpy as np
from math import log, pi
from scipy.sparse import diags
from scipy.sparse.linalg import expm_multiply
def hit_cdf(m, D, L, s_grid, death=True):
    j = np.arange(L + 1, dtype=float)
    b = j**2; d = j * D if death else 0 * j
    b[0] = b[L] = 0; d[0] = 0; d[L] = 0
    Q = diags([-(b + d), b[:-1], d[1:]], [0, 1, -1]).T.tocsr()   # generator transpose for p' = Q^T p
    p0 = np.zeros(L + 1); p0[m] = 1
    P = expm_multiply(Q, p0, start=0, stop=s_grid[-1], num=len(s_grid), endpoint=True)
    return P[:, L]
def predict(groups, n, L=1500, death=True, q=0.5):
    """groups: dict size->count. returns predicted median of T log n / n."""
    D = sum(m * m * k for m, k in groups.items()) / n
    s = np.linspace(0, 6 / log(n), 1600)    # step 6/1599 in units of n/log n
    logsurv = np.zeros_like(s)
    for m, k in groups.items():
        F = hit_cdf(m, D, L, s, death)
        logsurv += k * np.log1p(-np.minimum(F, 1 - 1e-300))
    Fmin = 1 - np.exp(logsurv)
    i = np.searchsorted(Fmin, q)
    si = s[i - 1] + (q - Fmin[i - 1]) / (Fmin[i] - Fmin[i - 1]) * (s[i] - s[i - 1])   # linear interpolation
    tail = log(L / (L - D)) / D if death else 1 / L      # deterministic remaining time from L, in units of n
    return (si + tail) * log(n)
if __name__ == "__main__":
    for n in (2**16, 2**18, 2**20):
        print(n, "distinct: birth-only %.3f   birth-death %.3f   (pi^2/4=%.3f)" % (
            predict({1: n}, n, death=False), predict({1: n}, n), pi**2 / 4))
