"""Candidate C: exact-series first-completion CDF, no simulation.
Run from any directory. Keeps the original expected-count data unchanged.
"""
from pathlib import Path
from math import log, pi, sqrt, exp, log1p, expm1

def first_cdf(c, exponent):
    logn = exponent * log(2)
    x = c / logn
    a = pi*pi/(4*x)
    logf = log(2*sqrt(pi/x)) - a + log1p(sum(
        exp(-((2*k+1)**2-1)*a) for k in range(1,20)))
    if logn + logf > 7:
        return 1.0
    return -expm1(exp(logn)*log1p(-exp(logf)))

def median(exponent):
    lo, hi = 1.6, 2.8
    for _ in range(60):
        mid=(lo+hi)/2
        if first_cdf(mid,exponent)<0.5: lo=mid
        else: hi=mid
    return (lo+hi)/2

out=Path(__file__).resolve().parent.parent/"figures/balance_probability.dat"
rows=[(1.6+i/1000, *(first_cdf(1.6+i/1000,e) for e in (20,80,320)))
      for i in range(1201)]
for k,e,target in ((1,20,2.0802),(2,80,2.3321),(3,320,2.4249)):
    assert all(0<=row[k]<=1 for row in rows)
    assert all(a[k]<=b[k] for a,b in zip(rows,rows[1:]))
    m=median(e)
    assert abs(m-target)<0.0001
    print(f"n=2^{e}: median {m:.6f}, probability {first_cdf(m,e):.6f}")
out.write_text("c n20 n80 n320\n"+"".join(" ".join(f"{x:.9f}" for x in row)+"\n" for row in rows))
