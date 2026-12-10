import json, warnings
warnings.filterwarnings("ignore")
from predict import predict
out = {}
for e in (10, 12, 14, 16, 18, 20, 24, 26, 30, 40, 60, 80, 100, 140, 200):
    n = 2.0**e
    out[e] = {"bd": predict({1: n}, n, L=1200), "birth": predict({1: n}, n, L=1200, death=False)}
    print(e, out[e], flush=True)
json.dump(out, open("extrap.json", "w"))
