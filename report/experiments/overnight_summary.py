# Summary of overnight_results.jsonl: medians, bootstrap intervals, gaps to the prediction.
import json, collections
import numpy as np
rng = np.random.default_rng(1)
runs = collections.defaultdict(list)
for line in open('overnight_results.jsonl'):
    d = json.loads(line)
    runs[(d['stage'], d.get('n'), d.get('name', 'distinct'))].append(d['y'])
pred = json.load(open('overnight_pred.json'))
def boot(y):
    y = np.array(y)
    m = np.median(rng.choice(y, (4000, len(y))), axis=1)
    return np.median(y), np.percentile(m, 2.5), np.percentile(m, 97.5), m.std(), y.std()
for (stage, n, name), y in sorted(runs.items(), key=lambda kv: (kv[0][0], kv[0][1] or 0, kv[0][2])):
    med, lo, hi, se, sd = boot(y)
    p = pred.get(f'{n}|{name}')
    ps = f'pred {p:.3f} gap {med - p:+.3f}' if isinstance(p, (int, float)) else ''
    print(f'{stage} n={n} {name:28s} runs {len(y):3d} med {med:.3f} [{lo:.3f},{hi:.3f}] se {se:.3f} sd {sd:.3f} {ps}')
