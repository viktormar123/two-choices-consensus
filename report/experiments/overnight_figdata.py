# Rewrites the rows log2n >= 24 of ../figures/simulation.dat from the all-distinct batches in
# overnight_results.jsonl (median and 95% bootstrap interval, 4000 resamples). Needs at least 20 runs per size.
import json, collections
import numpy as np
rng = np.random.default_rng(2)
ys = collections.defaultdict(list)
for line in open('overnight_results.jsonl'):
    d = json.loads(line)
    if d['kind'] == 'distinct':
        ys[d['e']].append(d['y'])
path = '../figures/simulation.dat'
rows = [l for l in open(path).read().splitlines() if l and (l.startswith('log2n') or int(l.split()[0]) < 24)]
for e in sorted(ys):
    y = np.array(ys[e])
    if len(y) < 20:
        continue
    m = np.median(rng.choice(y, (4000, len(y))), axis=1)
    med, lo, hi = np.median(y), np.percentile(m, 2.5), np.percentile(m, 97.5)
    rows.append(f'{e} {med:.4f} {lo:.4f} {hi:.4f} {med - lo:.4f} {hi - med:.4f}')
    print(e, len(y), rows[-1])
open(path, 'w').write('\n'.join(rows) + '\n')
