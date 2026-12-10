import numpy as np, sim, brute
rng = np.random.default_rng(7)
for prof in ([3,2,2,1,1,1,1,1], [5]+[1]*9):
    R = 30000
    a = np.array([sim.run(prof, rng) for _ in range(R)]); b = np.array([brute.run(prof, rng) for _ in range(R)])
    se = np.sqrt(a.var()/R + b.var()/R)
    print(prof, "sparse mean %.3f  brute mean %.3f  z=%.2f  | P(T<=5) %.4f vs %.4f" % (a.mean(), b.mean(), (a.mean()-b.mean())/se, (a<=5).mean(), (b<=5).mean()))
    print("  deciles sparse", np.quantile(a, np.arange(1,10)/10).tolist())
    print("  deciles brute ", np.quantile(b, np.arange(1,10)/10).tolist())
