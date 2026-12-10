import json, numpy as np
from predict import predict
from concurrent.futures import ProcessPoolExecutor
R=json.load(open('results.json')); G=json.load(open('groups.json'))
def row(key):
    n=int(key.split('|')[0]); g={int(k):v for k,v in G[key].items()}
    return key,float(np.median(R[key])),predict(g,n,L=600),predict(g,n,L=600,death=False)
if __name__=="__main__":
    with ProcessPoolExecutor(6) as ex:
        for key,s,pb,p0 in ex.map(row,list(G)):
            n,nm=key.split('|',1)
            print("%-36s 2^%d  sim %.3f  pred(b-d) %.3f  pred(birth) %.3f"%(nm[:36],int(np.log2(int(n))),s,pb,p0),flush=True)
