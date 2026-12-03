import random, sys, itertools
from gq import incidence, eligible
q=int(sys.argv[1]); k=int(sys.argv[2]); trials=int(sys.argv[3])
n,m,E=incidence(q); N=n+m; Es=set(E)
ptlines={}
for p,l in E: ptlines.setdefault(p,set()).add(l)
def collinear(p1,p2): return bool(ptlines[p1]&ptlines[p2])
def concurrent(l1,l2): return any(l1 in ptlines[p] and l2 in ptlines[p] for p in range(n))
random.seed(2); stats={}
for _ in range(trials):
    while True:
        D=random.sample(E,k); P=[d[0] for d in D]; L=[d[1] for d in D]
        if len(set(P))==k and len(set(L))==k and all((P[i],L[j]) not in Es for i in range(k) for j in range(k) if i!=j): break
    key=(sum(collinear(a,b) for a,b in itertools.combinations(P,2)), sum(concurrent(a,b) for a,b in itertools.combinations(L,2)))
    E3=[e for e in E if e not in set(D)]+[(p,N) for p in P]+[(l,N) for l in L]
    ok,nb=eligible(N+1,E3,3)
    stats.setdefault(key,[0,0]); stats[key][0]+=ok; stats[key][1]+=1
print(q,k,stats)
