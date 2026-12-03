# verify ChatGPT's claimed W(11) pentagon counterexample to G2 (n=5), using its form B
import itertools, numpy as np
from gq import eligible
q=11
def B(x,y): return (x[0]*y[2]+x[1]*y[3]-x[2]*y[0]-x[3]*y[1])%q
def norm(v):
    i=next(i for i in range(4) if v[i]%q); inv=pow(v[i],q-2,q); return tuple((x*inv)%q for x in v)
P=[v for v in itertools.product(range(q),repeat=4) if any(v) and v[next(i for i in range(4) if v[i])]==1]
idx={p:i for i,p in enumerate(P)}
def line(a,b): return frozenset(idx[norm(tuple((s*a[k]+t*b[k])%q for k in range(4)))] for s in range(q) for t in range(q) if (s,t)!=(0,0))
lines=set()
for i,a in enumerate(P):
    for b in P[i+1:]:
        if B(a,b)==0: lines.add(line(a,b))
lines=sorted(lines,key=sorted); lidx={L:j for j,L in enumerate(lines)}; n=len(P)
E=[(p,n+j) for j,L in enumerate(lines) for p in L]
print("points",n,"lines",len(lines),"edges",len(E))
pts=[(1,2,10,2),(1,1,10,1),(1,3,6,7),(1,7,3,10),(1,8,1,7)]
for i in range(5):
    for j in range(5):
        if i<j: print(i,j,"B",B(pts[i],pts[j]))
Ls=[n+lidx[line(pts[i],pts[(i+1)%5])] for i in range(5)]
A=[idx[p] for p in pts]; Es=set(E)
D={(A[i],Ls[i]) for i in range(5)}|{(A[(i+1)%5],Ls[i]) for i in range(5)}
extra=[(a,l) for a in A for l in Ls if (a,l) in Es and (a,l) not in D]
print("|D|",len(D),"extra incidences",extra)
N=n+len(lines)
E3=[e for e in E if e not in D]+[(x,N) for x in A+Ls]+[(x,N+1) for x in A+Ls]
ok,nb=eligible(N+2,E3,3); print("G2 pentagon eligible:",ok,"bad pairs",nb)
u=idx[norm((1,4,8,5))]; v=idx[norm((1,6,10,6))]
print("u on l_cd:",(u,Ls[2]) in Es,"v on l_ab:",(v,Ls[0]) in Es)
