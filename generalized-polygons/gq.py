# W(q) symplectic generalized quadrangle for prime q; incidence graph; t=4 eligibility check
import itertools, random, sys
import numpy as np
from collections import deque

def pts_pg3(q):
    P=[]
    for v in itertools.product(range(q),repeat=4):
        if any(v):
            # normalize: first nonzero =1
            i=next(i for i in range(4) if v[i]); 
            if v[i]==1: P.append(v)
    return P
def symp(u,v,q):
    return (u[0]*v[1]-u[1]*v[0]+u[2]*v[3]-u[3]*v[2])%q
def norm(v,q):
    i=next(i for i in range(4) if v[i]%q); inv=pow(v[i],q-2,q)
    return tuple((x*inv)%q for x in v)
def W(q):
    P=pts_pg3(q); idx={p:i for i,p in enumerate(P)}
    lines=set()
    for a in P:
        for b in P:
            if a<b and symp(a,b,q)==0:
                L=frozenset(idx[norm(tuple((s*a[k]+t*b[k])%q for k in range(4)),q)] for s in range(q) for t in range(q) if (s,t)!=(0,0))
                lines.add(L)
    lines=sorted(lines,key=sorted)
    return len(P),lines
def incidence(q):
    n,lines=W(q)
    E=[(p, n+j) for j,L in enumerate(lines) for p in L]
    return n,len(lines),E
def dist_matrix(N,adj):
    D=np.full((N,N),99,dtype=np.int16)
    for s in range(N):
        D[s,s]=0; dq=deque([s])
        while dq:
            u=dq.popleft()
            for v in adj[u]:
                if D[s,v]==99: D[s,v]=D[s,u]+1; dq.append(v)
    return D
def eligible(N,E,r):
    # every two edges have endpoints at distance <= r (t=4: r=3)
    adj=[[] for _ in range(N)]
    for a,b in E: adj[a].append(b); adj[b].append(a)
    D=dist_matrix(N,adj)
    A=np.array([a for a,b in E]); B=np.array([b for a,b in E])
    M=np.minimum(np.minimum(D[np.ix_(A,A)],D[np.ix_(A,B)]),np.minimum(D[np.ix_(B,A)],D[np.ix_(B,B)]))
    bad=np.argwhere(M>r)
    return len(bad)==0, len(bad)//2
if __name__=="__main__":
    for q in [2,3]:
        n,m,E=incidence(q)
        print(q,n,m,len(E),eligible(n+m,E,3))
