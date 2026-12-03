# 主任作 2026-11-28 14:0x。Codex の構成3（部分体格子）を主任が自前で実装し、グラフとして検査する。
# q = s^d, K = GF(s) ⊂ GF(q)。X, D ⊂ K（r 元）、U = K の b 個の加法剰余類の和。A = {(1,x,y): x∈X, y∈U}、S = {y = a x + c : a∈D, c∈U}。
import sys, numpy as np, itertools
import subplane as sp
def check_chunked(N,E,chunk=1500):
    E=np.array(E); Adj=np.zeros((N,N),dtype=np.float32)
    Adj[E[:,0],E[:,1]]=1; Adj[E[:,1],E[:,0]]=1
    deg=Adj.sum(1); B2=((Adj@Adj)>0)|(Adj>0)|np.eye(N,dtype=bool)
    bad=0
    for s in range(0,len(E),chunk):
        Us=B2[E[s:s+chunk,0]]|B2[E[s:s+chunk,1]]
        bad+=int((~(Us[:,E[:,0]]|Us[:,E[:,1]])).sum())
    return int(deg.max()),bad
def build(p,k,j,r,b):
    q,add,mul,M=sp.field(p,k)
    # 部分体 K（subplane.build と同じ方法）
    _=None
    def order(a):
        x,n=a,1
        while x!=1: x=mul(x,a); n+=1
        return n
    g=next(a for a in range(2,q) if order(a)==q-1)
    s=p**j; e=(q-1)//(s-1); h=1
    for _ in range(e): h=mul(h,g)
    K={0}; x=1
    for _ in range(s-1): K.add(x); x=mul(x,h)
    K=sorted(K); assert len(K)==s
    # 剰余類の代表: K に属さない元から貪欲に
    U=set(K); reps=[0]
    for c in range(q):
        if len(reps)>=b: break
        if c not in U:
            reps.append(c); U|={add(c,kk) for kk in K}
    assert len(U)==b*s
    X=K[:r]; D=K[1:r+1] if r<s else K
    pts=[(1,a,bb) for a in range(q) for bb in range(q)]+[(0,1,a) for a in range(q)]+[(0,0,1)]
    idx={P:i for i,P in enumerate(pts)}; n=len(pts)
    def dot(P,L): return add(add(mul(P[0],L[0]),mul(P[1],L[1])),mul(P[2],L[2]))
    inc=[[i for i,P in enumerate(pts) if dot(P,L)==0] for L in pts]
    lid={frozenset(inc[l]):l for l in range(n)}
    A=[idx[(1,x,y)] for x in X for y in U]
    S=[]
    for a in D:
        for c in U:
            P1=idx[(1,0,c)]; P2=idx[(1,1,add(a,c))]   # y = a x + c 上の2点
            S.append(next(l for l in range(n) if P1 in inc[l] and P2 in inc[l]))
    Aset=set(A); t=r
    for l in S: assert sum(1 for P in inc[l] if P in Aset)==t
    E=set((P,n+l) for l in range(n) for P in inc[l])
    Dd={(P,n+l) for l in S for P in inc[l] if P in Aset}; assert len(Dd)==t*len(A)
    from collections import Counter
    assert set(Counter(P for P,_ in Dd).values())=={t}
    E-=Dd; N=2*n
    for i in range(t):
        w=N; N+=1; E|={(P,w) for P in A}|{(n+l,w) for l in S}
    return q,t,len(A),N,sorted(E)
for spec in sys.argv[1:]:
    p,k,j,r,b=map(int,spec.split(','))
    q,t,m,N,E=build(p,k,j,r,b)
    mx,bad=check_chunked(N,E); base=(q+1)*(q*q+q+1)
    print(f'q={q} t={t} m={m} N={N} edges={len(E)} gain={len(E)-base} maxdeg={mx} bad={bad} valid={bad==0 and mx<=q+1}',flush=True)
