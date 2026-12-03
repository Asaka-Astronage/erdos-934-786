# 主任（Claude）作 2026-11-28 13:3x JST。定理3（部分平面による補題2 の t = r+1 版）の検算。
# PG(2,q), q = p^k を有限体の同次座標で一から構成（差集合のコードは使わない）。
# 部分体 GF(r) ⊂ GF(q) の部分平面 PG(2,r) の点集合 A と直線集合 S の間の接続 D をすべて外し、
# 新頂点 t = r+1 個をそれぞれ A ∪ S の全頂点と結ぶ。辺数・最大次数・適格性（任意の2辺の端点間距離の最小 ≤ 2）を検査。
import sys, itertools, numpy as np
IRR={(5,2):[2,1,1],(7,2):[1,0,1],(2,5):[1,0,1,0,0,1],(2,4):[1,1,0,0,1],(2,6):[1,1,0,0,0,0,1],(3,3):[1,2,0,1],(2,2):[1,1,1],(3,2):[2,2,1],(2,3):[1,1,0,1],(5,3):[3,3,0,1]}
# 既約多項式（低次から、モニック）: x^4+x+1, x^6+x+1, x^3+2x+1, x^2+x+1, x^2+2x+2, x^3+x+1, x^3+3x+3
def field(p,k):
    q=p**k
    if k==1:
        return q,(lambda a,b:(a+b)%p),(lambda a,b:(a*b)%p),list(range(p))
    f=IRR[(p,k)]
    def dec(a): return [(a//p**i)%p for i in range(k)]
    def enc(v): return sum(c*p**i for i,c in enumerate(v))
    add=[[enc([(x+y)%p for x,y in zip(dec(a),dec(b))]) for b in range(q)] for a in range(q)]
    def pmul(a,b):
        u=[0]*(2*k-1)
        for i,x in enumerate(dec(a)):
            for j,y in enumerate(dec(b)): u[i+j]=(u[i+j]+x*y)%p
        for d in range(2*k-2,k-1,-1):
            c=u[d]
            if c:
                u[d]=0
                for i in range(k): u[d-k+i]=(u[d-k+i]-c*f[i])%p
        return enc(u[:k])
    mul=[[pmul(a,b) for b in range(q)] for a in range(q)]
    return q,(lambda a,b:add[a][b]),(lambda a,b:mul[a][b]),mul
def build(p,k,j):
    q,add,mul,M=field(p,k)
    # 乗法群の位数 q-1 の元 g を探し、部分体 GF(p^j) = {0} ∪ <g^((q-1)/(p^j-1))>
    def order(a):
        x,n=a,1
        while x!=1: x=mul(x,a); n+=1
        return n
    g=next(a for a in range(2,q) if order(a)==q-1) if q>2 else 1
    r=p**j; h=g
    e=(q-1)//(r-1); s=1
    for _ in range(e): s=mul(s,g)
    sub={0}; x=1
    for _ in range(r-1): sub.add(x); x=mul(x,s)
    assert len(sub)==r
    # 部分体の閉包の確認
    assert all(add(a,b) in sub and mul(a,b) in sub for a in sub for b in sub)
    # 正規化した同次座標
    pts=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,a) for a in range(q)]+[(0,0,1)]
    idx={P:i for i,P in enumerate(pts)}
    n=len(pts); assert n==q*q+q+1
    def dot(P,L): return add(add(mul(P[0],L[0]),mul(P[1],L[1])),mul(P[2],L[2]))
    inc=[[i for i,P in enumerate(pts) if dot(P,L)==0] for L in pts]   # 直線 L（双対座標も同じ正規形）
    assert all(len(I)==q+1 for I in inc)
    A=[i for i,P in enumerate(pts) if all(c in sub for c in P)]
    S=[i for i,L in enumerate(pts) if all(c in sub for c in L)]
    assert len(A)==len(S)==r*r+r+1
    return q,r,n,inc,A,S
def graph(p,k,j):
    q,r,n,inc,A,S=build(p,k,j); t=r+1
    E=set((P,n+l) for l in range(n) for P in inc[l])
    Aset=set(A); D={(P,n+l) for l in S for P in inc[l] if P in Aset}
    # 部分平面の性質: 各点は D の t 本、各直線は D の t 本
    from collections import Counter
    cP=Counter(P for P,_ in D); cL=Counter(L for _,L in D)
    assert set(cP.values())=={t} and set(cL.values())=={t} and len(cP)==len(A) and len(cL)==len(S)
    E-=D
    W=[2*n+i for i in range(t)]
    for w in W: E|={(P,w) for P in A}|{(n+l,w) for l in S}
    return q,r,t,2*n+t,sorted(E),len(D)
def check(N,E,chunk=2000):
    E=np.array(E); Adj=np.zeros((N,N),dtype=np.uint8)
    Adj[E[:,0],E[:,1]]=1; Adj[E[:,1],E[:,0]]=1
    deg=Adj.sum(1); A2=(Adj.astype(np.int32)@Adj.astype(np.int32))>0
    B2=A2|Adj.astype(bool)|np.eye(N,dtype=bool)
    U=B2[E[:,0]]|B2[E[:,1]]            # U[e,v]: v は辺 e の端点から距離 ≤ 2
    ok=True; bad=0
    for s in range(0,len(E),chunk):
        Us=U[s:s+chunk]
        Mf=Us[:,E[:,0]]|Us[:,E[:,1]]
        b=int((~Mf).sum()); bad+=b
    return int(deg.max()), bad
if __name__=='__main__':
    for spec in sys.argv[1:]:
        p,k,j=map(int,spec.split(','))
        q,r,t,N,E,nd=graph(p,k,j)
        base=(q+1)*(q*q+q+1)
        mx,bad=check(N,E)
        print(f'q={q} r={r} t={t} |D|={nd} N={N} edges={len(E)} base={base} gain={len(E)-base} maxdeg={mx} Delta=q+1={q+1} bad_pairs={bad} valid={bad==0 and mx<=q+1}',flush=True)
