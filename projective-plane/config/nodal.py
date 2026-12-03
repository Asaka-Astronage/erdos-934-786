# 主任作 2026-11-28 14:0x。Codex の構成1（結節3次曲線 Y^3 - X^3 = XYZ、点 [u:u^2:u^3-1]、共線 ⇔ 指数の和 ≡ 0 mod q-1）を
# 主任が construction.md の文面だけから実装し直し、配置の条件を主任の有限体で検査する。小さい q はグラフでも検査。
import sys, collections
import subplane as sp, cubic
def triples(q):
    M=(q+1)//2; n=max(x for x in range(1,M+1,2) if 3*x<=M); k=(n-1)//2
    I=list(range(-k,k+1))
    rows=[]
    for x in I:
        y=next(v for v in I if (v-(x+k))%n==0); z=-x-y
        rows.append((x,y,z))
    for col in range(3): assert sorted(r[col] for r in rows)==I, '列が置換でない'
    seen=collections.Counter(); out=[]
    for r in rows:
        key=tuple(sorted(r)); seen[key]+=1
        a=list(key)
        if seen[key]==2: a[1],a[2]=a[2],a[1]
        assert seen[key]<=2
        for sh in range(3):
            aa,bb,cc=a[sh],a[(sh+1)%3],a[(sh+2)%3]
            out.append((aa-n,bb,cc+n))
    return n,out
def verify(p,kk,graph=False):
    q,add,mul,Mt=sp.field(p,kk); N=q-1
    n,T=triples(q); m=3*n
    labs=collections.Counter(x for t in T for x in t)
    assert len(labs)==m and set(labs.values())=={3}
    assert len(set(frozenset(t) for t in T))==len(T)==m and all(len(set(t))==3 for t in T)
    assert all(sum(t)==0 for t in T)
    def order(a):
        x,c=a,1
        while x!=1: x=mul(x,a); c+=1
        return c
    g=next(a for a in range(2,q) if order(a)==N) if q>2 else 1
    pw=[1]
    for _ in range(N-1): pw.append(mul(pw[-1],g))
    one=1; negone=next(b for b in range(q) if add(b,1)==0)
    pts=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,a) for a in range(q)]+[(0,0,1)]
    idx={P:i for i,P in enumerate(pts)}; nP=len(pts)
    inv=[0]*q
    for a in range(1,q):
        for b in range(1,q):
            if mul(a,b)==1: inv[a]=b
    def normP(v):
        for c in v:
            if c: f=inv[c]; return tuple(mul(f,x) for x in v)
    def P(lbl):
        u=pw[lbl%N]; return idx[normP((u,mul(u,u),add(mul(u,mul(u,u)),negone)))]
    def dot(Pp,L): return add(add(mul(Pp[0],L[0]),mul(Pp[1],L[1])),mul(Pp[2],L[2]))
    inc=[[i for i,Q in enumerate(pts) if dot(Q,L)==0] for L in pts]
    Apts={x:P(x) for x in labs}; assert len(set(Apts.values()))==m
    Aset=set(Apts.values()); S=[]
    for t in T:
        a,b,c=(Apts[x] for x in t)
        L=next(l for l in range(nP) if a in inc[l] and b in inc[l])
        assert c in inc[L], '共線でない'
        assert sum(1 for Q in inc[L] if Q in Aset)==3
        S.append(L)
    assert len(set(S))==m
    cnt=collections.Counter(Q for l in S for Q in inc[l] if Q in Aset); assert set(cnt.values())=={3}
    res=f'q={q} n={n} m={m} M={(q+1)//2} config_ok'
    if graph:
        E=set((Q,nP+l) for l in range(nP) for Q in inc[l])
        D={(Q,nP+l) for l in S for Q in inc[l] if Q in Aset}; E-=D; Nv=2*nP
        for i in range(3):
            w=Nv; Nv+=1; E|={(Q,w) for Q in Aset}|{(nP+l,w) for l in S}
        mx,bad=sp.check(Nv,sorted(E)); base=(q+1)*nP
        res+=f' graph: edges={len(E)} gain={len(E)-base} maxdeg={mx} bad={bad} valid={bad==0 and mx<=q+1}'
    return res
for spec in sys.argv[1:]:
    p,kk,gr=map(int,spec.split(','))
    print(verify(p,kk,bool(gr)),flush=True)
