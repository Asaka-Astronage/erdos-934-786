# 主任作 2026-11-28。一般化: 平面の s 角形（s 点 p_1..p_s、直線 L_i = p_i p_{i+1}、3点が同一直線に載らない）の 2s 本の接続を外し、
# 新頂点 t=2 個をそれぞれ 2s 個の頂点（s 点と s 直線）につなぐ。増分 2·2s − 2s = 2s、新頂点の次数 2s ≤ Δ。
import sys, random, itertools
from cayley import good_full
from family import plane
def build(q,s,seed=0,t=2):
    n,lines=plane(q); random.seed(seed)
    def line_of(a,b): return next(i for i,L in enumerate(lines) if a in L and b in L)
    while True:
        P=random.sample(range(n),s)
        Ls=[line_of(P[i],P[(i+1)%s]) for i in range(s)]
        if len(set(Ls))<s: continue
        # 誘導条件: 選んだ点と選んだ直線の接続はちょうど多角形の 2s 本
        inc=[(p,l) for p in P for l in Ls if p in lines[l]]
        if len(inc)!=2*s: continue
        E={(p,n+i) for i,L in enumerate(lines) for p in L}
        E-={(p,n+l) for p,l in inc}
        for j in range(t):
            w=2*n+j; E|={(p,w) for p in P}|{(n+l,w) for l in Ls}
        return sorted(E)
for q,s in [tuple(map(int,x.split(':'))) for x in sys.argv[1].split(',')]:
    D=q+1
    for seed in range(2):
        E=build(q,s,seed); adj={}
        for x,y in E: adj.setdefault(x,set()).add(y); adj.setdefault(y,set()).add(x)
        print('q',q,'Delta',max(map(len,adj.values())),'s',s,'m',len(E),'base',D*(q*q+q+1),'gain',len(E)-D*(q*q+q+1),'valid',good_full(adj),flush=True)
