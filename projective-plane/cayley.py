# 主任（Claude）作 2026-11-28。逆張り: h_3(d) の下界を、対称なグラフ（ケーリーグラフ）で破れないかを探す。
# 適格: どの2辺も端点間距離<=2。頂点推移的なので、固定した1頂点を含む辺 e=(id,s) と全辺の対を調べれば十分
#（任意の辺対 (e,f) は群作用で e の一端を id に移せる）。見つかったら一般の検査器 good() で全辺対を検査し直す。
import sys, itertools, json
from collections import deque
def bfs2(adj, s):
    d={s:0}; q=deque([s])
    while q:
        x=q.popleft()
        if d[x]==2: continue
        for y in adj[x]:
            if y not in d: d[y]=d[x]+1; q.append(y)
    return d
def good_full(adj):
    V=list(adj); E=[(a,b) for a in V for b in adj[a] if a<b]
    B={v:bfs2(adj,v) for v in V}
    for i,(a,b) in enumerate(E):
        for (x,y) in E[i+1:]:
            if not (x in B[a] or y in B[a] or x in B[b] or y in B[b]): return False
    return True
def good_vt(adj, root):
    B={v:bfs2(adj,v) for v in adj}
    E=[(a,b) for a in adj for b in adj[a] if a<b]
    for s in adj[root]:
        Ba,Bb=B[root],B[s]
        for (x,y) in E:
            if not (x in Ba or y in Ba or x in Bb or y in Bb): return False
    return True
def group_elems(G):
    kind=G[0]
    if kind=='Z':
        n=G[1]; return list(range(n)), (lambda a,b:(a+b)%n), (lambda a:(-a)%n), 0
    if kind=='ZxZ':
        p,q=G[1],G[2]; el=[(i,j) for i in range(p) for j in range(q)]
        return el,(lambda a,b:((a[0]+b[0])%p,(a[1]+b[1])%q)),(lambda a:((-a[0])%p,(-a[1])%q)),(0,0)
    if kind=='D':  # dihedral of order 2n: (r,f) = rho^r sigma^f
        n=G[1]; el=[(r,f) for f in (0,1) for r in range(n)]
        def mul(a,b):
            r1,f1=a; r2,f2=b
            return ((r1+(-r2 if f1 else r2))%n,(f1+f2)%2)
        def inv(a):
            r,f=a; return a if f else ((-r)%n,0)
        return el,mul,inv,(0,0)
    if kind=='Dic':  # dicyclic of order 4n: <a,x | a^{2n}=1, x^2=a^n, x a x^-1 = a^-1>; elements a^i x^j
        n=G[1]; M=2*n; el=[(i,j) for j in (0,1) for i in range(M)]
        def mul(u,v):
            i1,j1=u; i2,j2=v
            if j1==0: return ((i1+i2)%M,j2)
            # a^i1 x a^i2 x^j2 = a^{i1-i2} x x^{j2}
            if j2==0: return ((i1-i2)%M,1)
            return ((i1-i2+n)%M,0)
        def inv(u):
            i,j=u
            return ((-i)%M,0) if j==0 else ((i+n)%M,1)
        return el,mul,inv,(0,0)
def search(G, d, out):
    el,mul,inv,e=group_elems(G)
    nonid=[x for x in el if x!=e]
    invols=[x for x in nonid if inv(x)==x]
    pairs=[]; seen=set()
    for x in nonid:
        if inv(x)!=x and x not in seen: pairs.append((x,inv(x))); seen.add(x); seen.add(inv(x))
    hits=0; tried=0
    for ni in range(d%2, d+1, 2):
        npairs=(d-ni)//2
        if ni>len(invols) or npairs>len(pairs): continue
        for I in itertools.combinations(invols,ni):
            for P in itertools.combinations(pairs,npairs):
                S=list(I)+[z for p in P for z in p]
                adj={g:{mul(g,s) for s in S} for g in el}
                tried+=1
                if good_vt(adj,e):
                    assert good_full(adj)
                    hits+=1
                    out.append({'group':G,'S':[str(s) for s in S],'N':len(el),'m':len(el)*d//2})
                    return tried,hits   # 1つ見つかれば十分
    return tried,hits
if __name__=='__main__':
    d=int(sys.argv[1]); Ns=list(map(int,sys.argv[2].split(',')))
    out=[]
    for N in Ns:
        Gs=[('Z',N)]
        for p in range(2,N):
            if N%p==0 and p<=N//p and __import__('math').gcd(p,N//p)!=1: Gs.append(('ZxZ',p,N//p))
        if N%2==0 and N>=6: Gs.append(('D',N//2))
        if N%4==0 and N>=8: Gs.append(('Dic',N//4))
        for G in Gs:
            tr,h=search(G,d,out)
            print(N,G,'tried',tr,'HIT' if h else '-',flush=True)
    json.dump(out,open(f'hits_d{d}.json','w'),indent=0)
