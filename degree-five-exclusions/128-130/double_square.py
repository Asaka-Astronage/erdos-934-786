"""Core and label profiles for a square containing a vertex on two squares."""
from itertools import permutations,product,combinations,combinations_with_replacement
from functools import lru_cache
from collections import Counter
P3=list(permutations(range(3)));D4=[p for p in permutations(range(4)) if p[0]//2==p[1]//2]
V=tuple((i,j) for i in range(4) for j in range(3)); bits=(1,2,4,8)
MIX=[t for t in product(range(2),repeat=4) if any(t[:2]) and any(t[2:])]
TAGS=[t for t in product(range(3),repeat=4) if 2 in t and t.count(2)<=2 and sum(t)<=5]
def trans(mat):return tuple(mat[i+3*j] for i in range(3) for j in range(3))
@lru_cache(None)
def norm(mat,a,b):
 return min(tuple(mat[3*r[i]+s[j]] for i,j in product(range(3),repeat=2)) for r in P3 for s in P3 if (not a or r[0]==0) and (not b or s[0]==0))
@lru_cache(None)
def halves(a,b):
 arr=[]
 for mat in product(range(2),repeat=9):
    rm=[sum(mat[i:i+3]) for i in (0,3,6)];cm=[sum(mat[i::3]) for i in range(3)]
    if max(rm+cm)>2 or rm.count(2)>1-b or cm.count(2)>1-a:continue
    if norm(mat,a,b)==mat:arr.append(mat)
 return arr
def cores(mode):
 M=(((0,2),(1,3))[:mode]);marked=set(i for e in M for i in e)
 autos=[p for p in D4 if {tuple(sorted((p[i],p[j]))) for i,j in M}==set(M)]
 for A,B in product(halves(0 in marked,1 in marked),halves(2 in marked,3 in marked)):
    keys=[]
    for p in autos:
        parts=[None,None]
        for i,mat in ((0,A),(2,B)):
            j=p[i]//2;sw=p[i]%2
            parts[j]=norm(trans(mat) if sw else mat,2*j in marked,2*j+1 in marked)
        keys.append(tuple(parts))
    if (A,B)!=min(keys):continue
    sym=[p for key,p in zip(keys,autos) if key==(A,B)]
    G=[set() for _ in range(16)]
    def edge(a,b):G[a].add(b);G[b].add(a)
    for i,j in product((0,1),(2,3)):edge(i,j)
    W=[[4+3*i+k for k in range(3)] for i in range(4)]
    for i in range(4):
        for z in W[i]:edge(i,z)
    for i,j in M:edge(W[i][0],W[j][0])
    for i,mat in ((0,A),(2,B)):
        for k,act in enumerate(mat):
            if act:edge(W[i][k//3],W[i+1][k%3])
    rc=[]
    for i in range(4):
        V2=set.union(*(G[v] for v in G[i]))-G[i]-{i}
        multi={z for z in V2 if len(G[z]&G[i])==2}
        B0=len(multi)
        I0=sum(len(G[z]&V2) for z in V2)//2
        spent=sum(len(G[z]&V2) for z in multi)
        X=[z for z in W[i^1] if z not in V2]
        gx=tuple((5-len(G[z]),len(G[z]&V2)) for z in X)
        marked_slots=sum(5-len(G[z]) for z in W[i^1] if z in V2)
        stubs=sum(5-len(G[z]) for z in W[i])
        rc.append((B0,I0,spent,gx,marked_slots,stubs))
    if any(B not in (1,2) or I>(1 if B==2 else 4) for B,I,_,_,_,_ in rc):continue
    yield (M,A,B,G,rc,sym)

@lru_cache(None)
def cap(B0,I0,spent,gx,ms,d,eta,tagincident,both):
    b=B0+d
    if b>2:return -1
    best=-1
    for gs in product(*(range(v[0]+1) for v in gx)):
        tau=both-sum(gs)
        if not 0<=tau<=ms: continue
        cost=0
        for (slots,base),g in zip(gx,gs):
            a=base+g
            cost+=6-a*(5-a)+(a-2)
        cost+=3*(spent+tagincident)
        maxI=min(1 if b==2 else 4,(31-10*b-cost)//5)
        best=max(best,maxI-I0-eta-tau)
    return best

def shapes(core,emit=False):
 M,A,B,G,rc,sym=core
 stubs=[r[-1] for r in rc]
 rawcap=[(1 if r[0]==2 else 4)-r[1] for r in rc]
 zero=(0,0,0,0); single=[tuple(int(i==j) for i in range(4)) for j in range(4)]
 opp=[(1,1,0,0),(0,0,1,1)]

 def part(t):return tuple(sum(t[2:]) if i<2 else sum(t[:2]) for i in range(4))
 def start_mixed(tagged,ds):
    Bs=[r[0]+d for r,d in zip(rc,ds)]
    if max(Bs)!=2:return
    eta=[sum(part(t)[i] for t in tagged if t[i]) for i in range(4)]
    taginc=[sum(part(t)[i] for t in tagged if t[i]==2) for i in range(4)]
    caps=[(1 if b==2 else 4)-r[1] for b,r in zip(Bs,rc)]
    if any(e>k for e,k in zip(eta,caps)):return
    def mixed(idx,sp,eta,collection):
        if idx<len(MIX):
            t=MIX[idx];weights=part(t)
            mx=min((caps[i]-eta[i])//weights[i] for i in range(4) if t[i])
            for k in range(mx+1):
                yield from mixed(idx+1,[a-k*b for a,b in zip(sp,t)],
                    [n+(k*weights[i] if t[i] else 0) for i,n in enumerate(eta)],collection+[t]*k)
            return
        if min(sp)<0:return
        # Canonicalize rare tagged and cross-axis labels before choosing the two pairs.
        collection=tuple(sorted(collection))
        def permute(p,t):
            return tuple(t[p[i]] for i in range(4))
        views=[tuple(sorted(permute(p,t) for t in collection)) for p in sym]
        if min(views)!=collection:return
        swapped=any(v==collection and p[0]>=2 for v,p in zip(views,sym))
        both0=[sum(t[i^1] for t in collection if t[i]) for i in range(4)]
        for a,b in product(range(min(sp[:2])+1),range(min(sp[2:])+1)):
            if swapped and a>b:continue
            singlecount=[sp[0]-a,sp[1]-a,sp[2]-b,sp[3]-b]
            empty=36-len(collection)-sum(singlecount)-a-b
            if empty<0:continue
            K=[cap(*rc[i][:5],ds[i],eta[i],taginc[i],both0[i]+(a if i<2 else b)) for i in range(4)]
            if min(K)<0:continue
            count=Counter(collection)
            for key,n in zip([zero]+single+opp,[empty]+singlecount+[a,b]):
                if n:count[key]=n
            feasible=True
            for t,n in count.items():
                hit=0;free=0
                for z,nz in count.items():
                    if not ((t[0]+z[0] and t[1]+z[1]) or (t[2]+z[2] and t[3]+z[3])):continue
                    overlap=[i for i in range(4) if z[i] and t[i]]
                    if any(not K[i] for i in overlap):continue
                    hit+=nz-int(t==z)
                    if not overlap:free+=nz-int(t==z)
                if hit<5-sum(t) or n*(5-sum(t)-free)>2*sum(K[i] for i in range(4) if t[i]):
                    feasible=False;break
            if feasible: yield (tuple(sorted(count.items())),tuple(K))
    sp=[stubs[i]-sum(t[i] for t in tagged) for i in range(4)]
    yield from mixed(0,sp,eta,list(tagged))
 def tag(idx,sofar,ds):
    yield from start_mixed(sofar,ds)
    for k in range(idx,len(TAGS)):
        t=TAGS[k]
        ds2=[int(t[i]==2)+ds[i] for i in range(4)]
        if any(rc[i][0]+ds2[i]>2 for i in range(4)):continue
        comps=sofar+[t]
        if any(rc[i][1]+sum(part(s)[i] for s in comps if s[i])>(1 if rc[i][0]+ds2[i]==2 else 4) for i in range(4)):continue
        yield from tag(k+1,comps,ds2)
 yield from tag(0,[],[0]*4)
