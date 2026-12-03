"""Three distinguished two-parent vertices in the six complementary mask groups."""
from itertools import permutations, product, combinations_with_replacement
from functools import lru_cache
import near129

M=near129.MASKS
PAIRS=near129.PAIRS
SYMS=tuple(permutations(range(4)))


def perm(m,p):return tuple(m[j] for j in p)


@lru_cache(None)
def roots():
    result={}
    for d in combinations_with_replacement(sorted(M),3):
        images=[tuple(sorted(perm(t,p) for t in d)) for p in SYMS]
        if d==min(images):result[d]=[p for p,v in zip(SYMS,images) if v==d]
    return result


def key(d,h,n):
    return min((d,tuple(sorted(perm(v,p) for v in h)),tuple(n[M.index(tuple(m[p.index(i)] for i in range(4)))] for m in M))
               for p in roots()[d])


def fits(d,h,n):
    stub=[3*k+2*d.count(m) for k,m in zip(n,M)]
    if sum(abs(stub[i]-stub[5-i]) for i in range(3))>sum(5-sum(v) for v in h):return False
    for j,(a,b) in enumerate(PAIRS):
        if n[j]+d.count(M[j])+sum(v[a]*v[b] for v in h)<4:return False
        available=n[5-j]+sum(tuple(int(bool(i)) for i in v)==M[5-j] for v in h)
        if available<2*d.count(M[j]):return False
    return True


def profiles():
    result=set()
    for d,sym in roots().items():
        for ns,size in ((1,4),(2,3)):
            options=sorted(t for t in product(range(3),repeat=4) if sum(t)==size)
            for h in combinations_with_replacement(options,ns):
                if any(sum(v[i]==2 for v in h)>1 for i in range(4)):continue
                if min(tuple(sorted(perm(v,p) for v in h)) for p in sym)!=h:continue
                target=[16-sum(v[i] for v in d+h) for i in range(4)]
                for a in range(min(target[0],target[1])+1):
                    for b in range(min(target[0]-a,target[2])+1):
                        c=target[0]-a-b
                        # The sum of n12,n13 is target[1]-a; their difference
                        # is determined by the remaining row totals 2 and 3.
                        twice=target[1]-a+target[2]-b-(target[3]-c)
                        if twice%2:continue
                        f=twice//2;g=target[1]-a-f;t=target[2]-b-f
                        n=(a,b,c,f,g,t)
                        if min(n)>=0 and fits(d,h,n):result.add(key(d,h,n))
    return sorted(result)


def independently():
    # Start with the numbers of ordinary and distinguished points on each side
    # of the 3 complementary pairs; keep their internal-degree imbalance small.
    result=set()
    orbits={}
    for ds in product(range(4),repeat=6):
        if sum(ds)!=3:continue
        masks=tuple(sorted(m for m,k in zip(M,ds) for _ in range(k)))
        if masks==min(tuple(sorted(perm(m,p) for m in masks)) for p in SYMS): orbits[masks]=ds
    for d,ds in orbits.items():
        for ns,budget in ((1,1),(2,4)):
            N=28-ns
            options=[]
            for j in range(3):
                options.append([(x,y,abs(3*(x-y)+2*(ds[j]-ds[5-j]))) for x in range(N+1) for y in range(N+1)
                                if x+y<=N and abs(3*(x-y)+2*(ds[j]-ds[5-j]))<=budget])
            for a,b,c in product(*options):
                if a[2]+b[2]+c[2]>budget:continue
                n=(a[0],b[0],c[0],c[1],b[1],a[1]);
                if sum(n)!=N:continue
                remaining=tuple(16-sum((n[j]+ds[j])*m[i] for j,m in enumerate(M)) for i in range(4))
                if min(remaining)<0 or max(remaining)>2*ns:continue
                for v in (product(*(range(x+1) for x in remaining)) if ns==2 else (remaining,)):
                    h=(tuple(v),tuple(x-y for x,y in zip(remaining,v))) if ns==2 else (tuple(v),)
                    if any(sum(z)!=(3 if ns==2 else 4) or max(z)>2 for z in h):continue
                    if any(sum(z[i]==2 for z in h)>1 for i in range(4)):continue
                    if not all(n[j]+ds[j]+sum(z[x]*z[y] for z in h)>=4 for j,(x,y) in enumerate(PAIRS)):continue
                    if not all(2*ds[j]<=n[5-j]+sum(all(bool(x)==bool(y) for x,y in zip(z,M[5-j])) for z in h) for j in range(6)):continue
                    result.add(key(d,h,n))
    return sorted(result)


def encode(item):
    d,h,n=item
    return near129.encode((h,n),d)
