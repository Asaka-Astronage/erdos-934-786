"""Direction types and graph CNFs for two vertices of degree four at distance three."""
from itertools import product, combinations, combinations_with_replacement, permutations
from collections import Counter,defaultdict
from regular import CNF,neg

PAIRS=tuple(combinations(range(4),2))
MASKS=tuple(tuple(int(i in s) for i in range(4)) for s in PAIRS)
VM=MASKS[0]
GROUP=tuple(p for p in permutations(range(4)) if set(p[:2])=={0,1})


def key(high,n):
    d=dict(zip(MASKS,n)); images=[]
    for p in GROUP:
        h=tuple(sorted(tuple(v[i] for i in p) for v in high))
        nn=tuple(d[tuple(m[i] for i in p)] for m in MASKS)
        # n must be moved covariantly with h. All elements of this group are involutions.
        images.append((h,nn))
    return min(images)


def necessary(high,n):
    for i,j in PAIRS:
        shared=n[PAIRS.index((i,j))]+VM[i]*VM[j]+sum(v[i]*v[j] for v in high)
        if shared<4:return False
    stub=[3*k+2*(m==VM) for m,k in zip(MASKS,n)]
    return sum(abs(stub[i]-stub[5-i]) for i in range(3))<=sum(5-sum(v) for v in high)


def profiles():
    result=set()
    for sizes in ((4,),(3,3)):
        choices=[[v for v in product(range(3),repeat=4) if sum(v)==size] for size in sizes]
        for spec in product(*choices):
            if tuple(sorted(spec))!=spec or any(sum(v[i]==2 for v in spec)>1 for i in range(4)):continue
            target=[16-VM[i]-sum(v[i] for v in spec) for i in range(4)]
            def steps(ix,left,counts):
                if ix==6:
                    if not any(left) and necessary(spec,counts):result.add(key(spec,counts))
                    return
                i,j=PAIRS[ix]
                for k in range(min(left[i],left[j])+1):
                    new=left.copy();new[i]-=k;new[j]-=k
                    if any(new[t] and all(t not in pair for pair in PAIRS[ix+1:]) for t in range(4)):continue
                    steps(ix+1,new,counts+(k,))
            steps(0,target,())
    return sorted(result)


def independently():
    result=set()
    # First distribute the ordinary points, using their total and the three
    # complementary-pair balances. The leftover incidences must be distributed
    # among one or two distinguished vertices.
    for ns,slots in ((1,1),(2,4)):
        total=30-ns
        def walk(index,free,counts):
            if index<5:
                for amount in range(free+1): walk(index+1,free-amount,counts+(amount,))
                return
            n=counts+(free,)
            sums=[3*z+2*(i==0) for i,z in enumerate(n)]
            if sum(abs(sums[i]-sums[5-i]) for i in range(3))>slots:return
            rem=tuple(16-VM[i]-sum(v for s,v in zip(PAIRS,n) if i in s) for i in range(4))
            if min(rem)<0 or max(rem)>2*ns:return
            for v in (product(*(range(min(2,r)+1) for r in rem)) if ns==2 else (rem,)):
                if ns==2:
                    w=tuple(r-t for r,t in zip(rem,v))
                    if sum(w)!=3 or sum(v)!=3 or max(w)>2 or any(x==y==2 for x,y in zip(v,w)):continue
                    high=(v,w)
                else:
                    if sum(v)!=4:continue
                    high=(v,)
                if all(n[j]+int(j==0)+sum(t[a]*t[b] for t in high)>=4 for j,(a,b) in enumerate(PAIRS)):
                    result.add(key(high,n))
        walk(0,total,())
    return sorted(result)


def encode(spec,deficient_masks=(VM,)):
    high,n=spec;c=CNF(); Z=range(5,21); U=range(21,52);v=21
    foreign=tuple(range(v,v+len(deficient_masks)))
    types=dict(zip(U,list(deficient_masks)+list(high)+[m for m,k in zip(MASKS,n) for _ in range(k)]))
    assert len(types)==31
    groups=[tuple(range(5+4*i,9+4*i)) for i in range(4)]
    E={};adj=[set() for _ in range(52)]
    def put(x,y,fixed=False):
        assert x<y and (x,y) not in E
        E[x,y]=True if fixed else c.var();adj[x].add(y);adj[y].add(x);return E[x,y]
    def get(x,y):return E.get((min(x,y),max(x,y)),False)
    for i,group in enumerate(groups):
        put(0,i+1,True)
        for z in group:put(i+1,z,True)
    for x,m in types.items():
        for i,k in enumerate(m):
            if not k:continue
            if x in foreign:
                index=sum(types[t][i] for t in foreign if t<x)
                put(groups[i][index],x,True)
            else:c.bound([put(z,x) for z in groups[i]],k,True)
    for x,y in combinations(U,2):
        if all(a or b for a,b in zip(types[x],types[y])):
            if x in foreign and (y in foreign or any(a and b for a,b in zip(types[x],types[y]))):continue
            put(x,y)
    for z in Z:c.bound([get(z,x) for x in U],4,True)
    for x in U:c.bound([get(x,y) for y in U],(4 if x in foreign else 5)-sum(types[x]),True)
    for i,group in enumerate(groups):
        same=group[sum(m[i] for m in deficient_masks):]
        for a,b in zip(same,same[1:]):c.lex([get(a,x) for x in U],[get(b,x) for x in U])
    for a,b in zip(U,range(22,52)):
        if a not in foreign and types[a]==types[b]:c.lex([get(z,a) for z in Z],[get(z,b) for z in Z])
    near={};two={};cost=defaultdict(list)
    for x,y in combinations(range(52),2):
        paths=[c.both(get(x,z),get(y,z)) for z in sorted(adj[x]&adj[y])]
        th=c.thresholds(paths,4);two[x,y]=th[0]
        for p in paths:c.add(neg(get(x,y)),neg(p))
        c.add(neg(th[3]))
        if x==0 or x in foreign or y in foreign:c.add(neg(th[1]))
        if len(foreign)>1 and x in foreign and y in foreign:c.add(neg(th[0]))
        cost[x].extend(th[1:3]);cost[y].extend(th[1:3])
        near[x,y]=c.either([get(x,y),th[0]])
    for x,terms in cost.items():
        bmax=0 if x==0 or x in foreign else 1 if x in range(1,5) else 2 if x in Z and len(foreign)==1 else 3
        c.bound(terms,bmax)
    for root in foreign:
        for (x,y),e in E.items():
            if root not in (x,y):c.add(neg(e),neg(two[min(root,x),max(root,x)]),neg(two[min(root,y),max(root,y)]))
    for a,b in combinations(foreign,2):
        paths=[c.both(get(a,x),c.both(get(x,y),get(y,b)))
               for x in sorted(adj[a]-{b}) for y in sorted(adj[b]-{a}) if get(x,y) is not False]
        c.bound(paths,2,True)
    for (x,y),(p,q) in combinations(E,2):
        if len({x,y,p,q})==4:c.add(neg(get(x,y)),neg(get(p,q)),*(near[min(a,b),max(a,b)] for a in (x,y) for b in (p,q)))
    return c
