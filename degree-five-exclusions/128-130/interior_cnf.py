"""Necessary graph on the 36 remaining vertices of a square with no W--W edges."""
from itertools import combinations, combinations_with_replacement
from regular import CNF, neg
from square_frame import bits, overlap_cap


def encode(shape):
    c=CNF()
    Y=range(36)
    mask=dict(zip(Y,[m for m,n in enumerate(shape) for _ in range(n)]))
    caps=overlap_cap(0,0,shape)
    edges={}; N=[set() for _ in Y]
    def get(x,y):return edges.get((min(x,y),max(x,y)),False)
    for x,y in combinations(Y,2):
        m,t=mask[x],mask[y]
        if (m|t)&3!=3 and (m|t)&12!=12:continue
        if any(not cap and m&t&b for cap,b in zip(caps,bits)):continue
        edges[x,y]=c.var();N[x].add(y);N[y].add(x)
    for x in Y:
        c.bound([get(x,y) for y in sorted(N[x])],5-mask[x].bit_count(),True)
    for x,y in zip(Y,range(1,36)):
        if mask[x]==mask[y]:
            others=[z for z in Y if z not in (x,y)]
            c.lex([get(x,z) for z in others],[get(y,z) for z in others])
    point_losses={x:[] for x in Y}
    for i,b in enumerate(bits):
        across=12 if i<2 else 3
        opp=bits[i^1]
        eta=sum((m&across).bit_count()*n for m,n in enumerate(shape) if m&b)
        dual=sum(n for m,n in enumerate(shape) if m&b and m&opp)
        sigma=[e for (x,y),e in edges.items() if mask[x]&mask[y]&b]
        c.bound(sigma,min(caps[i],3-eta))
        cost=sigma*5
        total={}
        weight={}
        for x in Y:
            th=c.thresholds([get(x,y) for y in sorted(N[x]) if mask[y]&b],4)
            total[x]=[True]+th+[False]
            point_losses[x].extend(th[3-int(bool(mask[x]&b)):])
            if mask[x]&b: continue
            fixed=(mask[x]&across).bit_count()
            weight[x]=([True]*(1+fixed)+th+[False]*5)[:7]
            a=weight[x]
            c.add(a[1]);cost.extend([neg(a[2])]*2+[a[4]]*2+[a[5]]*4)
        for (x,y),e in edges.items():
            if x not in weight or y not in weight:continue
            xx,yy=weight[x],weight[y]
            for k in range(1,6): c.add(-e,xx[k],yy[6-k])
            for k in range(1,4): c.add(-e,total[x][k],total[y][4-k])
            for s in range(6,11):
                combos=[(xx[k],yy[s-k]) for k in range(max(0,s-5),min(5,s)+1)
                        if xx[k] is not False and yy[s-k] is not False]
                if not combos:continue
                paid=c.var()
                for a,bb in combos:c.add(-e,neg(a),neg(bb),paid)
                cost.append(paid)
        # At an opposite W vertex, g of its four Y neighbors are i-labeled.
        # Each other neighbor x needs q_i(x)+g>=3. Count available slots.
        bins=[g for g in combinations_with_replacement(range(5),3) if sum(g)==dual]
        choices=[c.var() for g in bins];c.add(*choices)
        wcost=[]
        for v,g in zip(choices,bins):
            wcost.extend([v]*sum((k-1)**2 for k in g))
            for t in range(3):
                allowed=sum(4-k for k in g if k+t>=3)
                deficit=[neg(total[x][t+1]) for x in weight if mask[x]&opp]
                excess=c.thresholds(deficit,allowed+1)[allowed]
                c.add(-v,neg(excess))
        c.bound(cost+wcost,21-5*eta)
    for terms in point_losses.values():c.bound(terms,1)
    near={}; double=[[] for x in Y]
    for x,y in combinations(Y,2):
        paths=[c.both(get(x,z),get(y,z)) for z in sorted(N[x]&N[y])]
        edge=get(x,y)
        for p in paths:c.add(neg(edge),neg(p))
        th=c.thresholds(paths,3);c.add(neg(th[2]))
        double[x].append(th[1]);double[y].append(th[1])
        near[x,y]=True if mask[x]&mask[y] else c.either([edge,th[0]])
    for group in double:c.bound(group,1)
    for (a,b),(p,q) in combinations(edges,2):
        if len({a,b,p,q})==4:
            c.add(-get(a,b),-get(p,q),*(near[min(x,y),max(x,y)] for x in (a,b) for y in (p,q)))
    return c
