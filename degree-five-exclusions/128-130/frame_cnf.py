"""CNF rooted at a square when all squares are vertex-disjoint."""
from itertools import combinations
from collections import defaultdict
from regular import CNF, neg
from square_frame import overlap_cap, bits


def encode(h1,h2,shape,cycle_rule=False,exact=False,matching=False,path_counts=False,hfirst=False,axis=False):
    c=CNF()
    w=[tuple(range(4+i*3,7+i*3)) for i in range(4)]
    Y=tuple(range(16,52))
    mask=dict(zip(Y,[m for m,n in enumerate(shape) for _ in range(n)]))
    assert len(mask)==len(Y)
    E={}; nbr=[set() for _ in range(52)]
    def put(x,y,fixed=False):
        ix=tuple(sorted((x,y)))
        assert x!=y and ix not in E
        E[ix]=True if fixed else c.var()
        nbr[x].add(y); nbr[y].add(x)
        return E[ix]
    def get(x,y):
        return E.get((min(x,y),max(x,y)),False)

    for i in (0,1):
        for j in (2,3): put(i,j,True)
    for i in range(4):
        for z in w[i]: put(i,z,True)
    for i,h in ((0,h1),(2,h2)):
        for k in range(h): put(w[i][k],w[i+1][k],True)
    axis_edges={}
    if axis:
        if h1 or h2 or matching or hfirst: raise ValueError('unsupported axis frame')
        from pair_matrices import choose
        for i in (0,2):
            axis_edges.update(choose(c,w[i:i+2],[y for y in Y if mask[y]==3<<i]))
    for y in Y:
        if axis and mask[y] in (3,12):
            for z in range(4,16):
                val=axis_edges.get((z,y),False)
                if val is False: continue
                if val is True: put(z,y,True)
                else:
                    e=put(z,y); c.add(-e,val);c.add(e,neg(val))
        else:
            for i,b in enumerate(bits):
                if mask[y]&b: c.bound([put(z,y) for z in w[i]],1,True)
    caps=overlap_cap(h1,h2,shape)
    for x,y in combinations(Y,2):
        both=mask[x]&mask[y]; either=mask[x]|mask[y]
        if either&3!=3 and either&12!=12: continue
        if any(cap==0 and both&b for b,cap in zip(bits,caps)): continue
        put(x,y)
    for z in range(4,52):
        c.bound([get(z,t) for t in sorted(nbr[z])],5,True)

    for i in range(4):
        h=(h1,h2)[i//2]
        group=[] if axis else w[i][h:]
        for a,b in zip(group,group[1:]):
            c.lex([get(a,y) for y in Y],[get(b,y) for y in Y])
    pair_order = {}
    if matching:
        matched_axes=[]
        # Simultaneously label a maximum matching in each of the two
        # disjoint opposite-singleton bipartite subgraphs.
        for a,b in ((1,2),(4,8)):
            left=[x for x in Y if mask[x]==a]
            right=[x for x in Y if mask[x]==b]
            diagonal=[get(x,y) for x,y in zip(left,right)]
            matched_axes.append(list(zip(diagonal,left,right)))
            cover=[c.var() for _ in diagonal]
            for j,lit in enumerate(cover):
                c.add(-lit,diagonal[j])
                if j: c.add(-lit,cover[j-1])
            for u,v in zip(diagonal,diagonal[1:]): c.add(u,neg(v))
            for j,x in enumerate(left):
                for k,y in enumerate(right):
                    q=diagonal[k] if k<len(diagonal) else False
                    lcover=cover[j] if j<len(cover) else False
                    rcover=c.both(q,neg(cover[k])) if k<len(cover) else False
                    c.add(neg(get(x,y)),lcover,rcover)
            for side,vertices in enumerate((left,right)):
                for j,(x,y) in enumerate(zip(vertices,vertices[1:])):
                    prev=diagonal[j] if j<len(diagonal) else False
                    following=diagonal[j+1] if j+1<len(diagonal) else False
                    # Left matched pairs may be permuted simultaneously.
                    # The two unmatched tails have independent permutations.
                    same_partition=(c.either([neg(cover[j]),cover[j+1]]) if j+1<len(cover) else False)
                    pair_order[x]=c.either([neg(prev),c.both(following,same_partition)]) if side==0 else neg(prev)
        def witnesses(group):
            return [(e,[c.either([get(x,z),get(y,z)]) for z in Y]) for e,x,y in group]
        axis_a,axis_b=map(witnesses,matched_axes)
        for e,first in axis_a:
            for f,second in axis_b:
                c.add(neg(e),neg(f),*(c.both(u,v) for u,v in zip(first,second)))
    for x,y in zip(Y,Y[1:]):
        if mask[x]!=mask[y] or (axis and mask[x] in (3,12)): continue
        guard=pair_order.get(x,True)
        if hfirst:
            if matching: raise ValueError('interior order requires free color classes')
            others=[z for z in Y if z not in (x,y)]
            c.lex([get(x,z) for z in others],[get(y,z) for z in others])
            for z in others:
                a,bb=get(x,z),get(y,z)
                if a is False and bb is False: continue
                guard=c.both(guard,c.either([c.both(a,bb),c.both(neg(a),neg(bb))]))
        c.lex([get(p,x) for p in range(4,16)],[get(p,y) for p in range(4,16)],guard)

    for i,b in enumerate(bits):
        h=(h1,h2)[i//2]
        opp=i^1
        across=12 if i<2 else 3
        eta=sum(n*(m&across).bit_count() for m,n in enumerate(shape) if m&b)
        base=h1+h2+eta
        tau=[get(z,y) for z in w[opp][:h] for y in Y if mask[y]&b]
        sigma=[get(x,y) for x,y in combinations(Y,2) if mask[x]&mask[y]&b]
        c.bound(sigma,caps[i])
        c.bound(tau+sigma,(3 if cycle_rule else 4)-base)
        costs=(tau+sigma)*5
        weights={}
        for y in Y:
            if mask[y]&b: continue
            terms=([True]*(mask[y]&across).bit_count() +
                   [get(z,y) for z in w[opp][:h]] +
                   [get(x,y) for x in Y if mask[x]&b])
            th=c.thresholds(terms,5)
            weights[y]=[True]+th
            c.add(th[0])  # diameter 3
            costs.extend([neg(th[1])]*2+[th[3]]*2+[th[4]]*4)
        for z in w[opp][h:]:
            th=c.thresholds([get(z,y) for y in Y if mask[y]&b],4)
            weights[z]=[True,True,True]+th
            # g=0,1,2,3,4 gives T=1,0,1,4,9.
            costs.extend([neg(th[0]),th[1]]+[th[2]]*3+[th[3]]*5)
        if exact:
            for x,y in combinations(sorted(weights),2):
                lit=get(x,y)
                if lit is False: continue
                wx,wy=weights[x],weights[y]
                # w_x + w_y >= 5; each threshold above 5 spends one unit.
                for q in range(1,6): c.add(neg(lit),wx[q],wy[6-q])
                for val in range(6,len(wx)+len(wy)-1):
                    parts=[(wx[j],wy[val-j]) for j in range(max(0,val-len(wy)+1),min(val,len(wx)-1)+1)
                           if wx[j] is not False and wy[val-j] is not False]
                    if not parts: continue
                    surplus=c.var()
                    for a,bb in parts: c.add(neg(lit),neg(a),neg(bb),surplus)
                    costs.append(surplus)
        c.bound(costs,21-3*h-5*base)

    if path_counts:
        from square_paths import add_path_counts
        colors={y:tuple(int(bool(mask[y]&v)) for v in bits) for y in Y}
        layers=[list(w[i^1][(h1,h2)[i//2]:])+[y for y in Y if not mask[y]&bits[i]] for i in range(4)]
        add_path_counts(c,w,layers,colors,get,1)
    near={}
    two={}
    diagonal={}
    doubles=defaultdict(list)
    for x,y in combinations(range(52),2):
        paths=[c.both(get(x,z),get(y,z)) for z in sorted(nbr[x]&nbr[y])]
        for p in paths:
            c.add(neg(get(x,y)),neg(p))
        if x<4:
            if x^1!=y: c.bound(paths,1)
            else: c.bound(paths,2)
        else:
            th=c.thresholds(paths,3)
            c.add(neg(th[2]))
            doubles[x].append(th[1]); doubles[y].append(th[1])
        if cycle_rule:
            if x<4:
                two[x,y]=c.either(paths)
                diagonal[x,y]=(x^1)==y
            else:
                two[x,y]=th[0]
                diagonal[x,y]=th[1]
        if x<4 and y>=16:
            near[x,y]=bool(mask[y]&bits[x])
        else:
            near[x,y]=c.either([get(x,y)]+paths)
    for row in doubles.values(): c.bound(row,1)

    if cycle_rule:
        for (x,y),d in diagonal.items():
            if d is False: continue
            for z in nbr[x]:
                if z!=y:
                    c.add(neg(d),neg(get(x,z)),neg(two[min(z,y),max(z,y)]))
        # Sort distinguishable H rows last, once their W-neighborhoods coincide.
        if not matching and not hfirst:
            for x,y in zip(Y,Y[1:]):
                if mask[x]!=mask[y]: continue
                same=True
                for i,b in enumerate(bits):
                    if mask[x]&b:
                        same=c.both(same,c.either([c.both(get(z,x),get(z,y)) for z in w[i]]))
                others=[z for z in Y if z not in (x,y)]
                c.lex([get(x,z) for z in others],[get(y,z) for z in others],same)
    for (x,y),(z,t) in combinations(sorted(E),2):
        if len({x,y,z,t})==4:
            c.add(neg(get(x,y)),neg(get(z,t)),
                  *(near[min(a,b),max(a,b)] for a in (x,y) for b in (z,t)))
    return c
