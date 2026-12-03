"""Full graph CNF around a square, with exact budgets at its four vertices."""
from itertools import combinations
from collections import defaultdict
from regular import CNF,neg


def encode(core,profile,anchored=False,noarc=False,global_cycles=False,quick=False):
    matching,left_matrix,right_matrix,frame,_,_=core
    items,cap=profile
    c=CNF();W=[range(4+3*i,7+3*i) for i in range(4)]
    Y=range(16,52)
    colors=dict(zip(Y,[m for m,n in items for _ in range(n)]))
    assert len(colors)==36
    E={}; allowed=[set() for _ in range(52)]
    def edge(x,y,fixed=False):
        key=min(x,y),max(x,y)
        assert x!=y and key not in E
        E[key]=True if fixed else c.var()
        allowed[x].add(y);allowed[y].add(x)
        return E[key]
    def get(x,y):
        return E.get((min(x,y),max(x,y)),False)
    for x in range(16):
        for y in sorted(frame[x]):
            if y>x:edge(x,y,True)
    assigned={}
    if anchored:
        # Unique tagged vertices have a repeated direction. The first such
        # vertex meeting a fully symmetric W_i fixes its one or two children.
        for i,row in enumerate(W):
            tagged=[y for y,t in colors.items() if 2 in t and t[i]]
            if tagged and all(frame[z]==frame[row[0]] for z in row):
                y=min(tagged,key=lambda y:(-colors[y][i],y))
                assigned[y,i]=set(row[:colors[y][i]])
    for y,m in colors.items():
        for i,n in enumerate(m):
            if (y,i) in assigned:
                for z in sorted(assigned[y,i]): edge(z,y,True)
            elif n:
                c.bound([edge(z,y) for z in W[i]],n,True)
    for x,y in combinations(Y,2):
        m,t=colors[x],colors[y]
        if not ((m[0]+t[0] and m[1]+t[1]) or (m[2]+t[2] and m[3]+t[3])):continue
        if any(not cap[i] and m[i] and t[i] for i in range(4)):continue
        if noarc and any((m[i]==2 and t[i]) or (t[i]==2 and m[i]) for i in range(4)):continue
        edge(x,y)
    for z in range(4,52):
        c.bound([get(z,t) for t in sorted(allowed[z])],5,True)
    for i,row in enumerate(W):
        twins=defaultdict(list)
        for z in row:
            fixed=tuple(y for (y,j),neighbors in assigned.items() if i==j and z in neighbors)
            twins[tuple(sorted(frame[z])),fixed].append(z)
        for group in twins.values():
            for a,b in zip(group,group[1:]):
                c.lex([get(a,y) for y in Y],[get(b,y) for y in Y])
    for x in range(16,51):
        if colors[x]==colors[x+1]:
            c.lex([get(z,x) for z in range(4,16)],[get(z,x+1) for z in range(4,16)])

    outer_layers=[]
    for root in range(4):
        second=set.union(*(frame[v] for v in frame[root]))-frame[root]-{root}
        repeated={z for z in second if len(frame[z]&frame[root])==2}
        for y in Y:
            if colors[y][root]: second.add(y)
            if colors[y][root]==2: repeated.add(y)
        b=len(repeated)
        assert b in (1,2)
        outer=sorted(set(range(52))-second-frame[root]-{root})
        outer_layers.append(outer)
        internal=[get(z,t) for z,t in combinations(sorted(second),2) if get(z,t) is not False]
        c.bound(internal,1 if b==2 else 4)
        qloss=[get(z,t) for z in sorted(repeated) for t in sorted(second) if get(z,t) is not False]
        costs=internal*5+qloss*3
        levels={}
        for x in outer:
            far_parents=[get(x,z) for z in sorted(second) if get(x,z) is not False]
            multi=[get(x,z) for z in sorted(repeated) if get(x,z) is not False]
            ath=c.thresholds(far_parents,5)
            qth=c.thresholds(multi,2)
            c.add(ath[0])
            levels[x]=[True]+c.thresholds(far_parents+multi,7)+[False]
            for a in range(1,6):
                exact_a=c.both(ath[a-1],neg(ath[a]) if a<5 else True)
                if exact_a is False:continue
                for q in range(min(a,2)+1):
                    loss=6-a*(5-a)+q*(a-2)
                    if loss==0: continue
                    exact_q=c.both(qth[q-1] if q else True,neg(qth[q]) if q<2 else True)
                    costs.extend([c.both(exact_a,exact_q)]*loss)
        for x,y in combinations(outer,2):
            e=get(x,y)
            if e is False:continue
            lx,ly=levels[x],levels[y]
            for t in range(1,6):
                c.add(neg(e),lx[t],ly[6-t])
            # One unit per surplus threshold, forced by two lower bounds.
            for s in range(6,15):
                choices=[(lx[k],ly[s-k]) for k in range(max(0,s-7),min(s,7)+1)
                         if lx[k] is not False and ly[s-k] is not False]
                if not choices:continue
                cost=c.var()
                for a,bb in choices:c.add(neg(e),neg(a),neg(bb),cost)
                costs.append(cost)
        c.bound(costs,31-10*b)

    if anchored:
        from square_paths import add_path_counts
        if not quick: add_path_counts(c,W,outer_layers,colors,get,2)
        for x in range(16,51):
            y=x+1
            if colors[x]!=colors[y]: continue
            same=True
            for z in range(4,16):
                a,b=get(z,x),get(z,y)
                if a is False and b is False: continue
                same=c.both(same,c.either([c.both(a,b),c.both(neg(a),neg(b))]))
            others=[z for z in Y if z not in (x,y)]
            c.lex([get(x,z) for z in others],[get(y,z) for z in others],same)
    special_diagonals=set()
    if noarc:
        assert anchored and not matching and not any(left_matrix) and not any(right_matrix)
        special_diagonals.update(((0,1),(2,3)))
        for y,tag in colors.items():
            for i,n in enumerate(tag):
                if n!=2: continue
                special_diagonals.add((i,y))
                parents=sorted(assigned[y,i]);special_diagonals.add(tuple(parents))
    near={}; two={}; doubles=defaultdict(list)
    cycle_paths={}; diagonals={}
    for a,b in combinations(range(52),2):
        centers=sorted(allowed[a]&allowed[b])
        paths=[c.both(get(a,z),get(z,b)) for z in centers]
        for p in paths:c.add(neg(get(a,b)),neg(p))
        th=c.thresholds(paths,3)
        if noarc: two[a,b]=th[0]
        if global_cycles and th[1] is not False:
            diagonals[a,b]=th[1];cycle_paths[a,b]=list(zip(centers,paths))
        c.add(neg(th[2]))   # no K_{2,3}
        doubles[a].append(th[1]);doubles[b].append(th[1])
        if a<4 and b>=16:
            near[a,b]=bool(colors[b][a])
        else:
            near[a,b]=c.either([get(a,b),th[0]])
    for group in doubles.values():c.bound(group,2)
    for x,y in sorted(special_diagonals):
        for z in sorted(allowed[x]-{y}):
            c.add(neg(get(x,z)),neg(two[min(z,y),max(z,y)]))
    if global_cycles:
        assert noarc
        heavy={v:c.thresholds(doubles[v],2)[1] for v in range(52)}
        through=defaultdict(list)
        for (x,y),diag in diagonals.items():
            involved=c.var()
            for v in (x,y): c.add(neg(diag),neg(heavy[v]),involved)
            for z,path in cycle_paths[x,y]:
                in_square=c.both(diag,path)
                c.add(neg(in_square),neg(heavy[z]),involved)
                if x<z: through[x,z].append(in_square)
                if y<z: through[y,z].append(in_square)
            for z in sorted(allowed[x]-{y}):
                c.add(-involved,neg(get(x,z)),neg(two[min(z,y),max(z,y)]))
        for terms in through.values(): c.bound(terms,1)
        for v in range(4,52):
            internal=[]
            for (a,b),e in E.items():
                if v in (a,b): continue
                at_a=two[min(v,a),max(v,a)];at_b=two[min(v,b),max(v,b)]
                if at_a is False or at_b is False: continue
                internal.append(c.both(e,c.both(at_a,at_b)))
            c.add(neg(heavy[v]),neg(c.thresholds(internal,2)[1]))
    for (a,b),(p,q) in combinations(sorted(E),2):
        if len({a,b,p,q})==4:
            c.add(neg(get(a,b)),neg(get(p,q)),
                  *(near[min(x,y),max(x,y)] for x in (a,b) for y in (p,q)))
    return c
