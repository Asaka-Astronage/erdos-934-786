"""Enumerate ordinary label sets first, then distribute the second parents."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product


@lru_cache(None)
def direction_maps():
    return [p for p in permutations(range(4)) if p[0]//2==p[1]//2]


@lru_cache(None)
def half_key(mat,front_row,front_col):
    best=None
    for rows in permutations((0,1,2)):
        if front_row and rows[0]!=0: continue
        for cols in permutations((0,1,2)):
            if front_col and cols[0]!=0: continue
            key=tuple(mat[3*i+j] for i in rows for j in cols)
            if best is None or key<best: best=key
    return best


def alternative_cores(mode):
    adj=((0,2),(1,3))[:mode]
    pinned={i for pair in adj for i in pair}
    group=[p for p in direction_maps() if {tuple(sorted((p[i],p[j]))) for i,j in adj}==set(adj)]
    # Choose actual edges, with no preliminary test on their degree sequences.
    halves=[]
    for start in (0,2):
        choices=set()
        for n in range(5):
            for cells in combinations(range(9),n):
                matrix=tuple(int(k in cells) for k in range(9))
                choices.add(half_key(matrix,start in pinned,start+1 in pinned))
        halves.append(choices)
    result={}
    for x,y in product(*halves):
        transforms={}
        for p in group:
            moved=[None,None]
            for i,mat in ((0,x),(2,y)):
                a,b=p[i],p[i+1]
                if a>b: mat=tuple(mat[j*3+k] for k in range(3) for j in range(3))
                s=min(a,b)
                moved[s//2]=half_key(mat,s in pinned,s+1 in pinned)
            transforms[p]=tuple(moved)
        if (x,y)!=min(transforms.values()):continue
        edges=set()
        def add(a,b):edges.add((min(a,b),max(a,b)))
        for i,j in product((0,1),(2,3)):add(i,j)
        for i in range(4):
            for k in range(3):add(i,4+3*i+k)
        for i,j in adj:add(4+3*i,4+3*j)
        for i,mat in ((0,x),(2,y)):
            for k,v in enumerate(mat):
                if v:add(4+3*i+k//3,4+3*(i+1)+k%3)
        nbr=[set() for _ in range(16)]
        for a,b in edges:nbr[a].add(b);nbr[b].add(a)
        info=[]
        for i in range(4):
            parent=[len(nbr[v]&nbr[i]) if v!=i and v not in nbr[i] else 0 for v in range(16)]
            if max(parent)>2:break
            layer={v for v in range(16) if parent[v]}
            B=sum(max(0,k-1) for k in parent)
            I=sum(a in layer and b in layer for a,b in edges)
            if B>2 or I>(4 if B==1 else 1):break
            forward=sum(sum(t in layer for t in nbr[v]) for v in layer if parent[v]==2)
            wbar=range(4+3*(i^1),7+3*(i^1))
            bins=tuple((z in layer,5-len(nbr[z]),len(nbr[z]&layer)) for z in wbar)
            total=sum(5-len(nbr[z]) for z in range(4+3*i,7+3*i))
            info.append((B,I,forward,bins,total))
        if len(info)==4:
            result[(x,y)]=(tuple(info),tuple(p for p,t in transforms.items() if t==(x,y)))
    return result


def orbit(items,syms,caps):
    return min((tuple(sorted((tuple(t[i] for i in p),n) for t,n in items)),
                tuple(caps[i] for i in p)) for p in syms)


@lru_cache(None)
def budget(info,delta,eta,tag_edges,both):
    B,I,forward,bins,total=info
    cap=-1
    for g in product(*(range(slots+1) for selected,slots,links in bins)):
        if sum(g)!=both:continue
        used=0; fixed=I+eta
        for inc,(selected,slots,links) in zip(g,bins):
            if selected:
                fixed+=inc
            else:
                a=links+inc; b=5-a
                used+=3-b+6-a*b
        for sigma in range(5):
            j=fixed+sigma
            if j>(4 if B+delta==1 else 1):continue
            if used+3*(forward+tag_edges)+5*j<=31-10*(B+delta):
                cap=max(cap,sigma)
    return cap


def alternative_shapes(info,sym):
    result=set()
    base=[v[0] for v in info]
    types=[m for m in range(16) if m&3 and m&12]
    def finish(count,delta):
        cap=[]
        for i in range(4):
            e=tag=both=0
            for t,n in count.items():
                if not t[i]:continue
                cross=sum(t[2:]) if i<2 else sum(t[:2])
                e+=n*cross
                if t[i]==2:tag+=n*cross
                both+=n*t[i^1]
            cap.append(budget(info[i],delta[i],e,tag,both))
        if min(cap)<0:return
        for t,n in count.items():
            possible=plain=0
            for v,amount in count.items():
                union=tuple(a+b for a,b in zip(t,v))
                if not (all(union[:2]) or all(union[2:])):continue
                overlap=[i for i in range(4) if t[i] and v[i]]
                if any(cap[i]<1 for i in overlap):continue
                possible+=amount-(t==v)
                if not overlap:plain+=amount-(t==v)
            degree=5-sum(t)
            if possible<degree or n*(degree-plain)>2*sum(cap[i] for i in range(4) if t[i]):
                return
        result.add(orbit(count.items(),sym,cap))

    for delta in product(*(range(3-b) for b in base)):
        if max(b+d for b,d in zip(base,delta))!=2:continue
        totals=[v[4]-d for v,d in zip(info,delta)]
        limits=[(1 if b+d==2 else 4)-v[1] for b,d,v in zip(base,delta,info)]
        if min(limits)<0:continue
        repeat=[i for i in range(4) if delta[i]]
        def assign(count,pos):
            if pos==len(repeat):
                finish(count,delta);return
            i=repeat[pos]
            for old in list(count):
                if old[i]!=1 or sum(old)>=5 or old.count(2)>=2:continue
                new=list(old);new[i]=2;new=tuple(new)
                copy=count.copy()
                copy[old]-=1
                if copy[old]==0:del copy[old]
                copy[new]=copy.get(new,0)+1
                assign(copy,pos+1)
        for size in range(sum(limits)//2+1):
            for bag in combinations_with_replacement(types,size):
                spent=[sum(((m&12) if i<2 else (m&3)).bit_count() for m in bag if m&(1<<i))
                       for i in range(4)]
                if any(x>y for x,y in zip(spent,limits)):continue
                left=[totals[i]-sum(bool(m&(1<<i)) for m in bag) for i in range(4)]
                if min(left)<0:continue
                for n0,n2 in product(range(left[0]+1),range(left[2]+1)):
                    a,b=left[0]-n0,left[2]-n2
                    n1,n3=left[1]-a,left[3]-b
                    empty=36-size-a-b-n0-n1-n2-n3
                    if min(n1,n3,empty)<0:continue
                    counts=Counter(bag)
                    counts.update({0:empty,1:n0,2:n1,4:n2,8:n3,3:a,12:b})
                    count={tuple((m>>i)&1 for i in range(4)):n for m,n in counts.items() if n}
                    assign(count,0)
    return result
