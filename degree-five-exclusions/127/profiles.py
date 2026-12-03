"""List candidate outer-layer profiles, represented by multiplicities of parent vectors."""
from itertools import combinations, permutations, combinations_with_replacement, product
from collections import Counter
from functools import lru_cache
import argparse, json

DIR=range(4)
PAIRS=tuple(combinations(DIR,2))
def vec(inds):
    return tuple(inds.count(i) for i in DIR)
REG=tuple(vec(t) for t in PAIRS)
def mask(v):
    return sum(1<<i for i in DIR if v[i])
def move(v,perm):
    return tuple(v[i] for i in perm)
def scope(I):
    return [p for p in permutations(DIR) if not I or {p[0],p[1]}=={0,1}]
def degrees(I):
    for f,r,p in product(range(2),range(5),range(5)):
        g=4-2*I+r-2*p-3*f
        L=6*f+2*(r+p)
        if g<0 or L>8-4*I or (r and g+p<4):
            continue
        # Each a=1 vertex needs four distinct a=3,4 neighbors, never an isolated a=5.
        if r>=2 and g+p==4:
            continue
        yield f,r,p,g,8-4*I-L

@lru_cache(None)
def vectors(a):
    return tuple(vec(t) for t in combinations_with_replacement(DIR,a) if max(vec(t))<=3)

def normal_counts(h):
    total=sum(h)//2
    for x in range(min(h[0],h[1])+1):
        for y in range(min(h[0]-x,h[2])+1):
            z=h[0]-x-y
            ns=(x,y,z,z+total-h[0]-h[3],y+total-h[0]-h[2],x+total-h[0]-h[1])
            if min(ns)>=0:
                yield ns

def make(I,only=None):
    slots=(16-I,16-I,16,16)
    sym=scope(I)
    for f,r,p,g,E in degrees(I):
        if only and (f,r,p,g)!=only:
            continue
        for ndup in range(E//3+1):
            # Enumerate single-direction vertices first and quotient direction permutations.
            for singles in combinations_with_replacement(vectors(1),r):
                if tuple(sorted(singles))!=min(tuple(sorted(move(v,perm) for v in singles)) for perm in sym):
                    continue
                keep=[perm for perm in sym if sorted(move(v,perm) for v in singles)==sorted(singles)]
                for dd in combinations_with_replacement(DIR,ndup):
                    dup=tuple(vec((i,i)) for i in dd)
                    if tuple(sorted(dup))!=min(tuple(sorted(move(v,pm) for v in dup)) for pm in keep):
                        continue
                    sym2=[pm for pm in keep if sorted(move(v,pm) for v in dup)==sorted(dup)]
                    base=singles+dup
                    # High vertices able to meet the required low-direction neighbors.
                    demand=[sum(5-sum(v) for v in base if v[i]) for i in DIR]
                    need=[max((5-sum(v) for v in base if v[i]),default=0) for i in DIR]
                    for fours in combinations_with_replacement(vectors(4),p):
                        cost=3*ndup+sum(4-mask(v).bit_count() for v in fours)
                        if cost>E: continue
                        cand3=[v for v in vectors(3) if 2*(3-mask(v).bit_count())<=E-cost]
                        # Distinct a=3 vertices with all other directions are the only
                        # a=3 neighbors of a singleton in direction i.
                        required=[]
                        for i in DIR:
                            avail=sum((mask(v)|(1<<i))==15 for v in fours)
                            n=max(0,need[i]-avail,(demand[i]-avail+1)//2)
                            required.extend([vec(tuple(j for j in DIR if j!=i))]*n)
                        if len(required)>g: continue
                        for extra3 in combinations_with_replacement(cand3,g-len(required)):
                            threes=tuple(required)+extra3
                            if cost+sum(2*(3-mask(v).bit_count()) for v in threes)>E: continue
                            for fives in combinations_with_replacement(vectors(5),f):
                                sp=tuple(sorted(base+fours+threes+fives))
                                if any(sum(max(0,v[i]-1) for v in sp)>2 for i in DIR): continue
                                if any(tuple(sorted(move(v,pm) for v in sp))<sp for pm in sym2): continue
                                stab=[pm for pm in sym2 if tuple(sorted(move(v,pm) for v in sp))==sp]
                                h=tuple(slots[i]-sum(v[i] for v in sp) for i in DIR)
                                if min(h)<0: continue
                                info=[(mask(v),5-sum(v)) for v in sp]
                                avail=[sum(d for m,d in info if (m|mask(v))==15) for v in REG]
                                for ns in normal_counts(h):
                                    deficit=[3*n-min(3*n,3*ns[5-j],n*ns[5-j]) for j,n in enumerate(ns)]
                                    if sum(deficit)>sum(d for m,d in info) or any(a>b for a,b in zip(deficit,avail)): continue
                                    if any(sum(ns[t] for t,v in enumerate(REG) if (mask(v)|m)==15)+sum(k!=l and b>0 and (a|m)==15 for l,(a,b) in enumerate(info))<d for k,(m,d) in enumerate(info)): continue
                                    nv=dict(zip(REG,ns))
                                    if any(tuple(nv[move(v,pm)] for v in REG)<ns for pm in stab): continue
                                    yield (I,sp,ns)

def run():
    parser=argparse.ArgumentParser()
    parser.add_argument('I',type=int,choices=[0,1])
    parser.add_argument('--only',type=int,nargs=4)
    parser.add_argument('--output')
    args=parser.parse_args()
    out=open(args.output,'w') if args.output else None
    c=Counter()
    for row in make(args.I,tuple(args.only or ())):
        c[tuple(sorted(Counter(map(sum,row[1])).items()))]+=1
        if out: print(json.dumps(row,separators=(',',':')),file=out)
    if out: out.close()
    for p,n in c.items():print(p,n)
    print('total',sum(c.values()))
if __name__=='__main__': run()
