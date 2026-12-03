"""Arithmetic CNFs for a profile missing from the terminal catalogue.

Colors need not be canonical here. Block all permitted permutations of every
archived profile. The SAT inputs use integer totals and capacities directly.
"""
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
from functools import lru_cache
import json
from model import CNF,T,F

D=range(4)
S=((0,1),(0,2),(0,3),(1,2),(1,3),(2,3))

def families():
    for I in (0,1):
        for f,r,p,g in product(range(2),range(5),range(5),range(9)):
            if g-r+2*p+3*f!=4-2*I:continue
            E=8-4*I-6*f-2*(r+p)
            if E<0 or (r and g+p<4) or (r>=2 and g+p==4):continue
            for dup in range(E//3+1):yield I,r,dup,g,p,f

def name(fam):return 'cover-'+'-'.join(map(str,fam))

def vectors(a):
    return sorted(set(tuple(v.count(i) for i in D) for v in combinations_with_replacement(D,a)
                      if max(v.count(i) for i in D)<=3))

@lru_cache(None)
def catalog(I):
    return [json.loads(s) for s in Path(__file__).with_name(f'I{I}.jsonl').read_text().splitlines()]

def cap_levels(C,ls,k):
    return C.thresholds(ls,min(k,len(ls)))+[F]*max(k-len(ls),0)

def encode_cover(fam):
    I,r,dup,g,p,f=fam
    degrees=[1]*r+[2]*dup+[3]*g+[4]*p+[5]*f
    N=30-len(degrees)
    C=CNF()
    choices=[]
    masks=[]
    slots=[16-I,16-I,16,16]
    for a in degrees:
        types=[v for v in vectors(a) if a!=2 or max(v)==2]
        opts={v:C.var() for v in types}
        C.card(list(opts.values()),1,True)
        if choices and degrees[len(choices)-1]==a:
            old=choices[-1]
            for v,x in opts.items():
                C.add(-x,*(y for w,y in old.items() if w<=v))
        choices.append(opts)
        masks.append({m:C.OR(*(x for v,x in opts.items() if tuple(i for i in D if v[i])==m))
                      for m in sorted({tuple(i for i in D if v[i]) for v in opts})})
    def spec(j,test):
        return C.OR(*(x for v,x in choices[j].items() if test(v)))
    repeats=[]
    for j,a in enumerate(degrees):
        for k in range(1,a):
            v=spec(j,lambda h:a-sum(q>0 for q in h)>=k)
            repeats.extend([v]*(5-a))
    C.card(repeats,8-4*I-6*f-2*(r+p))
    # Domain for n_s and its unary lower bounds.
    group=[]; atleast=[]
    for s in S:
        opts=[C.var() for _ in range(min(N,slots[s[0]],slots[s[1]])+1)]
        C.card(opts,1,True)
        group.append(opts)
        at=[T]+[F]*len(opts)
        for k in range(len(opts)-1,0,-1):at[k]=C.OR(opts[k],at[k+1])
        atleast.append(at)
    C.card([v for at in atleast for v in at[1:-1]],N,True)
    for i in D:
        nslots=[v for s,at in zip(S,atleast) if i in s for v in at[1:-1]]
        dups=[]
        for j,a in enumerate(degrees):
            for k in range(1,min(a,3)+1):
                v=spec(j,lambda h:h[i]>=k)
                nslots.append(v)
                if k>1:dups.append(v)
        C.card(nslots,slots[i],True)
        C.card(dups,2)
        demand=[];supply=[]
        for j,a in enumerate(degrees):
            demand.extend([masks[j].get((i,),F)]*(5-a))
            yes=C.OR(*(x for m,x in masks[j].items() if all(d==i or d in m for d in D)))
            supply.extend([yes]*(5-a))
        C.card(demand+[-x for x in supply],len(supply))
    # Distinct possible partners for each special vertex.
    for j,a in enumerate(degrees):
        for m,chosen in masks[j].items():
            d=5-a
            if d==0:continue
            candidates=[]
            for s,at in zip(S,atleast):
                if len(set(s)|set(m))==4:candidates.extend(at[1:1+d])
            for l,ms in enumerate(masks):
                if j!=l and degrees[l]!=5:
                    candidates.append(C.OR(*(x for m2,x in ms.items() if len(set(m2)|set(m))==4)))
            at=cap_levels(C,candidates,d)
            C.add(-chosen,at[d-1])
    # At least 3a-min(3a,3b,ab) stubs must leave each ordinary side.
    total=sum(5-a for a in degrees)
    allreq=[]
    for idx,s in enumerate(S):
        maxreq=total+1
        req=[T]+[C.var() for _ in range(maxreq)]
        for k in range(2,len(req)):C.add(-req[k],req[k-1])
        for a,x in enumerate(group[idx]):
            for b,y in enumerate(group[5-idx]):
                d=3*a-min(3*a,3*b,a*b)
                if d:C.add(-x,-y,req[min(maxreq,d)])
        avail=[]
        for j,deg in enumerate(degrees):
            yes=C.OR(*(x for m,x in masks[j].items() if len(set(m)|set(s))==4))
            avail.extend([yes]*(5-deg))
        supply=cap_levels(C,avail,maxreq)
        for x,y in zip(req[1:],supply):C.add(-x,y)
        allreq.extend(req[1:])
    C.card(allreq,total)
    # Break just the freely permutable other colors at direction zero.
    comparisons=[(1,2)] if I else [(0,1),(1,2)]
    for i,j in comparisons:
        for k in range(1,min(len(atleast[i]),len(atleast[j]))):
            C.add(-atleast[i][k],atleast[j][k])
    # Block by the actual vectors and all six populations (not a hash).
    blocked=set()
    for _,ss,ns in catalog(I):
        if sorted(map(sum,ss))!=degrees:continue
        for perm in permutations(D):
            if I and {perm[0],perm[1]}!={0,1}:continue
            vv=sorted((tuple(z[i] for i in perm) for z in ss),key=lambda z:(sum(z),z))
            # Coordinates after relabeling: direction j now means old direction perm[j].
            nn=tuple(ns[S.index(tuple(sorted(perm[i] for i in s)))] for s in S)
            if any(nn[i]>nn[j] for i,j in comparisons):continue
            key=(tuple(vv),nn)
            if key in blocked:continue
            blocked.add(key)
            terms=[choices[j][z] for j,z in enumerate(vv)]+[grp[k] for grp,k in zip(group,nn)]
            C.add(*(-x for x in terms))
    return C,len(blocked)

if __name__=='__main__':
    import sys
    if len(sys.argv)==1:
        for fam in families():print(name(fam))
    else:
        fam=tuple(map(int,sys.argv[1].split('-')[1:]))
        c,n=encode_cover(fam)
        c.write(sys.argv[2])
        print(n,c.n,len(c.cs))
