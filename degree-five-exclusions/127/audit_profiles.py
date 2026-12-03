"""Independent enumeration using digit strings and the *totals* of opposite groups."""
import sys
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement as multisets, permutations, product

D=range(4)
P=('01','02','03','12','13','23')
def support(s):return set(s)
@lru_cache(None)
def kinds(n):
    return tuple(''.join(s) for s in multisets('0123',n) if max(Counter(s).values())<=3)
@lru_cache(None)
def options(deg,count,maxloss): # count histograms over all allowed vectors
    if count==0:return ((),)
    return tuple(xs for xs in multisets(kinds(deg),count)
                 if sum((len(x)-len(set(x)))*(5-deg) for x in xs)<=maxloss)
@lru_cache(None)
def maps(I):
    return [str.maketrans(dict(zip('0123',p))) for p in permutations('0123') if I==0 or set(p[:2])==set('01')]
# dictionaries are unhashable, use permutation index in the string action
@lru_cache(None)
def image(s,I,j):
    return ''.join(sorted(s.translate(maps(I)[j])))
def canonical(I,special,nn):
    transforms=[]
    for j in range(len(maps(I))):
        special2=tuple(sorted(image(s,I,j) for s in special))
        nn2=[0]*6
        for s,n in zip(P,nn):nn2[P.index(image(s,I,j))]=n
        transforms.append((special2,tuple(nn2)))
    return min(transforms)
def catalogue(I):
    seen=set()
    for n1,n3,n4,n5 in product(range(5),range(9),range(5),range(2)):
        L=2*n1+2*n4+6*n5
        E=8-4*I-L
        if E<0 or -n1+n3+2*n4+3*n5!=4-2*I:continue
        if n1 and (n3+n4<4 or (n1>1 and n3+n4==4)):continue
        for n2rep in range(E//3+1):
            n=30-(n1+n2rep+n3+n4+n5)
            for xs in multisets('0123',n1):
                # canonicalize *all* exceptional masks at the end. Use only the first
                # color class here as a speed optimization, independent of output order.
                if tuple(sorted(xs))!=min(tuple(sorted(image(x,I,j) for x in xs)) for j in range(len(maps(I)))):continue
                for ds in multisets(('00','11','22','33'),n2rep):
                    for v4 in options(4,n4,E-3*n2rep):
                        for v3 in options(3,n3,E-3*n2rep):
                            vec=xs+ds+v4+v3
                            if sum((len(x)-len(set(x)))*(5-len(x)) for x in vec)>E:continue
                            # Counting the available neighbors of each one-color class.
                            ok=True
                            for i in set(xs+tuple(x[0] for x in ds)):
                                lows=[x for x in xs+ds if x[0]==i]
                                elig=[x for x in v3+v4 if len(set(x+i))==4]
                                if len(elig)<max(5-len(x) for x in lows) or sum(5-len(x) for x in elig)<sum(5-len(x) for x in lows):
                                    ok=False;break
                            if not ok:continue
                            for v5 in options(5,n5,0):
                                sp=tuple(sorted(vec+v5))
                                h=[16-(I and i in '01')-sum(x.count(i) for x in sp) for i in '0123']
                                if min(h)<0 or any(sum(max(0,x.count(i)-1) for x in sp)>2 for i in '0123'):continue
                                # Enumerate total size of each of the three pair partitions.
                                diff=[h[0]+h[i]-n for i in (1,2,3)]
                                for t0 in range(abs(diff[0]),n+1,2):
                                    for t1 in range(abs(diff[1]),n-t0+1,2):
                                        ts=[t0,t1,n-t0-t1]
                                        if ts[2]<abs(diff[2]) or (ts[2]-diff[2])%2:continue
                                        nn=[(t+d)//2 for t,d in zip(ts,diff)]+[(t-d)//2 for t,d in reversed(list(zip(ts,diff)))]
                                        # Ordinary pair edges can fill at most min(3a,3b,ab) slots per side.
                                        need=[3*nn[k]-min(3*nn[k],3*nn[5-k],nn[k]*nn[5-k]) for k in range(6)]
                                        if sum(need)>sum(5-len(x) for x in sp):continue
                                        if any(need[k]>sum(5-len(x) for x in sp if len(set(x+P[k]))==4) for k in range(6)):continue
                                        ok=True
                                        for j,x in enumerate(sp):
                                            cand=sum(nn[k] for k in range(6) if len(set(x+P[k]))==4)
                                            cand+=sum(j!=i and len(y)<5 and len(set(x+y))==4 for i,y in enumerate(sp))
                                            if cand<5-len(x):ok=False;break
                                        if ok:seen.add(canonical(I,sp,nn))
    return seen

def validate(I):
    from pathlib import Path
    rows=[json.loads(l) for l in Path(f'I{I}.jsonl').read_text().splitlines()]
    def string(v):return ''.join(str(i)*k for i,k in enumerate(v))
    expect={canonical(I,tuple(string(v) for v in sp),ns) for tag,sp,ns in rows}
    assert len(rows)==len(expect)
    got=catalogue(I)
    print('I',I,'profiles',len(got),'stored',len(expect),'missing',len(got-expect),'extra',len(expect-got),flush=True)
    assert got==expect
if __name__=='__main__':
    for I in (1,0): validate(I)
