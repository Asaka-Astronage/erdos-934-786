"""Positive-edge-first enumeration of square-free direction profiles."""
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from functools import lru_cache
import regular
F=31
S=tuple((1<<i)+(1<<j) for i,j in combinations(range(5),2))
bits=(1,2,4,8,16)
# Positive edges are ordered with those using leaves first. This order by
# valencies is invariant under direction permutations, within each block
# ordinary numeric order breaks ties.
maps=[]
for perm in permutations(range(5)):
    maps.append(tuple(sum(1<<perm[i] for i in range(5) if m & (1<<i)) for m in range(32)))

def make_events():
    masks=[m for m in range(1,31) if m.bit_count() in (2,3,4)]
    entries=[]
    for a,b in combinations_with_replacement(masks,2):
        if (a|b)==F and a&b:
            leaves=int(a.bit_count()==4)+int(b.bit_count()==4)
            entries.append((-leaves,(a&b).bit_count(),a,b))
    return sorted(entries)

EVENTS=make_events()
EVENT_INDEX={(a,b):i for i,(_,_,a,b) in enumerate(EVENTS)}
EVENT_MAPS=[tuple(EVENT_INDEX[tuple(sorted((perm[a],perm[b])))] for _,_,a,b in EVENTS)
            for perm in maps]

def eventsets(p,e,j):
    # At fixed length the lexicographically first sorted multiset in an orbit
    # has a canonical prefix at every length. Inserting the remaining elements
    # into a smaller image of a prefix could only make that prefix smaller.
    def walk(start,remaining,loss,indices,overlaps):
        if remaining==0 and loss==0:
            yield tuple((EVENTS[i][2],EVENTS[i][3]) for i in indices)
            return
        for i in range(start,len(EVENTS)):
            neg_leaves,cost,a,b=EVENTS[i]
            if -neg_leaves>remaining or cost>loss or (remaining and neg_leaves==0):
                continue
            shared=a&b
            ov=[n+bool(shared&v) for n,v in zip(overlaps,bits)]
            if max(ov)>j: continue
            path=indices+[i]
            if any(sorted(perm[x] for x in path)<path for perm in EVENT_MAPS):
                continue
            yield from walk(i,remaining+neg_leaves,loss-cost,path,ov)
    return walk(0,p,e,[],[0]*5)

def canon(vec):
    return min(tuple(vec[index] for index in p) for p in maps)

def profiles(case):
    j=case.j
    r,n2,n3,n4,n5=case.counts
    p=n4-4*r
    e=31-5*j-2*(r+n4)-6*n5
    answers=set()
    event_seen=set()
    for edges in eventsets(p,e,j):
        # All subsequent steps only depend on the endpoints, and on per-direction overlaps.
        ends=Counter(x for edge in edges for x in edge)
        overlap=[sum(bool(a&b&v) for a,b in edges) for v in bits]
        if max(overlap)>j: continue
        key=tuple(ends[i] for i in range(32))+tuple(overlap)
        if key in event_seen: continue
        event_seen.add(key)
        opts=[]
        for s in S:
            sl,sr=ends[s],ends[F^s]
            pairs=[]
            for k in range(n2+1):
                h=3*k-sl
                if h<0 or (h+sr)%2: continue
                l=(h+sr)//2
                if l>n3 or h>k*l or h-l>k*(k-1)//2 or h>2*l: continue
                if k>sl and l<3: continue
                pairs.append((k,l))
            if not pairs: break
            opts.append(pairs)
        if len(opts)<10 or sum(t[0][0] for t in opts)>n2: continue
        # Enumerate in decreasing group complexity; minimum remaining sums prune.
        low=[0]*11
        for i in reversed(range(10)): low[i]=low[i+1]+opts[i][0][0]
        seed=[0]*32
        seed[F]=n5
        for v in bits: seed[F^v]=ends[F^v]
        def walk(i,rem):
            if i==10:
                if rem: return
                for centers in combinations_with_replacement(bits,r):
                    counts=seed.copy()
                    for v in centers:
                        counts[v]+=1
                        counts[F^v]+=4
                    incidence=[16-sum(counts[m] for m in range(1,32) if m&v) for v in bits]
                    if min(incidence)<0 or sum(incidence)!=2*j: continue
                    if any(a+b>j for a,b in zip(incidence,overlap)): continue
                    answers.add(canon(counts))
                return
            s=S[i]
            for k,l in opts[i]:
                if k+low[i+1]>rem: break
                seed[s],seed[F^s]=k,l
                walk(i+1,rem-k)
        walk(0,n2)
    return sorted(answers)

if __name__=='__main__':
    import sys
    for name in sys.argv[1:]:
        ans=profiles(regular.cases()[name])
        print(name,len(ans))
