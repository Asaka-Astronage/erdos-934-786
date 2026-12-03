from itertools import product,permutations
from collections import Counter
F=15; bits=(1,2,4,8); AX=(3,12)
mixed=[m for m in range(1,16) if m&3 and m&12]
perms=[p for p in permutations(range(4)) if ((p[0]<2)==(p[1]<2))]
maps=[tuple(sum(1<<p[i] for i in range(4) if m&(1<<i)) for m in range(16)) for p in perms]
def profiles(h1,h2):
    h=h1+h2
    budget=4-h
    if budget<0: return
    candidates=[]
    shape=[0]*16
    sym=[p for p in maps if h1==h2 or p[3]==3]
    def steps(i,left):
        if i==len(mixed):
            fixed=[sum(shape[m] for m in mixed if m&v) for v in bits]
            dirs=[12-h1,12-h1,12-h2,12-h2]
            for a,b in product(range(min(dirs[0]-fixed[0],dirs[1]-fixed[1])+1),
                               range(min(dirs[2]-fixed[2],dirs[3]-fixed[3])+1)):
                shape[3]=a;shape[12]=b
                for j,v in enumerate(bits):
                    shape[v]=dirs[j]-fixed[j]-(a if j<2 else b)
                shape[0]=36-sum(shape[1:])
                if shape[0]<0: continue
                if any(tuple(shape[m] for m in p)<tuple(shape) for p in sym): continue
                yield tuple(shape)
            return
        m=mixed[i]
        cost=[((m&12) if v&3 else (m&3)).bit_count() if m&v else 0 for v in bits]
        bound=min(x//c for x,c in zip(left,cost) if c)
        for k in range(bound+1):
            shape[m]=k
            yield from steps(i+1,[x-k*c for x,c in zip(left,cost)])
        shape[m]=0
    yield from steps(0,[budget]*4)
def overlap_cap(h1,h2,shape):
    cap=[]
    for i,v in enumerate(bits):
        other=bits[i^1]
        opposite_axis=12 if i<2 else 3
        match=h1 if i<2 else h2
        eta=sum(n*(m&opposite_axis).bit_count() for m,n in enumerate(shape) if m&v)
        both=sum(n for m,n in enumerate(shape) if (m&v and m&other))
        best=-1
        for bs in product(range(5),repeat=3-match):
            tau=both-sum(4-b for b in bs)
            if not 0<=tau<=3*match: continue
            root_min=h1+h2+eta+tau
            penalty=sum(6-b*(5-b)-b for b in bs)
            best=max(best,min(4,(12-penalty)//5)-root_min)
        cap.append(best)
    return tuple(cap)


def groups_usable(shape, cap):
    # Bound local neighbor counts even when their identities are forgotten.
    # Mixed shared directions consume pentagons at the corresponding square vertex.
    for m,n in enumerate(shape):
        if not n: continue
        partners=[t for t,k in enumerate(shape)
                  if k-(t==m)>0 and ((m|t)&3==3 or (m|t)&12==12)
                  and all(not (m&t&v) or cap[i]>0 for i,v in enumerate(bits))]
        if sum(shape[t]-(t==m) for t in partners)<5-m.bit_count():
            return False
        # At most cap[i] incident edges of the entire group can spend direction i,
        # or twice that for edges with both ends in this group.
        free=sum(shape[t]-(t==m) for t in partners if not t&m)
        if n*max(0,5-m.bit_count()-free)>2*sum(cap[i] for i,v in enumerate(bits) if m&v):
            return False
    return True


def filtered(h1,h2):
    for shape in profiles(h1,h2):
        cap=overlap_cap(h1,h2,shape)
        if min(cap)>=0 and groups_usable(shape,cap):
            yield shape

if __name__=='__main__':
    for h1 in range(4):
        for h2 in range(h1+1):
            if h1+h2<=4:
                print(h1,h2,len(list(filtered(h1,h2))),flush=True)
