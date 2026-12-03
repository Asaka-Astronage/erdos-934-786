"""Local, finite integer checks from independently generated graph neighborhoods."""
from collections import Counter
from itertools import combinations,product
from random import Random
from audit import layers,edges

R=Random(127053)
D=range(4)
PAIRS=((0,1),(0,2),(0,3),(1,2),(1,3),(2,3))
def link(g,x,y):
    if x!=y:
        g[x].add(y)
        g[y].add(x)
def near(g,x,y):
    return x==y or x in g[y] or bool(g[x]&g[y])
def close_edges(g,e,f):
    return any(near(g,x,y) for x in e for y in f)
def small_frame():
    sizes=[R.randint(1,4) for i in D]
    groups=[]
    k=5
    for n in sizes:
        groups.append(set(range(k,k+n)))
        k+=n
    out=set(range(k,k+R.randint(5,17)))
    g=[set() for _ in range(k+len(out))]
    for i,zz in enumerate(groups):
        link(g,0,i+1)
        for z in zz:link(g,i+1,z)
    zz=set.union(*groups)
    for x in sorted(out):
        avail=[z for z in sorted(zz) if len(g[z])<5]
        for z in R.sample(avail,min(len(avail),R.randrange(1,5))):link(g,x,z)
    candidates=list(combinations(sorted(out),2))
    R.shuffle(candidates)
    for x,y in candidates:
        if max(len(g[x]),len(g[y]))<5 and R.randrange(3)==0:link(g,x,y)
    return g,groups,out
def path_tests():
    valid=0
    for _ in range(1100):
        g,groups,out=small_frame()
        mult={x:[len(g[x]&z) for z in groups] for x in out}
        for j in D:
            for z in groups[j]:
                for x in g[z]&out:
                    for i in D:
                        if i==j or mult[x][i]:continue
                        zs=g[z]&out
                        xs=g[x]&out
                        # Paths from either endpoint of zx to each member of Z_i.
                        via_z=sum(mult[y][i] for y in zs)
                        via_x=sum(mult[y][i] for y in xs)
                        exact=sum(len(g[p]&g[z])+len(g[p]&g[x]) for p in groups[i])
                        assert via_z+via_x==exact
                        if all(close_edges(g,(z,x),(i+1,p)) for p in groups[i]):
                            assert len(groups[i])<=via_x+via_z
                            valid+=1
        masks={x:{i for i in D if mult[x][i]} for x in out}
        E=edges(g,out)
        # Excess splits into repetitions, intersection, and uncovered directions.
        lhs=sum(sum(mult[x])+sum(mult[y])-4 for x,y in E)
        rhs=sum(len(g[x]&out)*(sum(mult[x])-len(masks[x])) for x in out)
        rhs+=sum(len(masks[x]&masks[y])-len(set(D)-masks[x]-masks[y]) for x,y in E)
        assert lhs==rhs
    return valid

def cross_tests():
    pairs=hits=cases=0
    for _ in range(200):
        g=[set() for _ in range(21)]
        for i in D:
            link(g,0,1+i)
            for z in range(5+4*i,9+4*i):link(g,i+1,z)
        t=[[0]*3 for z in range(16)]
        ed=[];ss=[];deg=[]
        for k in range(3):
            s=R.randint(2,6);d=R.randint(1,min(s,3))
            left=range(len(g),len(g)+s)
            right=list(range(len(g)+s,len(g)+2*s))
            g.extend(set() for j in range(2*s))
            R.shuffle(right)
            shift=R.sample(range(s),d)
            es=[]
            for j,x in enumerate(left):
                for off in shift:
                    y=right[(j+off)%s]
                    link(g,x,y);es.append((x,y))
            for group,dirs in ((left,PAIRS[k]),(right,PAIRS[5-k])):
                for x in group:
                    for i in dirs:
                        z=5+4*i+R.randrange(4);link(g,z,x);t[z-5][k]+=1
            # Same-side two-step walks, counted through internal neighbors and parents.
            for side in (left,right):
                for x in side:
                    through=sum(t[z-5][k]-1 for z in g[x] if 5<=z<21)
                    exact=sum(len(g[x]&g[y]) for y in side if x!=y)
                    assert exact==d*(d-1)+through
                    extra=sum(max(0,len(g[x]&g[y])-1) for y in side if x!=y)
                    assert extra>=exact-(s-1)
            ed.append(es);ss.append(s);deg.append(d)
        # Count actual edge pairs once, then separately count them with one mark per
        # possible witnessing child. Counts differ exactly by uncovered and extra hits.
        for k,h in combinations(range(3),2):
            direct=marks=0
            for e,f in product(ed[k],ed[h]):
                a=set.union(*(g[x] for x in e)) & set(range(5,21))
                b=set.union(*(g[x] for x in f)) & set(range(5,21))
                count=len(a&b)
                assert close_edges(g,e,f)==bool(count)
                direct+=bool(count);marks+=count
            assert len(ed[k])*len(ed[h])==ss[k]*ss[h]*deg[k]*deg[h]
            assert marks==deg[k]*deg[h]*sum(row[k]*row[h] for row in t)
            assert direct<=marks
            pairs+=len(ed[k])*len(ed[h]);hits+=direct;cases+=1
    return pairs,hits,cases

def population_tests():
    for _ in range(5000):
        # Independently choose two sets of degree-4 and degree-5 vertices and their
        # incident outer/parent edges. Only tested identities are imposed.
        g=[set() for j in range(5)]
        xs=[]
        for deg in [R.choice((4,5)) for j in range(R.randrange(1,31))]:
            x=len(g);g.append(set());xs.append(x)
            for z in R.sample(range(5),R.randint(1,min(deg,5))):link(g,x,z)
            for _ in range(deg-len(g[x])):
                y=len(g);g.append(set());link(g,x,y)
        hist=Counter((len(g[x]),len(g[x]&set(range(5)))) for x in xs)
        total=sum(len(g[z]&set(xs)) for z in range(5))
        g3=hist[5,3]
        assert g3==total-2*len(xs)+hist[4,1]-hist[4,3]-2*hist[4,4]+hist[5,1]-2*hist[5,4]-3*hist[5,5]
        loss=sum(6-2*(5-len(g[x]))-len(g[x]&set(range(5)))*(len(g[x])-len(g[x]&set(range(5)))) for x in xs)
        assert loss==hist[4,1]+hist[4,3]+4*hist[4,4]+2*(hist[5,1]+hist[5,4])+6*hist[5,5]
        ns=[R.randrange(10) for k in PAIRS]
        # Construct a four-color incidence graph with individual pair vertices.
        incidence=[set() for _ in D];j=0
        for (a,b),n in zip(PAIRS,ns):
            for x in range(j,j+n):incidence[a].add(x);incidence[b].add(x)
            j+=n
        for idx,(a,b) in enumerate(PAIRS):
            assert ns[5-idx]==ns[idx]+j-len(incidence[a])-len(incidence[b])

if __name__=='__main__':
    print('Child/outer edge comparison, covered directions:',path_tests())
    print('Different-group edge pairs, covered pairs, group pairs:',cross_tests())
    population_tests()
    print('Degree populations and signed opposite-group sizes: 5000')

def two_star_tests():
    tested=full=0
    for _ in range(600):
        k=R.randint(1,3)
        g=[set() for _ in range(10)]
        A=list(range(2,6));D2=list(range(6,10))
        for a,d in zip(A,D2):
            link(g,0,a);link(g,1,d)
        for a,d in zip(A[:k],D2[:k]):link(g,a,d)
        def new():
            g.append(set())
            return len(g)-1
        S=set();X=set();Y=set();XM=set()
        for a,d in product(A[k:],D2[k:]):
            if len(g[a])<5 and len(g[d])<5 and R.random()<0.85:
                z=new();S.add(z);link(g,z,a);link(g,z,d)
        for a in A:
            for _ in range(5-len(g[a])):
                x=new();X.add(x);link(g,a,x)
                if a in A[:k]:XM.add(x)
        for d in D2:
            for _ in range(5-len(g[d])):
                y=new();Y.add(y);link(g,d,y)
        O={new() for _ in range(R.randrange(3,13))}
        possible=list(product(X,Y))+list(product(O,S|X|Y))+list(combinations(sorted(O),2))
        R.shuffle(possible)
        for x,y in possible:
            if max(len(g[x]),len(g[y]))<5 and R.random()<0.75:link(g,x,y)
        assert len(XM)==3*k
        assert len(edges(g,layers(g,0)[1]))==len(edges(g,layers(g,1)[1]))==0
        assert sum(len(g[x]&set(D2)) for x in A)==k
        for d in D2[k:]:
            for z in S&g[d]:
                pathcount=0;covered=0
                for x in XM:
                    a,=g[x]&set(A)
                    assert not near(g,a,d) and not near(g,a,z)
                    assert g[x]&g[d]==g[x]&g[d]&Y
                    assert g[x]&g[z]==g[x]&g[z]&O
                    count=len(g[x]&g[d])+len(g[x]&g[z])
                    assert bool(count)==close_edges(g,(a,x),(d,z))
                    pathcount+=count;covered+=bool(count);tested+=1
                assert pathcount==sum(len(g[o]&XM) for o in O&g[z])+sum(len(g[y]&XM) for y in Y&g[d])
                if covered==len(XM):
                    assert pathcount>=3*k
                    full+=1
    return tested,full

if __name__=='__main__':
    print('Two-star comparisons, fully covered instances of (B4):',two_star_tests())
