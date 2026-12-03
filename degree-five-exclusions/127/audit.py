"""Integer checks using direct adjacency and BFS, with a fixed random seed."""
from collections import deque
from itertools import combinations
from random import Random

rng = Random(35127)

def layers(g, u):
    dist = {u: 0}
    q = deque([u])
    while q:
        v = q.popleft()
        for w in g[v] - dist.keys():
            dist[w] = dist[v] + 1
            q.append(w)
    return [{v for v in dist if dist[v] == i} for i in (1, 2)] + [
        {v for v in dist if dist[v] >= 3}]

def edges(g, s):
    return {(x, y) for x in s for y in g[x] & s if x < y}

def regular(n):
    # A circulant graph of degree four or five, mixed by degree-preserving switches.
    g = [{(i+d)%n for d in (-2,-1,1,2,n//2)} for i in range(n)]
    for _ in range(5*n):
        a,c = rng.sample(range(n), 2)
        b,d = rng.choice(sorted(g[a])), rng.choice(sorted(g[c]))
        if len({a,b,c,d}) != 4 or c in g[a] or d in g[b]:
            continue
        for x,y in ((a,b),(c,d)):
            g[x].remove(y)
            g[y].remove(x)
        for x,y in ((a,c),(b,d)):
            g[x].add(y)
            g[y].add(x)
    for a in rng.sample(range(n), rng.randrange(1,n//4+1)):
        bs = [b for b in sorted(g[a]) if len(g[b])==5]
        if len(g[a]) == 5 and bs:
            b = rng.choice(bs)
            g[a].remove(b)
            g[b].remove(a)
    return g

def root_check(g,u):
    v,z,out = layers(g,u)
    k = len(v)
    n = len(out)
    N = n+len(z)+k+1
    D = lambda s: sum(5-len(g[x]) for x in s)
    c = sum(len(g[i]&z) for i in v)
    B = c-len(z)
    I = len(edges(g,z))
    P = sum(len(g[x]&z) for x in out)
    inner = edges(g,out)
    M = len(inner)
    r = {p:len(g[p]&v) for p in z}
    a = {x:len(g[x]&z) for x in out}
    b = {x:len(g[x]&out) for x in out}
    Q = {x:sum(r[p]-1 for p in (g[x]&z)) for x in out}
    w = {x:a[x]+Q[x] for x in out}
    L = sum(6-2*(5-len(g[x]))-a[x]*b[x] for x in out)
    E = sum(w[x]+w[y]-k for x,y in inner)
    Qb = sum(Q[x]*b[x] for x in out)
    assert c == 4*k-D(v)-2*len(edges(g,v))
    assert B == sum(r[p]-1 for p in z)
    assert P == 4*c-5*B-2*I-D(z)
    assert 2*M == 5*n-D(out)-P
    assert k*M+E == 6*n-2*D(out)-L+Qb
    if k == 4:
        assert L+E == 212-4*N-12*(16-c)-14*B-4*I-2*D(z)+Qb
        assert L+E <= 212-4*N-12*(16-c)-2*B-4*I-2*D(z)
    else:
        assert 2*(L+E) == 738-13*N-33*(20-c)-38*B-10*I-5*D(z)+D(out)+2*Qb
        assert 2*E+33*(20-c)+20*B+10*I+5*D(z) <= 738-13*N+D(out)
    assert sum(Q.values()) <= 3*B and Qb-L <= 9*B
    delta = sum(a[x]-2 for x in out)
    assert delta == P-2*n
    # Signed degree imbalance between each complementary pair of ordinary masks.
    directions = {x:frozenset(i for p in g[x]&z for i in g[p]&v) for x in out}
    for typ in combinations(sorted(v),2):
        t = set(typ)
        s = {x for x in out if directions[x]==t}
        h = {x for x in out if directions[x]==v-t}
        rest = out-s-h
        assert (sum(b[x] for x in s)-sum(b[x] for x in h)
                == 2*(len(edges(g,s))-len(edges(g,h)))+
                sum(len(g[x]&rest) for x in s)-sum(len(g[x]&rest) for x in h))
    # Counts of three-step paths in both directions, even with overlaps of open neighborhoods.
    for x in out:
        assert sum(len(g[i]&g[x]) for i in v) == w[x]
        assert sum(len(g[y]&v) for y in g[x]) == w[x]
    return k

def main():
    counts = {4:0,5:0}
    for _ in range(420):
        g = regular(rng.choice(range(10,45,2)))
        for u in range(len(g)):
            k=root_check(g,u)
            counts[k]+=1
    print('BFS root identity checks', counts)

if __name__=='__main__':
    main()
