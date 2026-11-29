"""Small exact checks. Run with the specified Python and -B, no third-party packages."""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt, log2
from pathlib import Path


def distances(adj, u):
    depth = {u: 0}
    count = Counter({u: 1})
    queue = deque([u])
    while queue:
        x = queue.popleft()
        for y in adj[x]:
            if y not in depth:
                depth[y] = depth[x] + 1
                queue.append(y)
            if depth[y] == depth[x] + 1:
                count[y] += count[x]
    return depth, count


def inspect_graph(adj, ts, padded=False):
    adj = {u: set(vs) for u, vs in adj.items() if vs}
    if not adj:
        return 0, 0
    edges = [(u, v) for u in adj for v in adj[u] if u < v]
    rows = {u: distances(adj, u) for u in adj}
    if len(next(iter(rows.values()))[0]) != len(adj):
        return 0, 0
    diam = max((min(rows[i][0][j] for i in e for j in f)
                for e, f in combinations(edges, 2)), default=0)
    accepted = roots = 0
    for t in ts:
        r = t - 1
        if diam > r:
            continue
        accepted += 1
        delta = max(2, max(map(len, adj.values())))
        for d in ([delta, delta + 1] if padded else [delta]):
            q, D = d - 1, d**r
            B = d * sum(q**j for j in range(r)) + F(3*d*q**r, 2)
            eta = F(3, 2) + F(3, d) - F(len(edges), d*D)
            total_surplus = 0
            reverse_lower = 0
            for u, (depth, count) in rows.items():
                roots += 1
                k = len(adj[u])
                c = F(k, d)
                K = 1/c + F(1, 2)
                lo = c*c/4
                alpha = 1 / (c*(1-c/2))
                outside = {x for x in adj if depth[x] > r}
                s, p, weight = {}, {}, {}
                L = 0
                for x in outside:
                    w = count[x] if depth[x] == t else 0
                    p[x] = F(len(adj[x]-outside), d)
                    s[x] = min(1, F(w, d))
                    assert 0 <= p[x] <= s[x] <= 1
                    z = s[x]
                    f = min(1, max(0, alpha*(z-lo)))
                    weight[x] = f
                    loss = (K-1)*z - (1-z)*f
                    parts = ((K-1)*z if z < lo else K*z-1 if z > c-lo
                             else alpha*(z-c/2)**2)
                    assert loss == parts and loss >= 0
                    L += loss + (z-p[x])*(1-f)
                for x, y in edges:
                    if x in outside and y in outside:
                        assert s[x]+s[y] >= c and weight[x]+weight[y] >= 1
                H = sum(depth[x] == depth[y] == r for x, y in edges)
                b = c*D-sum(s.values())
                inside_edges = sum(x not in outside and y not in outside for x, y in edges)
                assert len(edges) <= inside_edges + d*(K*sum(s.values())-L)
                assert b >= F(2*H, d)
                assert eta >= F(1, d)+(1-c)/2+b/(c*D)+L/D
                W = [sum(count[x] for x in adj if depth[x] == i) for i in range(t+1)]
                if r >= 2:
                    y = 1-F(q**r, D)
                    tree_sum = F(sum(q**j for j in range(r)), D)
                    finite_loss = (1+c/2)*y-c*tree_sum
                    surplus = c*q**r-sum(s.values())
                    deficit = F(3,2)-F(len(edges), d*D)
                    total_surplus += surplus
                    reverse_lower += r*q**(r-1)*(d-k)*(c-F(surplus,q**r))
                    assert finite_loss >= max(F(1,d), y/2)
                    assert deficit >= (1-c)/2 + finite_loss + surplus/(c*D) + L/D
                    xi = 1-F(sum(depth[x] == r for x in adj), D)
                    inner = F(sum(depth[x] < r for x in adj), D)
                    assert xi+inner <= 6*deficit
                tree_bound = B - (d-k)*(sum(q**j for j in range(r)) + F(q**r, 2))
                for i in range(1, r+1):
                    loss = q*W[i] - W[i+1]
                    assert loss >= 2*sum(depth[x] == depth[y] == i for x, y in edges)
                    tree_bound -= (K*q**(r-i) + sum(q**j for j in range(r-i)) - F(1, 2))*loss
                assert len(edges) <= tree_bound - d*L
            if r >= 2:
                assert total_surplus >= reverse_lower
    return accepted, roots


def check_all_five():
    pairs = list(combinations(range(5), 2))
    total_g = total_r = 0
    for mask in range(1 << len(pairs)):
        adj = {x: set() for x in range(5)}
        for j, (x, y) in enumerate(pairs):
            if mask & (1 << j):
                adj[x].add(y)
                adj[y].add(x)
        g, r = inspect_graph(adj, (2, 3, 4), padded=True)
        total_g += g
        total_r += r
    print("5 labelled vertices:", 1 << len(pairs), "masks;", total_g, "admissible (mask,t);", total_r, "root/bound tests")


def check_entropy_records():
    # The diamond has two different branching factors and allows paths to merge.
    diamond = {0: {1, 2, 3}, 1: {0, 2, 3}, 2: {0, 1}, 3: {0, 1}}
    cycle = {u: {(u-1) % 7, (u+1) % 7} for u in range(7)}
    for adj in (diamond, cycle):
        arcs = [(u, v) for u in adj for v in adj[u]]
        m = len(arcs) // 2
        expected_branch_entropy = sum(len(neighbors) * log2(len(neighbors)-1)
                                      for neighbors in adj.values()) / (2*m)
        for length in range(6):
            terminal = Counter()
            mutual = conditional = 0.0
            for start in arcs:
                paths = {start: F(1)}
                for _ in range(length):
                    paths = {path + (v,): mass / (len(adj[path[-1]])-1)
                             for path, mass in paths.items()
                             for v in adj[path[-1]] if v != path[-2]}
                edge_mass = Counter()
                for path, mass in paths.items():
                    edge_mass[tuple(sorted(path[-2:]))] += mass
                for edge, mass in edge_mass.items():
                    terminal[edge] += mass / (2*m)
                    mutual += float(mass) * log2(mass*m) / (2*m)
                for path, mass in paths.items():
                    given_end = mass / edge_mass[tuple(sorted(path[-2:]))]
                    conditional -= float(mass) * log2(given_end) / (2*m)
            assert len(terminal) == m and set(terminal.values()) == {F(1,m)}
            assert abs(length*expected_branch_entropy-conditional+mutual-log2(m)) < 1e-11
            if adj is cycle:
                assert conditional == 0 and abs(mutual-log2(m)) < 1e-11
            if adj is diamond and length == 5:
                assert conditional > 0 and mutual > 0
    print("entropy chain rule: diamond and 7-cycle, six lengths, uniform terminal edges exactly")


def check_equality_graph():
    vertices = list(combinations(range(7), 3))
    adj = {u: {v for v in vertices if set(u).isdisjoint(v)} for u in vertices}
    assert inspect_graph(adj, [3]) == (1, 35)
    rows = {u: distances(adj, u)[0] for u in adj}
    for u in adj:
        U = [x for x in adj if rows[u][x] > 2]
        sig = {x: frozenset(i for i in adj[u] if rows[i][x] == 2) for x in U}
        counts = Counter(sig.values())
        assert len(U) == 18 and sorted(counts.values()) == [3]*6
        assert all(len(s) == 2 for s in counts)
        for i, j in combinations(adj[u], 2):
            assert sum({i, j} <= s for s in sig.values()) == 3
        for x in U:
            assert len(adj[x].intersection(U)) == 2
            assert all(sig[y] == adj[u]-sig[x] for y in adj[x].intersection(U))
    print("O4:", len(adj), "vertices, 70 edges; all 35 roots: 18 outside, 3 per direction pair, 6 per opposite pair")


def check_root_only():
    # Each branch joins one of two 49-sets through seven consecutive seven-sets.
    adj = {x: set() for x in range(163)}
    def add(x, y):
        adj[x].add(y)
        adj[y].add(x)
    for i in range(8):
        add(0, i+1)
        first = 65 if i < 4 else 114
        for j in range(7):
            leaf = 9+7*i+j
            add(i+1, leaf)
            for k in range(7):
                add(leaf, first+7*j+k)
    for j in range(49):
        for k in range(4):
            add(65+j, 114+(j+k)%49)
    assert set(map(len, adj.values())) == {8}
    edges = [(x, y) for x in adj for y in adj[x] if x < y]
    assert len(edges) == 652
    rows = {u: distances(adj,u)[0] for u in adj}
    assert all(min(rows[u][x] for u in (0,i) for x in e) <= 2
               for i in adj[0] for e in edges)
    e, f = (65,114), (86,135)
    four = [rows[x][y] for x in e for y in f]
    assert four == [4,5,5,4]
    print("root-only control: 163 vertices, 652 edges; witness distances", four)


def check_matrix():
    n = 4
    pairs = list(combinations(range(n), 2)) + [(i, i) for i in range(n)]
    valid = 0
    for mask in range(1 << len(pairs)):
        a = [[0]*n for _ in range(n)]
        for k, (i, j) in enumerate(pairs):
            a[i][j] = a[j][i] = (mask >> k) & 1
        if min(map(sum, a))*16 < 5*n:
            continue
        valid += 1
        for r in (1, 2, 3):
            rho = F(-1, 2)**r
            target = ((1-rho)/9, (1+2*rho)/9)
            err = sum(abs(F(sum(x*y for x, y in zip(a[i], a[j])), n)-target[a[i][j]])
                      for i, j in product(range(n), repeat=2))/n**2
            assert err >= abs(target[1]-target[0])**4/10**8
    print("symmetric 4x4:", valid, "eligible matrices; old rank inequality at r=1,2,3")


def check_path_identities():
    # A nonregular graph and two even/odd path lengths, with holding probability.
    adj = [{1,4,5}, {0,2}, {1,3}, {2,4}, {0,3}, {0}]
    n, d = len(adj), 4
    ds = [distances(adj,u)[0] for u in range(n)]
    P = [[F(1,d) if y in adj[x] else (1-F(len(adj[x]),d) if x == y else 0)
          for y in range(n)] for x in range(n)]
    def multiply(A, B):
        return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
    for r in (1,2,3):
        M = [[int(ds[x][y] <= r) for y in range(n)] for x in range(n)]
        T = multiply(M,P)
        R = [[int(x == y) for y in range(n)] for x in range(n)]
        for _ in range(r-1):
            R = multiply(R,P)
        Z, P2 = multiply(T,R), multiply(P,P)
        Pr1 = multiply(P2,R)
        left = sum(P2[x][y]*(Z[x][y]-F(1,2))**2 for x,y in product(range(n),repeat=2))
        right = sum(Pr1[x][y]*(T[x][y]-F(1,2))**2 for x,y in product(range(n),repeat=2))
        assert left <= right
        for u in range(n):
            U = [x for x in range(n) if not M[u][x]]
            def sign(i,x):
                return 2*M[i][x]-1
            def corr(x,y):
                return sum(P[u][i]*sign(i,x)*sign(i,y) for i in range(n))
            gram1 = sum(corr(x,y)**2 for x,y in product(U,repeat=2))/n**2
            gram2 = sum(P[u][i]*P[u][j]*(F(sum(sign(i,x)*sign(j,x) for x in U),n))**2
                        for i,j in product(range(n),repeat=2))
            assert gram1 == gram2
            rates = {x:sum(P[x][y] for y in U) for x in U}
            mass = sum(rates.values())
            if not mass:
                continue
            ordinary = changed = 0
            for path in product(U,repeat=r+1):
                trans, internal, weight = F(1,n), rates[path[0]]/mass, mass/n
                if not internal:
                    continue
                for j,(x,y) in enumerate(zip(path,path[1:])):
                    if not P[x][y]:
                        trans = internal = 0
                        break
                    trans *= P[x][y]
                    internal *= P[x][y]/rates[x]
                    if j:
                        weight *= rates[x]
                assert trans == internal*weight
                ordinary += trans*corr(path[0],path[-1])**2
                changed += internal*weight*corr(path[0],path[-1])**2
            assert ordinary == changed
    print("path identities: two-step Jensen, direction Gram, and change of measure at r=1,2,3")

def upper_sqrt(x):
    scale = 10**6
    return F(1 + isqrt(x.numerator * scale**2 // x.denominator), scale)


def check_gamma_intervals():
    # Each interval bounds the same upper/lower expectations, in units of eta.
    for r, k in ((2,57), (3,53), (4,49), (6,43), (8,39), (12,34), (16,33), (30,32)):
        v = F(1, 2**r*k)
        gaps = []
        for j in range(32):
            lo, hi = F(j,32), F(j+1,32)
            std = (F("1.34")*upper_sqrt(F(".622")+F("1.428")*hi)
                   + F("1.06")*upper_sqrt(1-lo) + F("11.41")*upper_sqrt(v))
            upper = F("3.022")*std**2+F("1.21")+F("4.79")*hi
            lower = k*F(".658")*(1-F("10.16")*r*v*(1-lo)
                                 -F("2.08")*(r-1)*upper_sqrt(v*(F(".012")+F(".538")*hi)))
            gaps.append(lower-upper)
        gap = min(gaps)
        assert gap > 0
        print("refined gamma certificate: r,k =", r, k, "minimum gap x 1000, floored =", int(1000*gap))


def check_provided_graphs():
    base = Path(__file__).resolve().parent
    for name, size in (("graph107.txt", 43), ("graph192_d6.txt", 64)):
        adj = {i: set() for i in range(size)}
        for line in (base / name).read_text().splitlines():
            if line and not line.startswith("#"):
                x, y = map(int, line.split())
                adj[x].add(y)
                adj[y].add(x)
        result = inspect_graph(adj, [3], padded=True)
        assert result == (1, 2*size)
        print(name, "root/bound tests", result[1])


def check_direction_counts():
    # A degree-preserving switch in the incidence graph of PG(2,3).
    # It has actual last-layer horizontal edges and different rerooted distances.
    points = [v for v in product(range(3), repeat=3) if next((j for j in v if j), 0) == 1]
    n = 2*len(points)
    adj = [set() for _ in range(n)]
    def change(x, y, add):
        for a, b in ((x,y), (y,x)):
            if add:
                adj[a].add(b)
            else:
                adj[a].remove(b)
    for i, v in enumerate(points):
        for j, w in enumerate(points, len(points)):
            if sum(x*y for x,y in zip(v,w)) % 3 == 0:
                change(i,j,True)
    line = len(points)
    p, pp = sorted(adj[line])[:2]
    lp = min(adj[pp]-{line})
    change(p,line,False)
    change(pp,lp,False)
    change(p,pp,True)
    change(line,lp,True)
    assert all(len(v) == 4 for v in adj)
    ds, counts = zip(*(distances(adj, u) for u in range(n)))
    assert all(counts[u][v] == 1 for u in range(n) for v in ds[u] if ds[u][v] <= 2)
    sphere = [{v for v in ds[u] if ds[u][v] == 2} for u in range(n)]
    outer = [{v for v in ds[u] if ds[u][v] > 2} for u in range(n)]
    assert all(len(v) == 12 for v in sphere)
    horiz = [sum(len(adj[z] & sphere[u]) for z in sphere[u])//2 for u in range(n)]
    good = bad = counted = rerooted = 0
    for u in range(n):
        pairs = Counter()
        for x in outer[u]:
            direction = {i for i in adj[u] if ds[i][x] == 2}
            assert len(direction) == len(adj[x] & sphere[u])
            pairs.update((i,j) for i in direction for j in direction if i != j)
            rerooted += len(direction)*abs(len(direction)-2)
        hstar = short = 0
        for i in adj[u]:
            last = adj[i] & sphere[u]
            assert len(last) == 3
            for j in adj[u]-{i}:
                accum = 0
                for z in last:
                    contribution = len(adj[z] & outer[u] & sphere[j])
                    accum += contribution
                    if ds[j][z] == 3:
                        parent_count = len(adj[z] & sphere[j])
                        h = len(adj[z] & sphere[u] & sphere[j])
                        assert contribution == parent_count - 1 - h
                        counted += abs(parent_count-2)
                        hstar += h
                        good += 1
                    else:
                        assert ds[j][z] == 2 and contribution <= horiz[j]
                        short += 1
                        bad += 1
                assert accum == pairs[i,j]
        assert short <= 2*horiz[u] and hstar <= horiz[u]*(horiz[u]+1)
    assert good and bad and counted == rerooted
    print("switched plane:", n, "roots;", good, "long and", bad,
          "short triples; rerooted absolute-deviation sum", counted)


def check_small_types():
    bounds = []
    for s in range(1,14):
        bounds.append(max(min(p*(s-p), comb(p,2)+s-p, (comb(p,2)+3*(s-p))//2)
                          for p in range(s//2+1)))
    assert bounds == [0,1,2,3,4,6,7,9,10,12,14,16,18]
    assert max(F(2*m,s) for s,m in enumerate(bounds,1)) == F(36,13)
    assert 3-F(11,49) > F(36,13) and 3-F(15,49) > F(32,12)
    assert F(14,5)-F(570,1457) > 0 and F(1,5)-F(228,1457) > 0
    print("bipartite size certificate:", bounds)


def finite_certificate(d, r, edge_gap):
    # edge_gap = B_t - candidate m. Bounds hold for all m >= candidate.
    a, q = F(d,2), d-1
    e, R = d%2, d*d//4
    K = F(3,2)-F(e,d*d+1)
    slack = edge_gap - F(e*d*q**r, d*d+1)
    if slack < 0:
        return True
    early = 2*K*q+1
    tied = slack == early
    if slack > early or (tied and not (e and r == 3)):
        return False
    kappa = 2*F(edge_gap,d)
    budget = (a*a+F(e,4))*kappa-F(e*q**r,2)
    M = int(slack/(2*K))
    C = d*d-R-(a+F(1,4))*(d-2)
    # At r=3 even the tied case has no four-cycles.
    if C > 0 and r == 3:
        M = min(M, int((budget+((d-3)*slack/K+M*M)/4)/C))
    while C-F(d-2,4)*M > 0:
        tighter = int(budget/(C-F(d-2,4)*M))
        if tighter >= M:
            break
        M = tighter
    V = budget+max(R-2*d,0)*M
    H = min(int(slack/(2*K-1)), int(V/d))
    misses = (M+1)*M+2*(M+1)*H+d*M
    good = d*(F(e*q**r,2)+(1-F(e,2))*V+(d-2)*M+M*(a+M))
    short = (a+1)*(M+1)*M
    horizontal = min(2*d*(M+1)*H, 2*(M+1)**2*H*max(0,H-a+1))
    upper = 2*q**(r-1)+F(M,q)+2*M+8*(q*misses+good+short+horizontal)/d**2
    Nmin = 2*q**r-kappa
    if Nmin <= 0:
        return False
    w = a-(a*kappa+2*V)/Nmin-F(comb(M+1,2),r)
    ordinary_ok = w >= 2 and 2*sum((w-1)**i for i in range(r+1)) > upper
    if not tied:
        return ordinary_ok
    exceptional_upper = 2*q*q + 8*(2*q*q + d*(F(q**3,2)+V/2+(d-2)*M)
                                     + 2*q*(a+1))/d**2
    exceptional_w = a-F(1,2)-F(comb(M+1,2),3)
    return (ordinary_ok and exceptional_w >= 2
            and 2*sum((exceptional_w-1)**i for i in range(4)) > exceptional_upper)


def check_refined_coefficients():
    for r, denominator, first in ((2, 228, 456), (3, 424, 1483)):
        for d in (2, first-1, first, first+1, 2048):
            q = d-1
            baseline = d*sum(q**i for i in range(r)) + F(3*d*q**r, 2)
            improved = (F(3,2)-F(1,denominator))*d**(r+1)
            if r == 2:
                numerator = d*(d-456)+342
            else:
                numerator = d**2*(d-1484)+1484*d-212
            assert baseline-improved == F(d*numerator,denominator)
            assert (improved < baseline) == (d >= first)
    x = F(1,192)
    assert (1-2*x)**2-x > F(".97")
    assert (F(".5")+2*F(".97"))*F(".410") >= 1
    assert 1/(1-x) <= F("1.006")
    assert 2/(1-x) <= F("1.02")*(2-F("1.5")*x)
    assert 1/(1-1/F(4*192-2)) <= F("1.003")
    assert F("1.003")+F(".499")*F(".410") <= F("1.21")
    assert 3+4*x/(1-2*x) <= F("3.022") and 1/(3-2*x) <= F(".335")
    assert 4/(1-2*x) <= F("4.05")
    assert 3+4*x/(1-2*x)-(1-6*x) <= F("2.06")
    assert 1-(2+F("1.006")*x)/(3-2*x) >= F(".329")
    assert F("1.02")+F(".496")*F(".410") < F("1.23")
    assert 11*x*F(".410")/2 <= F(".012")
    assert 2*(1+F("1.006")*x)*F(".335") <= F(".674")
    assert F(".674")*4*F(".335")*F("1.23") <= F("1.06")**2
    assert F(".335")*(F("4.05")+30) < F("11.41")
    assert F(".410")+(F("2.06")*F(".410")+F("1.23"))/(1-4*x) < F("2.54")
    assert 2*F("2.06")/(1-4*x)**2 < F("2.08")**2
    for O, needed in ((0,30),(2,30),(4,29),(6,28)):
        lower = 30-F(34*(3+2*O),249)
        assert -((-lower.numerator)//lower.denominator) == needed
    assert 1142%7 and 1142//2 == 571
    assert all((v**4+4*v**3-18*v**2-56*v+32)%3 for v in range(3))
    print("refined moment constants and the d=6,8 fourth-diameter endpoint checks passed")


def check_girth_seven_matrix():
    # The points and isotropic projective lines of the four-dimensional
    # symplectic space over F_3. The graph properties below are checked by BFS.
    points = [v for v in product(range(3), repeat=4) if next((i for i in v if i), 0) == 1]
    ids = {p:i for i,p in enumerate(points)}
    def representative(v):
        first = next(i for i in v if i)
        return tuple((first*i)%3 for i in v)
    lines = set()
    for p,q in combinations(points,2):
        if (p[0]*q[2]+p[1]*q[3]-p[2]*q[0]-p[3]*q[1])%3:
            continue
        pts = {ids[p], ids[q]}
        for c in (1,2):
            pts.add(ids[representative(tuple((x+c*y)%3 for x,y in zip(p,q)))])
        lines.add(tuple(sorted(pts)))
    assert len(points) == len(lines) == 40
    adj = [set() for _ in range(80)]
    for j,pts in enumerate(sorted(lines),40):
        for i in pts:
            adj[i].add(j)
            adj[j].add(i)
    p,pp = sorted(adj[40])[:2]
    lp = min(adj[pp]-{40})
    for x,y in ((p,40),(pp,lp)):
        adj[x].remove(y)
        adj[y].remove(x)
    for x,y in ((p,pp),(40,lp)):
        adj[x].add(y)
        adj[y].add(x)
    assert all(len(row)==4 for row in adj)
    defect = []
    horizontal = 0
    for u in range(80):
        depth, routes = distances(adj,u)
        assert len(depth)==80 and all(routes[x]==1 for x in depth if depth[x]<=3)
        assert not any(depth[x]==depth[y]<3 for x in depth for y in adj[x])
        layers = [[int(x==u) for x in range(80)], [int(x in adj[u]) for x in range(80)]]
        for steps in (2,3,4):
            layers.append([sum(layers[-1][y] for y in adj[x])
                           -(4 if steps==2 else 3)*layers[-2][x] for x in range(80)])
        actual = [layers[4][x]+2*sum(row[x] for row in layers[:4])-2 for x in range(80)]
        expected = [0 if depth[x]<3 else sum(depth[y]==3 for y in adj[x])
                    -(2 if depth[x]>3 else 0) for x in range(80)]
        assert actual == expected
        horizontal += sum(expected[x] for x in range(80) if depth[x]==3)
        defect.append(actual)
    assert horizontal > 0
    assert all(sum(defect[v][y] for v in adj[x])==sum(defect[x][v] for v in adj[y])
               for x,y in product(range(80),repeat=2))
    assert all(k**3-8*k+4 for k in (-4,-2,-1,1,2,4))
    print("switched symplectic incidence graph: 80 roots, exact fourth-degree matrix and commutation;",
          horizontal, "oriented horizontal incidences")


def check_tied_root():
    # A cubic one-root example at the exact exceptional budget of Section 8.2.
    adj = [set() for _ in range(32)]
    def link(x,y):
        adj[x].add(y)
        adj[y].add(x)
    last = [[],[],[]]
    leaf = 10
    for i in range(3):
        link(0,1+i)
        for k in range(2):
            z = 4+2*i+k
            link(1+i,z)
            for _ in range(1 if z in (4,6) else 2):
                link(z,leaf)
                last[i].append(leaf)
                leaf += 1
    link(4,6)
    assert leaf == 20
    demand = [[],[],[]]
    for index in range(4):
        direction = index//2
        center = 20+3*index
        demand[direction].append(center)
        for j in (1,2):
            link(center,center+j)
            for i in range(3):
                if i != direction:
                    demand[i].append(center+j)
    for slots,targets in zip(last,demand):
        assert len(targets) == 2*len(slots)
        for j,x in enumerate(targets):
            link(slots[j//2],x)
    assert all(len(v)==3 for v in adj)
    rows = [distances(adj,x) for x in range(32)]
    depth,count = rows[0]
    W = [sum(count[x] for x in depth if depth[x]==i) for i in range(1,5)]
    assert W==[3,6,10,20]
    assert [2*x-y for x,y in zip(W,W[1:])]==[0,2,0]
    assert [sum(depth[x]==depth[y]==i for x in depth for y in adj[x])//2
            for i in (1,2,3)]==[0,1,0]
    edges = [(x,y) for x in range(32) for y in adj[x] if x<y]
    assert len(edges)==48
    assert all(min(rows[z][0][y] for z in (0,i) for y in edge)<=3
               for i in adj[0] for edge in edges)
    witness = next((e,f) for e,f in combinations(edges,2)
                   if min(rows[x][0][y] for x in e for y in f)>3)
    assert all(count[x] in (1,2) and count[x]==sum(depth[y]==3 for y in adj[x])
               for x in depth if depth[x]==4)
    print("cubic one-root equality: 32 vertices, 48 edges, W =", W, "global obstruction =", witness)


def check_finite_ranges():
    rows = (
        (2,0,26,F(1)), (2,0,40,F(3,2)), (2,0,68,F(2)), (2,0,88,F(5,2)),
        (2,1,35,F(2)), (2,1,63,F(3)),
        (3,0,16,F(1)), (3,0,20,F(3,2)), (3,0,30,F(2)), (3,0,36,F(5,2)),
        (3,1,39,F(-1)), (3,1,61,F(0)),
    )
    for r, odd, first, coeff in rows:
        for d in range(first,2048,2):
            gap = d*(d+coeff) if odd and r == 3 else d*coeff
            assert finite_certificate(d,r,gap), (d,r,gap)
            target = gap+(d if odd else F(d,2))
            assert sum((d-1)**i for i in range(r))+F((d-1)**r,2) >= target
        print("refined finite certificate: r,odd,first =", r, odd, first,
              "cases =", len(range(first,2048,2)))


def check_numbers():
    e = F(1, 10**8)
    assert (1-110*F(1, 10000))/(3+12*e) >= F(5,16)
    assert F(1,2) - F(128,63)/8 > F(1,5)
    assert F(49,2304) - F(12,1200) >= F(1,100)
    assert 49*36*10000 < 10**8
    assert 4*10**20*3**8 < 10**25
    # Endpoint bounds in the main proof, tested with exact rational arithmetic.
    eta = F(1,640)
    n_min, n_max = 3-2*eta, 3+4*eta/(1-2*eta)
    assert n_max < F(301,100) and 1/n_min < F(334,1000)
    assert F(1,3)-(1-6*eta)/n_max <= F(5,2)*eta
    assert (1+2*eta)/n_min-F(1,3) <= F(5,2)*eta
    assert (1-4*eta)/n_max >= F(33,100)
    assert 3+8*eta < F(302,100)
    assert F(169,100)**2 >= F(57,100)+F(302,400)+F(6,4)
    assert F(166,100)**2 > F(675,1000)*4*F(302,100)*F(334,1000)
    assert F(27,2)/25 + 4*F(334,1000)*(F(169,100)+F(6,25)) + F(166,100) < F(48,10)
    assert F(301,100)*F(48,10)**2+6 < 76
    assert F(66,100)*(1-F(20,160)-F(13,100)) > F(76,160)
    assert F(66,100)*(1-F(10,128)-F(11,100)) > F(65,128)
    for c in map(lambda i: F(i,8), range(1,9)):
        K, lo = 1/c+F(1,2), c*c/4
        alpha = 1/(c*(1-c/2))
        for s0 in sorted({lo,c-lo,c/2} | {F(i,40) for i in range(41)}):
            f = min(1,max(0,alpha*(s0-lo)))
            for j in range(13):
                p0 = s0*F(j,12)
                loss = K*s0-p0-(1-p0)*f
                assert s0-p0 <= 6*loss
                assert 2*p0*(p0-c/2)**2 <= loss
    for d in range(2,129):
        a = F(d,2)
        R = d*d//4
        coeff = F(R,d*d-2*R)
        def cut(w):
            return min(F(1),coeff*F(w,d-w)) if w < d else F(1)
        for w in range(d+1):
            assert cut(w)+cut(d-w) >= 1
            assert w+(d-w)*cut(w) <= (1+coeff)*w
            assert (d+w)**2//4 <= R+(a+F(1,4))*w+F(w*w,4)
    for d in range(128,800):
        a, q = F(d,2), d-1
        assert 4*a*a+1 < 14*F(3,10)*a*a
        assert 5*(a*a-5*a)>4*a*a+1
        assert 4*d*d+2+32*d+F(q*q,2) <= 5*q*q
        assert (a+1)*(20+50*d) <= d*q*q
        assert 65*d*d < d*q*q
    print("finite local weights and rounding: d=2..128; cutoff arithmetic: d=128..799")
    for d in (159,160,161,319,320,321):
        a = F(d,2)
        for r in (2,3):
            if d >= (160 if r == 2 else 320):
                assert 2*(a-10)**r > 53*(d-1)**(r-1)
    print("constant checks: gamma=2^(-r)/160 (and /128 for r>=4); finite cutoffs at d=160,320")
    for d in (4, 6, 8, 10, 12):
        a, q = d//2, d-1
        for t in (3, 4):
            r = t-1
            moore = sum((a-1)**j for j in range(r+1))
            B = d*sum(q**j for j in range(r)) + 3*a*q**r
            n = 2*B//d
            numerator = n*q**r*a*(a-1)
            print("d,t,B,Moore,q^(r-1),cycle remainder:", d,t,B,moore,q**(r-1),numerator%(2*t))


if __name__ == "__main__":
    check_all_five()
    check_entropy_records()
    check_equality_graph()
    check_root_only()
    check_matrix()
    check_path_identities()
    check_numbers()
    check_gamma_intervals()
    check_small_types()
    check_direction_counts()
    check_provided_graphs()
    check_finite_ranges()
    check_refined_coefficients()
    check_girth_seven_matrix()
    check_tied_root()
