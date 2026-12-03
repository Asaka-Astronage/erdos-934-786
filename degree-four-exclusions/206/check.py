"""Integer checks for PROOF.md. Run with python3 check.py (standard library)."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product

DIRS = range(4)
FULL = 15
# Representatives of the three unordered complementary pairs of two-subsets.
PAIRS = (3, 5, 9)


def has(mask, i):
    return (mask >> i) & 1


@dataclass(frozen=True)
class Special:
    mask: int
    extra: int       # Q
    repeat: int      # repeated direction, or -1

    @property
    def w(self):
        return self.mask.bit_count() + (self.repeat >= 0)

    @property
    def a(self):
        return self.w - self.extra


@dataclass(frozen=True)
class Profile:
    cycles: tuple      # direction pair of each six-cycle through the root
    duplicates: tuple  # number of repeated endpoints in each direction
    specials: tuple
    singles: tuple     # normal vertices with one direction, by direction
    triples: tuple     # normal vertices with three directions, by missing direction
    fours: int         # normal four-direction vertices

    @property
    def k(self):
        return len(self.cycles)

    def side(self, i):
        e = sum(has(c, i) for c in self.cycles)
        missing = [x.a for x in self.specials if not has(x.mask, i)]
        one = sum(self.singles) - self.singles[i] + missing.count(1)
        three = self.triples[i] + missing.count(3)
        return self.k, e + self.duplicates[i], e, one, three


def special_lists(k, duplicates, allow_full_internal=False, spent=0, cyclic_directions=0):
    extras = 2*k - spent
    repeats = [i for i in DIRS for _ in range(duplicates[i])]
    # Choose which repeated endpoints also have Q=1.
    for size in range(min(extras, len(repeats)) + 1):
        for both in sorted(set(combinations(repeats, size))):
            other = repeats.copy()
            for i in both:
                other.remove(i)
            tags = [(1, i) for i in both] + [(1, -1)] * (extras - size)
            tags += [(0, i) for i in other]
            groups = list(dict.fromkeys(tags))
            choices = []
            for q, i in groups:
                masks = []
                for mask in range(1, FULL + 1):
                    x = Special(mask, q, i)
                    if q and mask & 3 != 3:
                        continue
                    if i >= 0 and not has(mask, i):
                        continue
                    if (1 <= x.a <= 4 and (x.a < 4 or (FULL ^ mask) & ~cyclic_directions == 0)
                            and (mask != FULL or x.a == 4 or allow_full_internal)):
                        masks.append(mask)
                choices.append(combinations_with_replacement(masks, tags.count((q, i))))
            for masks_by_tag in product(*choices):
                yield tuple(Special(m, q, i) for (q, i), masks in
                            zip(groups, masks_by_tag) for m in masks)


def completions(k, duplicates, specials, overlap=(0,)*16, horizontal=0,
                spent=0, horizontal_in_direction=(0,)*4, base_size=50, cycles=None):
    cycles = (3,)*k if cycles is None else cycles
    degree = [-g for g in overlap]
    for x in specials:
        degree[x.mask] += 4 - x.a
    if degree[FULL] != 0:
        return
    difference = [degree[FULL ^ p] - degree[p] for p in PAIRS]
    if any(d % 2 for d in difference):
        return
    difference = [d // 2 for d in difference]
    delta = [degree[1 << i] - degree[FULL ^ (1 << i)] for i in DIRS]
    n = base_size + k
    # Twice the sum of normal singles and normal fours.
    twice = 108 - 2*base_size - 4*k - 2*horizontal - spent - sum(duplicates) - sum(delta)
    twice -= sum(x.mask.bit_count() - 2 for x in specials)
    if twice < 0 or twice % 2:
        return
    for total_singles in range(twice // 2 + 1):
        fours = twice // 2 - total_singles
        singles, triples = [], []
        for i in DIRS:
            e = sum(has(c, i) for c in cycles)
            target = 27 - e - horizontal_in_direction[i] - duplicates[i]
            special_appear = sum(has(x.mask, i) for x in specials)
            imbalance = sum(d if has(p, i) else -d for p, d in zip(PAIRS, difference))
            numerator = (2*special_appear + n - len(specials) + 2*total_singles
                         + sum(delta) + fours + imbalance - 2*delta[i] - 2*target)
            if numerator < 0 or numerator % 4:
                break
            r = numerator // 4
            t = 3*r + delta[i]
            if t < 0 or 3*r + degree[1 << i] < 0:
                break
            singles.append(r)
            triples.append(t)
        if len(singles) != 4 or sum(singles) != total_singles:
            continue
        two = n - len(specials) - total_singles - sum(triples) - fours
        # Both sides need nonnegative degrees after removing the overlap edges.
        lower = [max(0, -d, (1-degree[FULL ^ p])//2, (1-degree[p])//2 - d)
                 for p, d in zip(PAIRS, difference)]
        minimum_two = sum(2*v+d for v, d in zip(lower, difference))
        if two < minimum_two or (two - minimum_two) % 2:
            continue
        # Cross-check the closed formulas against a nonnegative solution of
        # the original 15 class equations. Any spare complementary pairs work.
        normal = [0] * 16
        for i in DIRS:
            normal[1 << i] = singles[i]
            normal[FULL ^ (1 << i)] = triples[i]
        normal[FULL] = fours
        for p, d, v in zip(PAIRS, difference, lower):
            normal[p], normal[FULL ^ p] = v+d, v
        normal[3] += (two - minimum_two) // 2
        normal[12] += (two - minimum_two) // 2
        assert sum(normal) + len(specials) == n
        for p in range(1, FULL):
            c = FULL ^ p
            assert (4-p.bit_count())*normal[p]+degree[p] == (4-c.bit_count())*normal[c]+degree[c]
        for i in DIRS:
            appearances = sum(has(m, i)*v for m, v in enumerate(normal))
            appearances += sum(has(x.mask, i) for x in specials)
            assert appearances == 27 - sum(has(c, i) for c in cycles) - horizontal_in_direction[i] - duplicates[i]
        yield Profile(cycles, duplicates, specials, tuple(singles), tuple(triples), fours)


def all_profiles():
    for k in (0, 1):
        if k == 0:
            vectors = combinations_with_replacement(range(3), 4)
        else:
            pairs = list(combinations_with_replacement(range(2), 2))
            vectors = (a+b for a in pairs for b in pairs)
        for duplicates in vectors:
            for specials in special_lists(k, duplicates):
                yield from completions(k, duplicates, specials)
    for cycles in ((3, 3), (3, 5), (3, 12)):
        specials = tuple(Special(c, 1, -1) for c in cycles for _ in range(2))
        yield Profile(cycles, (0,)*4, specials, (0,)*4, (0,)*4, 0)


def side_allowed(p, i, other_side):
    # A repeated direction on the extraordinary parent's cycle forces
    # a shared two-edge path between six-cycles at the neighbor.
    if p.k == 1 and i < 2 and any(x.extra and x.repeat == i for x in p.specials):
        return any(sum(has(c, j) for c in other_side.cycles) == 2 for j in DIRS)
    return True


def partner_options(profiles, ports):
    labels = {a: profiles[a[0]].side(a[1]) for a in ports}
    table = {}
    for a in ports:
        k, l, e, low, high = labels[a]
        table[a] = {b for b in ports if labels[b] == (l, k, e, high, low)
                    and side_allowed(profiles[a[0]], a[1], profiles[b[0]])
                    and side_allowed(profiles[b[0]], b[1], profiles[a[0]])}
    return table


def outside(c):
    return [i for i in DIRS if not has(c, i)]


def extra_orders(p, c):
    extra = tuple(x for x in p.specials if x.extra)
    if p.k == 1:
        return set(permutations(extra))
    remaining = list(p.cycles)
    remaining.remove(c)
    other = remaining[0]
    return {(extra[i], extra[j]) for i, j in permutations(range(4), 2)
            if extra[i].mask & c == c and extra[j].mask & c == c
            and all(extra[k].mask & other == other for k in DIRS if k not in (i,j))}


def antipodal_options(profiles):
    states = [(a, c) for a, p in enumerate(profiles) for c in set(p.cycles)]
    for a, c in states:
        for b, d in states:
            for from_a, from_b in product(extra_orders(profiles[a], c), extra_orders(profiles[b], d)):
                # Entries count paths of length three between outside neighbors.
                vi, xj = outside(c), outside(d)
                if any(has(from_a[j].mask, v)+(from_a[j].repeat == v)
                       != has(from_b[i].mask, x)+(from_b[i].repeat == x)
                       for i, v in enumerate(vi) for j, x in enumerate(xj)):
                    continue
                required = tuple(((a, v), c, (ex.w, int(ex.repeat >= 0)))
                                 for v, ex in zip(vi, from_b))
                required += tuple(((b, x), d, (ex.w, int(ex.repeat >= 0)))
                                  for x, ex in zip(xj, from_a))
                yield (a, c), (b, d), required


def reduce_profiles(profiles, ports=None, edges=None):
    if ports is None:
        ports = [(a, i) for a in range(len(profiles)) for i in DIRS]
    if edges is None:
        edges = partner_options(profiles, ports)
    variants = list(antipodal_options(profiles))
    recorded = {(a, i): {(x.w, x.extra) for x in profiles[a].specials if x.repeat == i}
                for a, i in ports}
    alive = set(range(len(profiles)))
    while True:
        seen, supported = set(), {}
        for left, right, requirements in variants:
            if left[0] not in alive or right[0] not in alive:
                continue
            if not all(any(w in recorded[t] for t in edges[s]) for s, c, w in requirements):
                continue
            seen.update((left, right))
            for s, c, w in requirements:
                supported.setdefault((s, c), set()).add(w)
        possible = {a for a in alive if all((a, c) in seen for c in profiles[a].cycles)
                    and all(edges[a, i] for i in DIRS if (a, i) in edges)}
        directed = {}
        for s in ports:
            a, i = s
            cycles = [c for c in profiles[a].cycles if not has(c, i)]
            directed[s] = {t for t in edges[s] if a in possible and t[0] in possible
                           and all(supported.get((s, c), set()) & recorded[t] for c in cycles)}
        new_edges = {s: {t for t in directed[s] if s in directed[t]} for s in ports}
        if possible == alive and new_edges == edges:
            return alive, edges
        alive, edges = possible, new_edges


def check_no_seven():
    profiles = list(all_profiles())
    alive, edges = reduce_profiles(profiles)
    groups = Counter()
    for a in alive:
        p = profiles[a]
        if sum(p.singles):
            assert all(t[0] == a for i in DIRS for t in edges[a, i])
            assert (p.k, sum(p.singles)) in ((0, 4), (1, 2))
            groups['isolated type', p.k] += 1
        else:
            assert all(x.w == 2 and x.extra != (x.repeat >= 0) for x in p.specials)
            groups['standard', p.k] += 1
    assert groups == {('standard', 0): 9, ('standard', 1): 6, ('standard', 2): 3,
                      ('isolated type', 0): 1, ('isolated type', 1): 1}
    print('No seven-cycle: initial and surviving local profiles:', len(profiles), len(alive))
    print('Standard profiles by six-cycle count:', [groups['standard', k] for k in range(3)])
    print('Isolated types by six-cycle count:', [groups['isolated type', k] for k in range(3)])
    assert 103 % 6 != 0
    assert (4*46*103) % 9 == 7 and 144 % 9 == 0


def check_layers():
    assert 1 + 5*sum(3**i for i in DIRS) == 201
    assert 214 - 206 == 8
    assert 3*9 - 1 == 26 and 3*3 == 9 and (3*3-1)+2 == 10
    pairs = [(k, h) for k in range(3) for h in range(5)
             if 3*k+2*h <= 8 and abs(8-6*k-2*h) <= 16-6*k-4*h]
    assert pairs == [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(2,0)]
    assert (3*108-4*46)//2 == 70 and 103*70 % 8 == 2
    print('Allowed (k,H) from the scalar bounds:', pairs)
    print('8-cycle residue for girth at least 8:', 103*70 % 8)


@lru_cache(maxsize=None)
def overlap_degrees(sigma):
    """Endpoint counts of all multisets of overlap edges with this signature."""
    choices = [(a, b, tuple(has(a & b, i) for i in DIRS))
               for a in range(1, 16) for b in range(a, 16) if a | b == FULL and a & b]
    answers = set()

    def visit(start, remaining, degree):
        if not any(remaining):
            answers.add(tuple(degree))
            return
        for n in range(start, len(choices)):
            a, b, cost = choices[n]
            rest = tuple(x-y for x, y in zip(remaining, cost))
            if min(rest) < 0:
                continue
            degree[a] += 1
            degree[b] += 1
            visit(n, rest, degree)
            degree[a] -= 1
            degree[b] -= 1

    visit(0, sigma, [0]*16)
    return sorted(answers)


def boundary_records():
    result = set()
    for inner in combinations_with_replacement(range(2), 2):
        for outer in combinations_with_replacement(((0,0),(1,0),(0,1),(0,2)), 2):
            dup = inner + tuple(s for s, h in outer)
            h = (0, 0) + tuple(h for s, h in outer)
            if not any(h):
                continue
            for overlap in overlap_degrees(h):
                for sp in special_lists(1, dup, allow_full_internal=True):
                    for p in completions(1, dup, sp, overlap):
                        if all(p.side(i)[3:] == (2-h[i], 0) for i in DIRS if h[i]):
                            result.add((p, h))
    return sorted(result, key=str)


def check_disjoint_boundary():
    base = list(all_profiles())
    boundary = boundary_records()
    assert len(boundary) == 20
    profiles = base + [p for p, _ in boundary]
    seven = [0]*len(profiles)
    neighbor_seven = [(0,)*4]*len(base) + [h for _, h in boundary]
    ports = [(a, i) for a in range(len(profiles)) for i in DIRS]
    labels = {s: profiles[s[0]].side(s[1]) for s in ports}
    ghosts = {}
    # Only the six-facing direction is tested at these necessary-condition
    # records for a seven-cycle vertex. Its remaining fields are unused.
    for h, w in ((1, 3), (2, 3), (2, 4)):
        a = len(profiles)
        x = Special((1 << (w-1))-1, 0, 0)
        profiles.append(Profile((), (1,0,0,0), (x,), (0,)*4, (0,)*4, 0))
        seven.append(h)
        neighbor_seven.append((0,)*4)
        ports.append((a, 0))
        labels[a, 0] = (0, 1, 0, 0, 2-h)
        ghosts[a] = (h, w)
    edges = {}
    for s in ports:
        a, i = s
        k, l, e, low, high = labels[s]
        edges[s] = {t for t in ports if labels[t] == (l, k, e, high, low)
                    and seven[t[0]] == neighbor_seven[a][i]
                    and neighbor_seven[t[0]][t[1]] == seven[a]
                    and side_allowed(profiles[a], i, profiles[t[0]])
                    and side_allowed(profiles[t[0]], t[1], profiles[a])}
    alive, _ = reduce_profiles(profiles, ports, edges)
    retained = [profiles[a] for a in alive if any(neighbor_seven[a])]
    assert len(retained) == 9 and all(sum(p.singles) == 0 for p in retained)
    print('Disjoint six/seven boundary: initial and surviving six-root profiles:',
          len(boundary), len(retained))


def check_seven_core():
    assert [c for c in range(35) if (206+c)%7 == 0 and (5974-2*c)%8 == 0] == [11]
    # Construct the 33-vertex subgraph of the high vertices and the shared paths.
    adj = {i: set() for i in range(33)}
    def edge(a, b):
        adj[a].add(b)
        adj[b].add(a)
    for i in range(11):
        edge(i, (i+2)%11)
        edge(i, 11+i)
        edge(11+i, 22+(i+1)%11)
        edge(22+i, i)
    for i in range(11):
        ends = Counter([i])
        walks = [(i,)]
        for _ in range(4):
            walks = [p+(v,) for p in walks for v in adj[p[-1]] if v not in p[-2:]]
            ends = Counter(p[-1] for p in walks)
        assert ends[(i+3)%11] == ends[(i-3)%11] == 3
        opp = Counter()
        for j in (i, (i+1)%11, (i-1)%11):
            a, b = (j+1)%11, (j-1)%11
            cycle = [j, 11+j, 22+a, a, b, 11+b, 22+j]
            assert len(set(cycle)) == 7
            assert all(cycle[(k+1)%7] in adj[v] for k, v in enumerate(cycle))
            at = cycle.index(i)
            opp.update((cycle[(at+3)%7], cycle[(at+4)%7]))
        assert opp == Counter({(i-1)%11: 2, (i+1)%11: 2,
                               22+(i-1)%11: 1, 11+(i+1)%11: 1})
    print('Girth seven: congruences force 11 high vertices; core checks passed.')


def mixed_profiles():
    # Columns are six-directions 0,1 and outside directions 2,3.
    # Each entry lists the seven-cycle masks, the incidence of horizontal
    # endpoints by direction, the number H of edges, and the spent extra slots.
    cases = [
        ((3,), (1,1,0,0), 1, 0),
        ((5,), (1,0,1,0), 1, 0),
        ((12,), (0,0,1,1), 1, 0),
        ((5,6), (1,1,1,0), 1, 1),
        ((3,12), (1,1,1,1), 2, 0),
        ((5,10), (1,1,1,1), 2, 0),
    ]
    for faces, rho, horizontal, spent in cases:
        b = tuple(sum(has(f, i) for f in faces) for i in DIRS)
        cyclic = sum(1 << i for i in DIRS if b[i])
        records = set()
        for tail in product(range(2), repeat=2):
            dup = (0,0) + tail
            for sp in special_lists(1, dup, True, spent, cyclic):
                limit = 2 - 2*horizontal + sum(
                    (x.extra - int(x.repeat >= 0))*(4-x.a) - 2*(x.a in (1,4))
                    for x in sp)
                if limit < 0:
                    continue
                caps = [min(limit, (2 if i < 2 or dup[i] else 4)-b[i]) for i in DIRS]
                for sig in product(*(range(c+1) for c in caps)):
                    if sum(sig) > limit or (limit-sum(sig)) % 2:
                        continue
                    for overlap in overlap_degrees(sig):
                        for p in completions(1, dup, sp, overlap, horizontal, spent, rho):
                            records.add((p, sig))
        yield faces, records


def check_mixed():
    counts = []
    for faces, records in mixed_profiles():
        counts.append(len(records))
        for p, sig in records:
            assert all(sig[i] == 0 for i in (0,1) if any(has(f,i) for f in faces))
            if faces == (5,6):
                assert p.duplicates == (0,0,0,1)
                assert set(p.specials) == {Special(3,1,-1), Special(12,0,3)}
                assert not any(p.triples) and not any(p.singles) and not any(sig)
    assert counts == [9,7,23,1,1,1]
    print('Mixed root profiles by direction pattern:', counts)


HEX = range(6)
WORDS = ('000000', '000001', '000011', '000101', '001001', '001011', '010101', '011011', '111111')
HEX_DIST = tuple((tuple((min((i - j) % 6, (j - i) % 6) for j in HEX)) for i in HEX))

@dataclass(frozen=True)
class AnchorType:
    fixed: tuple  # (direction mask, Q, parent count) for non-ordinary-pair vertices
    pairs: int
    margins: tuple
    seven: tuple
    theta: bool

@lru_cache(maxsize=1)
def hex_types():
    """Apply the four-cycle obstruction at a singleton and orient the two hexagon directions."""
    result = set()
    for faces, records in mixed_profiles():
        if faces in ((3, 12), (5, 10)):
            continue
        for p, sig in records:
            if sum(p.singles):
                for i in DIRS:
                    if not p.singles[i]:
                        continue
                    cap = [s for s in p.specials if s.mask | 1 << i == 15 and s.a < 4]
                    assert p.triples[i] + int(any((s.extra for s in cap))) + sum((not s.extra for s in cap)) < 3
                continue
            b = tuple((sum((has(f, i) for f in faces)) for i in DIRS))
            assert all((b[i] or sig[i] for i in (0, 1)))
            if any((sig[i] != 1 - b[i] for i in (0, 1))):
                continue
            theta = faces == (5, 6)
            rho = (1, 1, 1, 0) if theta else b
            fixed = list(p.specials)
            fixed.extend((Special(15 ^ 1 << i, 0, -1) for i in DIRS for _ in range(p.triples[i])))
            fixed.extend([Special(15, 0, -1)] * p.fours)
            margins = [27 - int(i < 2) - rho[i] - p.duplicates[i] - sum((has(s.mask, i) for s in fixed)) for i in DIRS]
            flags = tuple(sorted(((s.mask, s.extra, s.a) for s in fixed)))
            for L, R in ((0, 1), (1, 0)):
                for V, W in ((2, 3), (3, 2)):
                    perm = (L, R, V, W)

                    def permute(mask):
                        return sum((has(mask, j) << i for i, j in enumerate(perm)))
                    result.add(AnchorType(tuple(sorted(((permute(m), q, v) for m, q, v in flags))), 51 - len(flags), tuple((margins[i] for i in perm)), tuple((b[i] for i in perm)), theta))
    return sorted(result, key=lambda p: (p.seven, p.fixed, p.margins, p.theta))

@dataclass
class LayerModel:
    words: list
    stars: list
    anchors: tuple
    linked: tuple
    types: tuple
    bounds: tuple
    opposite: dict

def reflect_stars(stars):
    """Remove a vertex neighborhood when the reverse incidence is absent at the other vertex."""
    while True:
        arcs = {(v, w) for v, nb in stars for w in nb}
        kept = [(v, nb) for v, nb in stars if all(((w, v) in arcs for w in nb))]
        if len(kept) == len(stars):
            return kept
        stars = kept

def initial_model(word, local_types=None, no_seven=False):
    """List all six-distance words and all multisets of four neighboring words allowed in Section 11."""
    b = tuple(map(int, word))
    theta = {0, 3} if all(b) else set()
    local_types = hex_types() if local_types is None else local_types
    typ = tuple((tuple((t for t in local_types if t.theta == (i in theta) and t.seven[:2] == (b[(i - 1) % 6], b[i]))) for i in HEX))
    words = []
    for x in product(range(5), repeat=6):
        if any((abs(x[i] - x[j]) > HEX_DIST[i][j] or x[i] + x[j] < HEX_DIST[i][j] for i in HEX for j in HEX)):
            continue
        if any((x[i] == x[(i + 1) % 6] < 3 or (x[i] == x[(i + 1) % 6] == 3 and (not b[i])) for i in HEX)):
            continue
        h = min(x)
        if theta and any((x[i] == x[(i + 1) % 6] == 3 for i in HEX)):
            if x not in ((1, 2, 3, 3, 3, 2), (2, 3, 3, 2, 3, 3), (3, 3, 2, 1, 2, 3)):
                continue
        if h == 0 and x not in HEX_DIST:
            continue
        if h == 1:
            i = x.index(1)
            if x.count(1) != 1 or any((x[j] != 1 + u for j, u in enumerate(HEX_DIST[i]) if u < 3)):
                continue
            if x[(i + 3) % 6] == 3 and i not in theta:
                continue
        if h == 2 and x.count(2) > 1 and ({i for i in HEX if x[i] == 2} != theta):
            continue
        words.append(x)
    opp = {tuple(sorted((i, (i + 1) % 6))): (b[i], b[i]) for i in HEX}
    model = LayerModel(words, [], HEX_DIST, tuple((((i - 1) % 6, (i + 1) % 6) for i in HEX)), typ, (), opp)

    def far(i, x):
        q = int(x[(i + 3) % 6] == 1)
        m = int(x[(i - 1) % 6] == 3) + 2 * int(x[(i + 1) % 6] == 3)
        return ({2} if not q else set()) | {a for t in typ[i] for mask, eq, a in t.fixed if q == eq and mask & 3 == m}

    def can(x, y):
        if no_seven and any(d == e == 3 for d, e in zip(x, y)):
            return False
        if any((abs(l - r) > 1 or l == r < 3 for l, r in zip(x, y))):
            return False
        return not any((x[i] == y[i] == x[(i + 1) % 6] == y[(i + 1) % 6] == 4 for i in HEX))
    unique = {i for i, x in enumerate(words) if x in HEX_DIST or any((x[j] == x[(j + 1) % 6] == 3 for j in HEX)) or (min(x) == 2 and x.count(2) > 1)}
    for n, x in enumerate(words):
        choices = [j for j, y in enumerate(words) if can(x, y)]
        limits = [far(i, x) if v == 4 else {0 if v == 0 else 1 + int(v == 3 and x == HEX_DIST[(i + 3) % 6])} for i, v in enumerate(x)]
        if not all(limits):
            continue
        i = x.index(min(x))
        h = x[i]
        if h == 0:
            c = HEX_DIST.index(x)
            fixed = (words.index(HEX_DIST[(c - 1) % 6]), words.index(HEX_DIST[(c + 1) % 6]))
            extra = [j for j in choices if min(words[j]) == 1 and words[j][c] == 1]
            allsets = (tuple(sorted(fixed + p)) for p in combinations_with_replacement(extra, 2))
        else:
            fixed = (words.index(HEX_DIST[i]),) if h == 1 else ()
            other = [j for j in choices if min(words[j]) > 0]
            low = [j for j in other if words[j][i] < h] if h < 4 else []
            high = [j for j in other if j not in low]
            nlow = int(1 < h < 4)
            allsets = (tuple(sorted(fixed + lo + hi)) for lo in combinations_with_replacement(low, nlow) for hi in combinations_with_replacement(high, 4 - nlow - len(fixed)))
        for ns in allsets:
            ys = [words[j] for j in ns]
            if any((sum((y[i] == v - 1 for y in ys)) not in limits[i] for i, v in enumerate(x))):
                continue
            if any((v == 3 and sum((y[i] == 3 for y in ys)) > 1 for i, v in enumerate(x))):
                continue
            if any((sum((y[i] == y[(i + 1) % 6] == 3 for y in ys)) > b[i] for i in HEX)):
                continue
            if any((ns.count(z) > 1 for z in set(ns) & unique)):
                continue
            model.stars.append((n, ns))
    model.stars = reflect_stars(sorted(set(model.stars)))
    return model

def attach(old, dist, bounds, common, roles):
    """Add one distinguished vertex at the specified distances and lift each old neighborhood in every allowed way."""
    n = len(dist)
    joined = [j for j, h in enumerate(dist) if h == 1]
    anchors = tuple((w + (dist[i],) for i, w in enumerate(old.anchors))) + (dist + (0,),)
    linked = tuple((z + ((n,) if i in joined else ()) for i, z in enumerate(old.linked))) + (tuple(joined),)
    typ = tuple((tuple((t for t in choices if i not in roles or t.seven[len(old.linked[i])] == roles[i])) for i, choices in enumerate(old.types)))
    opp = old.opposite | {(j, n): common[j] for j in joined}
    by = {}
    ws = []
    for i, x in enumerate(old.words):
        for e in range(5):
            if any((abs(u - e) > v or u + e < v for u, v in zip(dist, x))):
                continue
            if any((x[j] == e < 3 for j in joined)):
                continue
            if e == 0 and x != dist:
                continue
            if x in old.anchors and e != dist[old.anchors.index(x)]:
                continue
            if any((x[j] == e == 3 and common[j][1] == 0 for j in joined)):
                continue
            by[i, e] = len(ws)
            ws.append(x + (e,))
    unique = {k for k, x in enumerate(ws) if x in anchors or any((x[i] == x[j] == 3 and hi == 1 for (i, j), (lo, hi) in opp.items()))}
    kmin, kmax, hmin, hmax = bounds
    st = []
    for u, ns in old.stars:
        for e in range(5):
            if (u, e) not in by:
                continue
            idx = by[u, e]
            x = ws[idx]
            choices = []
            for v in ns:
                choices.append([by[v, h] for h in range(max(0, e - 1), min(4, e + 1) + 1) if (v, h) in by and (e != h or e >= 3) and (not (e == h == 4 and any((x[j] == old.words[v][j] == 4 for j in joined))))])
            for out in {tuple(sorted(y)) for y in product(*choices)}:
                yy = [ws[v] for v in out]
                low = sum((y[n] == e - 1 for y in yy))
                if e in (1, 2) and low != 1:
                    continue
                if e == 3 and (not 1 <= low <= 1 + int(kmax > 0) or sum((y[n] == 3 for y in yy)) > hmax):
                    continue
                if e == 4 and low < 1:
                    continue
                if any((out.count(s) > 1 for s in set(out) & unique)):
                    continue
                if any((sum((y[j] == y[n] == 3 for y in yy)) > common[j][1] for j in joined)):
                    continue
                st.append((idx, out))
    return LayerModel(ws, reflect_stars(sorted(set(st))), anchors, linked, typ, old.bounds + (bounds,), opp)

def constraints(mod, order=103, hex_horizontal=1):
    """Build sparse integer equations A x = b. All variables are nonnegative. Row order is fixed for the certificates."""
    ws, st = (mod.words, mod.stars)
    # Star variables come first, followed by profile weights, pair counts, and slacks.
    rows = defaultdict(Counter)
    rhs = {}

    def add(key, col, v):
        rows[key][col] += v

    def equals(key, v):
        rhs[key] = v
    P = len(mod.anchors)
    theta_case = all((t.theta for t in mod.types[0]))
    extra_types = {}
    if theta_case:
        near = theta_near()
        extra_types = {i: near[n] for i, n in enumerate(('side', 'middle', 'side', 'outside'), 6) if i < P}
    # Each occurrence of a distance word contributes its four incident words.
    for col, (v, ns) in enumerate(st):
        x = ws[v]
        ys = [ws[j] for j in ns]
        add(('size',), col, 1)
        for i, h in enumerate(x):
            add((i, 'sphere', h), col, 1)
            if h == 3:
                add((i, 'horizontal'), col, sum((y[i] == 3 for y in ys)))
            if i >= 6 and h == 4:
                parents = sum((y[i] == 3 for y in ys))
                add((i, 'defect'), col, (parents - 2) ** 2)
                if mod.bounds[i - 6][1] == 0:
                    add((i, 'leaves'), col, int(parents in (1, 4)))
                if all((t.theta for t in mod.types[0])) and i in (6, 7, 8):
                    if i in (6, 8):
                        add((i, 'single'), col, int(parents == 1))
                        if x[0 if i == 6 else 3] == 4:
                            add((i, 'four'), col, int(parents == 4))
                    for j in mod.linked[i]:
                        if x[j] == 4:
                            add((i, j, 'excess'), col, parents - 2)
            if (i < 6 or i in extra_types) and h == 4:
                mask = sum((int(x[j] == 3) << b for b, j in enumerate(mod.linked[i])))
                add((i, 'far', mask, int(x[(i + 3) % 6] == 1) if i < 6 else -1, sum((y[i] == 3 for y in ys))), col, 1)
        for i, j in mod.opposite:
            if x[i] == x[j] == 3:
                add((i, j, 'opposite'), col, 1)
        for j in ns:
            if j != v:
                add(('flow', min(j, v), max(j, v)), col, 1 if v < j else -1)
    equals(('size',), order)
    col = len(st)
    for i in range(P):
        for h, v in enumerate((1, 4, 12)):
            equals((i, 'sphere', h), v)
        if i >= 6:
            k0, k1, h0, h1 = mod.bounds[i - 6]
            opts = list(product(range(k0, k1 + 1), range(h0, h1 + 1)))
            for k, h in opts:
                add((i, 'mixture'), col, 1)
                add((i, 'sphere', 3), col, -(36 - k))
                add((i, 'sphere', 4), col, -(50 + k))
                add((i, 'horizontal'), col, -2 * h)
                add((i, 'defect'), col, 4 * h + 6 * k)
                if k1 == 0:
                    add((i, 'leaves'), col, h)
                col += 1
            equals((i, 'mixture'), 1)
            add((i, 'defect'), col, 1)
            equals((i, 'defect'), 16)
            col += 1
            if all((t.theta for t in mod.types[0])) and i in (6, 7, 8):
                if i in (6, 8):
                    equals((i, 'single'), 0)
                    equals((i, 'four'), 1)
                for j in mod.linked[i]:
                    equals((i, j, 'excess'), 2)
            if k1 == 0:
                add((i, 'leaves'), col, 1)
                equals((i, 'leaves'), 4)
                col += 1
            if i not in extra_types:
                continue
        else:
            equals((i, 'sphere', 3), 35)
            equals((i, 'sphere', 4), order - 52)
            equals((i, 'horizontal'), 2 * hex_horizontal)
        clip = (1 << len(mod.linked[i])) - 1
        for t in mod.types[i] if i < 6 else extra_types[i]:
            add((i, 'mixture' if i < 6 else 'profiles'), col, 1)
            for m, q, a in t.fixed:
                add((i, 'far', m & clip, q if i < 6 else -1, a), col, -1)
            add((i, 'pairs'), col, -t.pairs)
            for j, k in enumerate(t.margins):
                add((i, 'margin', j), col, -k)
            col += 1
        equals((i, 'mixture' if i < 6 else 'profiles'), 1)
        for m in (3, 5, 6, 9, 10, 12):
            add((i, 'far', m & clip, 0 if i < 6 else -1, 2), col, -1)
            add((i, 'pairs'), col, 1)
            for j in DIRS:
                if has(m, j):
                    add((i, 'margin', j), col, 1)
            col += 1
    for ij, (a, b) in mod.opposite.items():
        key = ij + ('opposite',)
        if a == b:
            equals(key, a)
        else:
            add(key, col, -1)
            equals(key, a)
            add(ij + ('slack',), col, 1)
            add(ij + ('slack',), col + 1, 1)
            equals(ij + ('slack',), b - a)
            col += 2
    keys = sorted(set(rows) | set(rhs), key=repr)
    return ([dict(rows[k]) for k in keys], [rhs.get(k, 0) for k in keys], col)

def extensions(word):
    """Give the distances, (k,H) bounds, common third-layer counts, and exterior directions of the extra anchors."""
    if word == '111111':
        return [((1, 2, 3, 3, 3, 2), (0, 0, 2, 2), {0: (1, 1)}, {0: 2}), ((2, 3, 3, 2, 3, 3, 1), (0, 0, 2, 2), {6: (2, 2)}, {}), ((3, 3, 2, 1, 2, 3, 2, 1), (0, 0, 2, 2), {3: (1, 1), 7: (2, 2)}, {3: 2}), ((1, 2, 3, 4, 3, 2, 2, 3, 4), (1, 1, 0, 0), {0: (0, 0)}, {0: 0})]
    i = next((i for i in HEX if word[(i - 1) % 6] == '0' or word[i] == '0'))
    return [(tuple((1 + u for u in HEX_DIST[i])), (0, 1, 1, 4), {i: (1, 1)}, {i: 1})]

@lru_cache(maxsize=1)
def theta_near():
    """Compute the projected local profiles at the three detour vertices and the outside neighbor of a theta endpoint."""
    byrole = {}
    for name in ('middle', 'side', 'outside'):
        k = int(name == 'outside')
        H = 2 if not k else 0
        rho = (2, 2, 0, 0) if not k else (0, 0, 0, 0)
        candidates = set()
        for dup in product(range(2), repeat=4):
            if k and (dup[3] != 1 or dup[0] > dup[1]):
                continue
            if not k and any(dup[:2]):
                continue
            for sp in special_lists(k, dup, True, 0, 3 if not k else 0):
                if k and (Special(15, 1, -1) not in sp or Special(8, 0, 3) not in sp):
                    continue
                if name == 'side' and (not any((x.a == 4 and (not has(x.mask, 0)) for x in sp))):
                    continue
                lim = 8 - 6 * k - 2 * H + sum(((s.extra - int(s.repeat >= 0)) * (4 - s.a) - 2 * (s.a in (1, 4)) for s in sp))
                if lim < 0:
                    continue
                caps = [1 if k and i < 2 or dup[i] else 4 for i in DIRS]
                for sig in product(*(range(min(c, lim) + 1) for c in caps)):
                    if not k and any(sig[:2]) or (k and sig[3] != 1):
                        continue
                    if sum(sig) > lim or (lim - sum(sig)) % 2:
                        continue
                    for ov in overlap_degrees(sig):
                        for p in completions(k, dup, sp, ov, H, 0, rho):
                            if k and p.triples[3] < 1:
                                continue
                            if name == 'side' and any(p.singles):
                                continue
                            fixed = list(sp)
                            for i in DIRS:
                                fixed += [Special(1 << i, 0, -1)] * p.singles[i]
                                fixed += [Special(15 ^ 1 << i, 0, -1)] * p.triples[i]
                            fixed += [Special(15, 0, -1)] * p.fours
                            m = [27 - int(k and i < 2) - rho[i] - dup[i] - sum((has(s.mask, i) for s in fixed)) for i in DIRS]
                            perm = (3, 2, 0, 1) if k else (0, 1, 2, 3)
                            flags = tuple(sorted(((sum((has(z.mask, i) << j for j, i in enumerate(perm))), z.extra, z.a) for z in fixed)))
                            candidates.add(AnchorType(flags, 50 + k - len(flags), tuple((m[i] for i in perm)), (0, 0, 0, 0), False))
        byrole[name] = tuple(sorted(candidates, key=lambda x: (x.fixed, x.margins)))
    return byrole


# Sparse multipliers (equation index, integer coefficient).
# For a cut, a positive column has zero population. At an end, the right-hand side is negative.
LAYER_CERTIFICATES = {
    '000000': (
        ('keep', ()),
        ('end', (
            (2, 165012), (4, 149793), (6, -369265), (7, -369265), (10, -396767), (11, -396767),
            (12, 2540232), (14, -1693488), (15, -764442), (16, -1693488), (18, -846744), (19, -846744),
            (24, -2457930), (25, -2457930), (31, 164604), (33, 232299), (36, -1528884), (37, -1528884),
            (38, -381222), (39, -381222), (44, 81636), (45, 81636), (47, -750487), (52, -750487),
            (53, -750487), (57, -750487), (66, -4315356), (67, 8001918), (68, -1775124), (69, -3468612),
            (70, -3468612), (71, -1775124), (72, 2621868), (74, -383886), (80, -846744), (82, -383886),
            (88, 81636), (89, 81636), (91, -943001), (92, -943001), (93, -943001), (100, -1775124),
            (101, -2621868), (102, -2621868), (103, -1775124), (104, -2621868), (105, -2621868),
            (110, -1775124), (111, -1351752), (112, -1775124), (113, -1775124), (114, -1775124),
            (116, -1775124), (117, -1775124), (118, -1351752), (119, 2621868), (120, 2621868),
            (121, 2621868), (122, 2621868), (123, 81636), (124, 81636), (125, 81636), (126, 81636),
            (133, 81636), (134, 81636), (135, 81636), (144, 81636), (150, -2621868), (152, -1775124),
            (153, -1775124), (154, -1775124), (157, 2621868), (158, 81636), (165, 81636), (171, 1529550),
            (173, 600504), (174, -1775124), (175, -1775124), (176, -1174620), (177, -929046),
            (178, -1611852), (184, -2786472), (185, -929046), (186, -1611852), (188, 1693488),
            (189, 1693488), (192, -2786472), (194, -943001), (198, -1775124), (199, -1775124),
            (200, -1775124), (201, 81636), (209, 81636), (215, 1611852), (216, -1775124), (223, 465522),
            (224, 465522), (225, 465522), (229, -12510216), (233, 4343028), (236, -8167188),
            (237, 8686056), (239, -12510216), (244, 4343028), (249, -9696738), (251, -13616394),
            (253, -14122068), (255, -8085552), (257, -13275324), (258, -2458596), (261, -14122068),
            (265, -13616394), (271, -13275324), (272, 81636), (273, 5353710), (274, 4424664),
            (275, 8767692), (276, 4424664), (277, -2458596), (278, 4424664), (279, 81636),
            (280, 5353710), (281, 1010682), (282, 81636), (283, 4424664), (285, -3742524),
            (287, -9779040), (289, -9273366), (291, -8932296), (292, 12687348), (293, 8344320),
            (294, 9273366), (295, 8344320), (297, -6992568), (299, -8686056), (301, -8344320),
            (302, 8167188), (303, 8167188), (304, 9779040), (306, -12687348), (307, -600504),
            (309, 3742524), (310, -600504), (312, -8344320), (313, 8932296), (315, 10482144),
            (316, -14534958), (317, -14534958), (319, 81636), (320, -81636), (322, 81636),
            (323, -469872), (324, 14065086), (325, 14065086), (326, 11828436), (327, 3360996),
            (328, 11828436), (329, 846744), (332, 14065086), (333, -14534958), (338, -4775496),
            (339, 2865852), (340, -3300936), (343, -8493420), (352, -4343028), (362, 2374296),
            (363, -462858), (382, -520200), (384, 81636), (394, -929046), (403, -299586), (404, 1175952),
            (424, -355188), (425, 165012), (426, 246648), (436, -4343028), (446, 2209284),
            (447, -627870), (452, -465576), (453, -165012), (454, 2921400), (455, -2103408),
        )),
    ),
    '000001': (
        ('keep', ()),
        ('end', (
            (1, -3376149), (3, 2990093), (9, 9371943), (12, 1587492), (13, 1587492), (14, 277418954),
            (16, -175237195), (18, -25796667), (21, -173649703), (23, 76398689), (24, 76398689),
            (25, -10526695), (26, -11822887), (27, -60401876), (29, -34605209), (33, -31721525),
            (34, -33017717), (37, -33017717), (38, 158973110), (39, -25796667), (41, 13981410),
            (43, -10526695), (44, -11822887), (46, 25796667), (47, 25796667), (51, -16567335),
            (52, 6214987), (53, 6214987), (63, -22782322), (76, -13524642), (77, 9257680),
            (78, -28111000), (79, 168002548), (81, 9257680), (85, 57518192), (90, 6624870),
            (91, 29407192), (92, 29407192), (95, 6624870), (96, 29407192), (97, 29407192), (98, 1296192),
            (99, 1296192), (100, -67592948), (101, -39002832), (102, 1296192), (103, 1296192),
            (105, -113408466), (106, -44519326), (107, 70185332), (108, 70185332), (109, -18853320),
            (110, -18853320), (111, 1296192), (112, 1296192), (115, -67592948), (116, -39002832),
            (119, -413749438), (120, -404284459), (121, -364802511), (122, 26962198), (123, 26962198),
            (124, -18853320), (125, -18853320), (128, -8487264), (129, -20149512), (130, 117628768),
            (131, -20149512), (132, -20149512), (133, -42931834), (134, -20149512), (137, -28111000),
            (139, -31721525), (142, 117628768), (144, -20149512), (146, -20149512), (167, -22782322),
            (174, -22782322), (186, 21737004), (192, 413749438), (194, -61654493), (196, -142205881),
            (198, -20149512), (201, -20149512), (202, -20149512), (207, 10526695), (215, -22782322),
            (220, 3960531), (224, 49556704), (226, -73316741), (228, -142205881), (230, -73316741),
            (233, -78963896), (235, -20149512), (237, 29407192), (238, -20149512), (254, 29407192),
            (255, 29407192), (257, 1296192), (258, 1296192), (259, -20440812), (260, -20440812),
            (261, 1296192), (262, 1296192), (263, -20440812), (264, -20440812), (265, -8487264),
            (266, -20149512), (268, -20149512), (285, -73316741), (288, -20149512), (295, 25796667),
            (296, 25796667), (297, 25796667), (298, -80073902), (300, -1587492), (304, 22782322),
            (305, 48578989), (306, 48578989), (308, -27384159), (309, 57226892), (310, -35289994),
            (316, 25796667), (317, 25796667), (318, 24209175), (322, -115363896), (326, -68279363),
            (328, -136558726), (332, -68279363), (335, -68889140), (337, -137778280), (341, -68889140),
            (342, -2565207), (343, -170567755), (345, 24209175), (347, 25796667), (348, 25796667),
            (350, 25796667), (351, 25796667), (352, 25796667), (354, 25796667), (355, -2565207),
            (357, -25796667), (359, -5647155), (361, -25796667), (363, -25796667), (364, 67301648),
            (365, 68889140), (366, 68889140), (367, 68889140), (369, -25796667), (371, -25796667),
            (373, -5647155), (374, 137778280), (376, 137778280), (380, -68279363), (382, 25796667),
            (384, -5647155), (385, 68889140), (390, -4427601), (391, 1219554), (392, 27016221),
            (393, -24709404), (394, 1087263), (396, 1219554), (397, 1219554), (398, -4427601),
            (399, 27016221), (400, 1087263), (401, 415045630), (402, 609777), (403, 609777),
            (404, 609777), (405, -609777), (410, -114120231), (411, 122780285), (412, 19353746),
            (414, -762675142), (415, -581751986), (432, 8523269), (433, 11202455), (434, -1707695),
            (435, -620432), (438, -132291), (440, -132291), (441, 1455201), (443, 1587492),
            (444, 3174984), (446, -132291), (455, 21194830), (477, -29407192), (495, -52744937),
            (497, 7921062), (498, 7921062), (502, 20149512), (503, 114470), (504, 114470),
            (505, 22896792), (506, -22782322), (508, 25796667), (510, 114470), (516, 13389550),
            (517, -10911155), (519, -63479262), (524, -21526763), (525, 2990093), (526, 97675900),
            (527, -70326648),
        )),
    ),
    '000011': (
        ('end', (
            (9, -1), (11, -1), (14, -1), (20, -1), (23, -1), (89, 1), (118, -1), (121, 1), (125, -1),
            (184, -2), (268, -1), (270, -1), (278, 1), (279, 1),
        )),
    ),
    '000101': (
        ('end', (
            (4, -2108), (8, 250468), (9, -1924892), (10, 411860), (12, 463139), (13, 930808),
            (14, -1244552), (15, 1092200), (16, 352840), (17, -165922), (18, -165922), (19, -165922),
            (21, -242612), (22, 29700), (23, -169960), (25, -344656), (27, -272312), (37, 314373),
            (38, 1070356), (39, -1971100), (40, 93340), (41, 365652), (42, -1483064), (43, 581376),
            (44, 853688), (45, -309843), (46, -1822875), (47, -990183), (48, 229472), (49, -446516),
            (50, 229472), (51, 229472), (52, -603220), (53, 229472), (60, 318076), (65, -272312),
            (67, 318076), (68, -832692), (70, -272312), (72, 309843), (73, -4352), (81, 385664),
            (86, 2017493), (87, 224942), (88, -272312), (91, -161392), (93, 224942), (95, -161392),
            (97, 224942), (99, -272312), (100, -446516), (101, 229472), (102, 900396), (104, -272312),
            (109, 1070356), (112, -157040), (113, 4352), (114, 4352), (115, 4352), (116, -832692),
            (118, -459101), (119, 169960), (120, 169960), (121, -947137), (122, 169960), (125, 459101),
            (128, -161392), (131, -424672), (136, -161392), (144, -169960), (145, 161392),
            (152, -135196), (153, 26196), (157, -21844), (158, -21844), (159, -21844), (160, -21844),
            (161, -21844), (162, 1048512), (164, 1070356), (165, 539315), (171, -21844), (178, -2753054),
            (221, -20996), (222, -16644), (223, -16644), (224, -16644), (225, -12292), (226, 820400),
            (227, -4216), (228, 828476), (229, 629061), (232, -4352), (233, -4352), (235, -12292),
            (241, -3084474), (247, 161392), (248, -80696), (249, 80696), (260, 4216), (268, 272312),
            (269, -136156), (270, 136156), (282, 42840),
        )),
    ),
    '001001': (
        ('keep', ()),
        ('end', (
            (2, -274237002), (3, 119492958), (4, -97791460), (6, -129770732), (8, 189651930),
            (9, 189651930), (11, -1946122724), (12, 186551716), (13, 186551716), (14, 189651930),
            (16, 186551716), (21, -2979772978), (23, -114269662), (25, -1241195774), (26, -295328644),
            (27, -2302040260), (29, -255733556), (31, -2042498796), (37, -2693744976), (39, -117369876),
            (41, -1099731880), (43, 237839966), (44, 189651930), (45, 367610698), (46, -295328644),
            (48, 177958768), (51, 234739752), (52, 186551716), (53, 364510484), (55, -292228430),
            (57, -433692324), (61, -295328644), (62, 1051543844), (63, 861891914), (65, 1048443630),
            (67, -289128216), (69, -433692324), (70, -192752144), (71, -192752144), (74, 2928484728),
            (75, 2928484728), (76, -192752144), (77, 2976672764), (79, -240940180), (81, -177958768),
            (85, -934173968), (86, 62981412), (87, 240940180), (88, 111169448), (89, 289128216),
            (90, 105587889), (91, 125043325), (93, -418898948), (95, -129770732), (96, 1189907524),
            (97, 1238095560), (98, -186551716), (102, 1629800276), (103, 177958768), (104, -2310633208),
            (105, 307729500), (106, -177958768), (108, 921773112), (109, -1566818864), (110, 1051543844),
            (111, 33394660), (112, 33394660), (113, -159357484), (114, -159357484), (115, -496673736),
            (121, -261933984), (122, -261933984), (123, -310122020), (124, -132163252),
            (125, -132163252), (126, -1277690648), (128, 3217612944), (129, -1229502612),
            (130, -1051543844), (131, -135872621), (132, -397563608), (133, -48188036), (134, 129770732),
            (135, 129770732), (136, -207545520), (137, -207545520), (139, 177958768), (140, 177958768),
            (149, -48188036), (150, -48188036), (151, -48188036), (152, -48188036), (153, 24094018),
            (154, 24094018), (160, 48188036), (161, -177958768), (162, -177958768), (163, 48188036),
            (164, 48188036), (169, -626444468), (170, -391704716), (171, -2069693028), (172, -488080788),
            (173, -1973316956), (174, -391704716), (177, 2020650840), (178, -48188036), (191, 13939224),
            (203, 13939224), (204, 385504288), (206, 1051543844), (209, 4717642488), (212, -1018149184),
            (214, -873585076), (224, 1162713292), (227, 48188036), (228, 48188036), (231, 48188036),
            (232, 48188036), (234, 1114525256), (241, -75382268), (246, -439892752), (247, -364510484),
            (248, 48188036), (249, 48188036), (256, -75382268), (260, -6730554532), (261, -6112703012),
            (262, -4335238414), (265, 2295839832), (267, -897679094), (268, -921773112),
            (269, -409598306), (270, -147664322), (271, -439892752), (272, 2295839832),
            (273, -439892752), (274, -897679094), (275, -391704716), (276, -921773112), (277, -24094018),
            (280, -24094018), (281, -96376072), (288, 24094018), (295, 24094018), (296, 24094018),
            (299, 24094018), (300, 24094018), (305, -48188036), (307, 24094018), (308, 24094018),
            (319, -632644896), (321, -488080788), (325, -2639356512), (330, 6730554532),
            (332, -858791700), (333, -873585076), (334, -385504288), (335, -873585076),
            (355, -680832932), (356, -551062200), (357, 385504288), (361, -2687544548),
            (363, -948967344), (367, -1066337220), (370, -337316252), (371, -2214257136),
            (402, 163165392), (403, -488080788), (404, -409598306), (405, -147664322), (406, -439892752),
            (407, 102576500), (410, 24094018), (411, 24094018), (415, 102576500), (418, 24094018),
            (419, 24094018), (423, -96376072), (426, -759315414), (429, -75382268), (430, -385504288),
            (431, -75382268), (434, -75382268), (435, 48188036), (436, 48188036), (437, 275188992),
            (438, 275188992), (439, 275188992), (441, -873585076), (442, -825397040), (443, -2901290496),
            (445, -404105572), (451, -825397040), (452, 90175644), (453, 48188036), (454, 226146804),
            (456, -1051543844), (459, 96376072), (460, 1147919916), (463, 12570792), (464, -289128216),
            (466, 12570792), (467, 301699008), (468, -289128216), (471, 301699008), (474, 301699008),
            (476, 6730554532), (477, 157134900), (478, -144564108), (479, 144564108), (480, -144564108),
            (484, -110764904), (485, -1564256408), (486, 2031479616), (489, -12222809856),
            (490, -8737266148), (499, -3100214), (508, 77774788), (512, -59734740), (513, -47333884),
            (514, 854152), (515, 44380128), (516, 56780984), (517, 243332700), (519, 186551716),
            (521, -17466514), (522, 74247498), (523, -29867370), (524, -29867370), (529, -93983552),
            (530, 97230224), (532, -2315295268), (538, 48188036), (539, -24094018), (540, 24094018),
            (541, 1051543844), (552, -227000956), (558, 129770732), (559, -129770732), (561, 129770732),
            (562, -24094018), (570, -344313199), (572, -85390604), (573, 125962824), (575, -14827088),
            (576, -14827088), (577, 370677200), (583, 177958768), (585, 14827088), (589, -14827088),
            (592, -819334500), (593, 397563608), (594, -1183844984), (598, 672778860), (599, 248727596),
            (600, 1211072928), (601, 1166692800), (602, -840018816),
        )),
    ),
    '001011': (
        ('end', (
            (20, -1), (26, -1), (47, -1), (55, 1), (138, -1), (143, 1), (147, -1), (211, -1), (253, -1),
            (295, -1), (297, -1), (303, 1), (305, 1), (306, 1),
        )),
    ),
    '010101': (
        ('end', (
            (2, -21), (4, -657), (5, -31544), (6, 6292), (9, -119299), (10, -9344), (12, 15759),
            (13, -3026), (14, -81463), (15, 28492), (16, 848), (17, 3026), (18, -12733), (19, 3026),
            (20, -2468), (21, -31480), (22, 3796), (24, -120899), (25, -85623), (28, -8794), (29, 17659),
            (31, 35276), (34, -17557), (35, 42), (37, 42), (38, -31042), (39, 4234), (41, 18614),
            (42, 31026), (43, -125445), (46, -90169), (48, 35276), (50, -133724), (51, -89654),
            (54, -78), (55, 17599), (56, -8872), (57, 35198), (63, -3754), (67, -35276), (71, -1648),
            (72, -44070), (74, -35276), (76, 16662), (81, 13043), (82, 13043), (85, 4726), (89, -9503),
            (91, 14432), (92, 109353), (93, 15665), (95, 14432), (97, 4457), (100, 4457), (101, -1952),
            (107, -1952), (111, 42), (115, 6952), (118, -8114), (119, -17617), (120, -4496),
            (123, -17617), (124, 36244), (125, 4929), (126, 5218), (127, -108568), (129, -77050),
            (131, 15759), (132, 31518), (133, -37170), (134, 6900), (135, -14010), (137, -1272),
            (138, 8875), (140, 8875), (143, 15282), (144, -8544), (145, -73109), (146, 29292),
            (149, 11461), (150, 4496), (157, -37836), (160, -31518), (166, -4418), (168, -1272),
            (174, -39), (175, 4457), (176, -26498), (177, 5020), (186, 36244), (187, -18122),
            (188, 18122), (189, 16662), (199, 4936), (202, -186361), (208, 35276), (209, -17638),
            (210, 17638), (211, 14010), (223, -175393), (229, 37836), (230, -18918), (231, 18918),
            (232, 17599), (250, 44070), (251, -22035), (252, 22035), (253, 12733), (263, 42),
            (265, -173066), (271, 31518), (272, -15759), (273, 15759), (274, 17617), (284, 1314),
            (292, 35276), (293, -17638), (294, 17638), (295, 15759),
        )),
    ),
    '011011': (
        ('end', (
            (5, -19992), (9, -19992), (11, -12495), (14, -4947), (16, 14943), (17, 14943), (20, -20043),
            (23, -12495), (28, -19992), (31, 12546), (33, 12546), (34, -12495), (35, -19992),
            (36, -17493), (43, -22440), (44, -12495), (51, -17493), (56, -19992), (57, -12546),
            (60, -7446), (61, -7548), (62, 19941), (64, 9996), (68, 17493), (69, -17391), (71, -4947),
            (73, -9996), (74, -9996), (77, -9996), (78, -9996), (81, -9996), (83, -9996), (105, -7548),
            (110, 9996), (119, 12444), (121, 12444), (125, -10047), (133, -51), (145, 9945), (146, 9945),
            (148, 7446), (158, 14892), (168, -9996), (170, -5151), (173, -9996), (175, -9996),
            (176, 5049), (179, 5049), (183, 10047), (184, 17544), (187, -2448), (192, -17493),
            (194, -19992), (196, -14943), (217, -12597), (218, -2550), (219, 17493), (259, -29937),
            (280, -27540), (281, -51), (282, -17442), (283, -51), (284, 2499), (285, -51), (287, -51),
            (288, 2448), (289, -51), (290, 19941), (291, 17493), (297, -51), (302, 51), (303, -30039),
            (345, -32436), (346, -145), (347, -12742), (348, -145), (349, 2303), (350, -145),
            (351, 4802), (352, -145), (353, 2354), (354, -145), (355, 19847), (356, 17493), (362, -145),
            (367, 145),
        )),
    ),
    '111111': (
        ('cut', (
            (3, 51), (12, 51), (21, 51), (34, 51), (47, -1), (48, -1), (49, -1), (50, -1), (51, -1),
            (52, 50), (53, -51), (59, -1), (64, 1), (65, -102), (77, 102), (89, -306), (100, 102),
            (112, -102), (113, -1), (114, -1), (115, -1), (116, -1), (117, -1), (118, 50), (119, -51),
            (125, -1), (130, 1), (142, 51), (165, 51),
        )),
        ('cut', (
            (6, 20196), (8, -60588), (11, 20196), (14, -16800), (17, 7950), (18, -1120878),
            (19, -1120878), (22, 14253), (23, 456391), (24, -423460), (30, -50400), (33, 26988),
            (39, -11088), (40, 34269), (42, 34269), (43, 14253), (44, 456391), (45, -423460),
            (47, -60588), (52, 28506), (55, 422791), (58, -422791), (80, 60588), (83, -302940),
            (130, 336), (131, -16464), (132, 336), (133, 336), (134, 336), (142, 336), (144, -1120878),
            (147, 33264), (197, 1759702), (202, 1302642), (215, -60588), (216, -60588),
        )),
        ('cut', (
            (0, 548), (1, 568), (4, -577), (9, -4), (10, -4), (20, -8), (24, 8), (33, 4), (37, -8),
            (39, -8), (40, -4), (43, 8), (49, -10), (50, -14), (52, -567), (59, 14), (60, 14), (61, 14),
            (64, 48), (70, 8), (77, 26), (81, -14), (82, 4), (83, 4), (85, 16), (104, 38), (105, 20),
            (127, -545), (129, 18), (130, 16), (153, 2), (170, -4), (171, 12), (172, 8), (195, 2),
            (215, -535), (217, 18), (218, 16), (240, -14), (243, 8), (245, -1165), (255, 1792),
            (265, -76), (266, -64), (267, -88), (268, -80),
        )),
        ('cut', (
            (8, 1), (11, -1), (36, 1), (39, -1), (44, -1), (45, 1), (50, 1), (51, -1), (56, 1), (58, -1),
            (60, -1), (61, 1), (62, 1), (63, -1), (68, 1), (69, -1), (272, -1), (276, 8), (300, 1),
        )),
        ('end', (
            (12, 588), (16, 588), (22, 760), (23, 172), (24, 1520), (27, -1520), (28, -1348),
            (29, -1348), (30, 932), (31, 1520), (32, 1520), (40, 588), (44, 588), (50, 189444),
            (53, 588), (54, 172), (61, -172), (66, -588), (69, 93202), (79, 2), (98, 3528), (123, 2696),
            (147, 760), (192, 760), (214, 2696), (237, 1620), (239, 100), (240, -72), (242, 588),
            (268, -192900), (269, -1520), (272, -196284), (299, -3457), (305, 286546), (306, -7572),
            (307, 189300), (309, -7572), (317, -102), (318, -3458), (319, -102), (320, 70),
        )),
    ),
}


def check_hexagon_distance_words():
    def bracelet(bits):
        return min(s[i:] + s[:i] for s in (bits, bits[::-1]) for i in HEX)

    patterns = {bracelet(''.join(bits)) for bits in product('01', repeat=6)
                if '111' not in (''.join(bits) * 2)}
    assert patterns | {'111111'} == set(WORDS) == set(LAYER_CERTIFICATES)
    assert {name: len(options) for name, options in theta_near().items()} == {
        'side': 5, 'middle': 27, 'outside': 3}
    for word in WORDS:
        model = initial_model(word)
        stages = LAYER_CERTIFICATES[word]
        sizes = []
        for step, (kind, multipliers) in enumerate(stages):
            sizes.append(len(model.stars))
            if kind != 'keep':
                rows, rhs, variables = constraints(model)
                combined = [0] * variables
                target = 0
                for index, multiplier in multipliers:
                    assert 0 <= index < len(rows)
                    target += multiplier * rhs[index]
                    for col, coefficient in rows[index].items():
                        combined[col] += multiplier * coefficient
                assert min(combined) >= 0
                if kind == 'end':
                    assert target < 0 and step == len(stages) - 1
                    break
                assert kind == 'cut' and target == 0
                model.stars = [s for i, s in enumerate(model.stars) if combined[i] == 0]
            model = attach(model, *extensions(word)[step])
        else:
            raise AssertionError('Missing terminal contradiction for ' + word)
        print('Hexagon', word, 'neighborhood counts', sizes, 'integer contradiction verified')


def no_seven_profiles_204(cycles, positive_neighbor=False):
    k = len(cycles)
    e = tuple(sum(has(c, i) for c in cycles) for i in DIRS)

    def choices(c, i):
        for mask in range(1, 16):
            x = Special(mask, int(bool(c)), i)
            if (mask & c) != c or (i >= 0 and not has(mask, i)):
                continue
            if not 1 <= x.a <= 4 or (x.a == 4 and mask != FULL):
                continue
            if mask == FULL and x.a < 4 and not positive_neighbor:
                continue
            if c and i >= 0 and has(c, i) and e[i] == 2:
                continue
            yield x

    def contribution(x):
        return (x.extra - int(x.repeat >= 0)) * (4 - x.a) - 2 * (x.a in (1,4))

    sets = []
    for c in sorted(set(cycles)):
        options = [x for i in range(-1,4) for x in choices(c, i)]
        sets.append(combinations_with_replacement(options, 2 * cycles.count(c)))
    ordinary_duplicates = [list(choices(0, i)) for i in DIRS]
    found = set()

    def complete(i, dup, specials, budget):
        if i < 4:
            for n in range(3 - e[i] - dup[i]):
                for tail in combinations_with_replacement(ordinary_duplicates[i], n):
                    left = budget + sum(contribution(x) for x in tail)
                    if left >= 0:
                        new_dup = dup[:i] + (dup[i]+n,) + dup[i+1:]
                        complete(i+1, new_dup, specials+tail, left)
            return
        if not positive_neighbor and budget % 2:
            return
        # Adjacent directions with identical incidence in both cycles can be interchanged.
        if any(dup[j] > dup[j+1] and all(has(c,j) == has(c,j+1) for c in cycles)
               for j in range(3)):
            return
        canonical = tuple(sorted(specials, key=lambda z: (z.mask, z.extra, z.repeat)))
        if not positive_neighbor:
            found.update(completions(k, dup, canonical, base_size=49, cycles=cycles))
            return
        caps = [min(budget,4) if e[j]+dup[j]==0 else 0 for j in DIRS]
        for sig in product(*(range(cap+1) for cap in caps)):
            total = sum(sig)
            if not 1<=total<=budget or (budget-total)%2:
                continue
            if any(sig[j]>sig[j+1] and dup[j]==dup[j+1]
                   and all(has(c,j)==has(c,j+1) for c in cycles) for j in range(3)):
                continue
            for overlap in overlap_degrees(sig):
                for p in completions(k,dup,canonical,overlap,base_size=49,cycles=cycles):
                    for j in DIRS:
                        possible = [z for z in canonical if z.a<4 and (z.mask | (1<<j))==15]
                        supply = p.triples[j]+sum(not z.extra for z in possible)
                        supply += min(k,sum(z.extra for z in possible))
                        if p.singles[j] and supply<3:
                            break
                    else:
                        found.add((p,sig))

    for groups in product(*sets):
        special = tuple(x for group in groups for x in group)
        dup = tuple(sum(x.repeat == i for x in special) for i in DIRS)
        if any(a+b > 2 for a,b in zip(e,dup)):
            continue
        budget = 10 - 6*k + sum(contribution(x) for x in special)
        if budget >= 0:
            complete(0, dup, special, budget)
    return sorted(found, key=repr)


def possible_single_shift(p, i, v, back, onward):
    # The three other neighbors of a uniquely reached endpoint have the complementary mask.
    candidates = [x for x in p.specials if x.mask == (FULL ^ (1<<i)) and x.a < 4]
    candidates += [Special(FULL ^ (1<<i), 0, -1)] * min(3, p.triples[i])
    normal_two = [Special(m, 0, -1) for m in (3,5,6,9,10,12)]
    next_tags = list(v.specials) + normal_two
    for j in DIRS:
        next_tags += [Special(1<<j,0,-1)] * min(3,v.singles[j])
        next_tags += [Special(FULL ^ (1<<j),0,-1)] * min(3,v.triples[j])
    for leaves in set(combinations(candidates, 3)):
        choices = []
        for y in leaves:
            possible = []
            for tag in set(next_tags):
                if tag.a != 4-y.a or has(tag.mask, back) or not has(tag.mask, onward):
                    continue
                if not tag.extra:
                    possible.append((tag, -1))
                    continue
                for j, c in enumerate(v.cycles):
                    if (tag.mask & c) == c and (not has(c,onward) or tag.repeat == onward):
                        possible.append((tag, j))
            choices.append(possible)
        for selected in product(*choices):
            used = [j for tag,j in selected if j >= 0]
            if len(set(used)) != len(used):
                continue
            counts = Counter(tag for tag,j in selected)
            if all(tag in normal_two or count <= next_tags.count(tag)
                   for tag,count in counts.items()):
                return True
    return False


def reduced_no_seven_204():
    families = ((), (3,), (3,3), (3,5), (3,12))
    blocks = [no_seven_profiles_204(c) for c in families]
    assert [len(block) for block in blocks] == [213,244,4,10,9]
    profiles = [p for block in blocks for p in block]
    alive, edges = reduce_profiles(profiles)
    assert len(alive) == 106
    for a in alive:
        p = profiles[a]
        for i in DIRS:
            if p.singles[i]:
                assert not any(possible_single_shift(p, i, profiles[b], j, nxt)
                               for b,j in edges[a,i] for nxt in DIRS if nxt != j)
    keep = [profiles[a] for a in sorted(alive) if not sum(profiles[a].singles)]
    alive, edges = reduce_profiles(keep)
    survivors = [keep[a] for a in sorted(alive)]
    assert len(survivors) == 32
    unusual = [p for p in survivors if any(x.w != 2 or x.extra == int(x.repeat >= 0)
                                          for x in p.specials)]
    assert len(unusual) == 1
    p = unusual[0]
    assert p.cycles == (3,) and p.duplicates == (0,0,1,1)
    assert set(p.specials) == {Special(15,1,2), Special(15,1,3)}
    assert not any(p.triples) and not p.fours
    return survivors


def hex_types_204(profiles):
    result = set()
    for p in profiles:
        if p.k != 1:
            continue
        fixed = list(p.specials)
        fixed += [Special(FULL ^ (1<<i),0,-1) for i in DIRS for _ in range(p.triples[i])]
        fixed += [Special(FULL,0,-1)] * p.fours
        margins = [27-int(i<2)-p.duplicates[i]-sum(has(x.mask,i) for x in fixed) for i in DIRS]
        for left,right in ((0,1),(1,0)):
            for a,b in ((2,3),(3,2)):
                dirs = (left,right,a,b)
                flags = tuple(sorted((sum(has(x.mask,k)<<j for j,k in enumerate(dirs)),x.extra,x.a)
                                     for x in fixed))
                result.add(AnchorType(flags,50-len(flags),tuple(margins[k] for k in dirs),(0,)*4,False))
    return sorted(result, key=lambda t: (t.fixed,t.margins))


NO_SEVEN_204_CERTIFICATE = (
    (4, -332), (7, -1912), (12, -2512), (13, 1688), (16, 416), (17, 1080), (19, -2512), (20, -416),
    (22, 5474), (23, -1699), (24, -268), (27, 448), (29, -416), (31, 32), (32, 448), (33, 1056),
    (35, -448), (36, -2512), (39, 416), (40, 2024), (42, -2776), (43, 2472), (44, -4840), (45, -2744),
    (46, -2328), (47, 8402), (48, -2615), (49, -2167), (50, -2615), (52, 11600), (54, -2689),
    (55, 3438), (56, -789), (57, 8422), (58, -2689), (59, -2273), (60, 9096), (61, -2112), (62, -35304),
    (63, 694), (64, 694), (65, 1538), (66, 674), (67, 674), (68, 9512), (75, -2534), (79, -2512),
    (92, 9096), (93, 18192), (94, 105912), (111, -112), (115, -112), (116, 336), (117, 784),
    (119, 1344), (121, -112), (131, -1880), (153, 536), (154, -268), (156, -264), (157, -264),
    (159, -264), (161, -264), (162, 2248), (163, 4760), (164, -1200), (165, 6336), (172, -264),
    (199, 664), (200, -332), (205, -104), (207, -104), (208, 312), (209, 728), (211, 1248), (214, -104),
    (223, -1912),
)


def check_204():
    assert 214 - 204 == 10 and 102 * 74 % 8 == 4
    counts = [(k,h) for k in range(4) for h in range(6)
              if 3*k+2*h <= 10 and abs(10-6*k-2*h) <= 20-6*k-4*h]
    assert counts == [(0,j) for j in range(6)] + [(1,j) for j in range(4)] + [(2,0),(2,1)]
    assert all((44+4*k+h) % 2 for k,h in ((0,5),(1,3),(2,1)))
    for cycles,limit in (((3,),2),((3,3),1),((3,5),1),((3,12),1)):
        assert max(max(p.singles) for p in no_seven_profiles_204(cycles))==limit
    survivors = reduced_no_seven_204()
    model = initial_model('000000', hex_types_204(survivors), no_seven=True)
    model.types = (tuple(t for t in model.types[0] if any(q and a==4 for mask,q,a in t.fixed)),) + model.types[1:]
    assert len(model.stars) == 195 and len(model.types[0]) == 1
    rows, rhs, variables = constraints(model, order=102, hex_horizontal=0)
    combined = [0] * variables
    target = 0
    for index, weight in NO_SEVEN_204_CERTIFICATE:
        target += rhs[index] * weight
        for col, v in rows[index].items():
            combined[col] += weight * v
    assert min(combined) >= 0 and target < 0
    assert (4*44*102) % 9 == 6
    print('204 edges: 32 no-seven profiles, exceptional hexagon excluded, 9-cycle residue 6.')


# Sparse coefficients for the single geodesic in Section 13. The third
# group refers to unordered pairs of lexicographically numbered words.
SPINE_SPHERES = {
    (3,3):1, (4,4):-1, (3,2):-3, (4,3):3, (1,2):-3,
    (2,3):4, (3,4):-3, (1,3):1, (0,3):3, (1,4):-3, (0,4):-1,
}
SPINE_OPPOSITES = {0:4, 3:4}
SPINE_EDGES = {
    (2,5):1, (2,9):1, (2,11):1, (2,7):1, (5,32):-4, (7,42):-4,
    (9,41):-4, (9,42):-4, (9,32):-4, (15,57):-4, (16,57):-4,
    (17,22):4, (17,57):-4, (17,27):4, (19,64):-4, (20,64):-4,
    (21,67):-4, (22,58):-1, (27,58):-1, (27,41):-4, (27,68):-4,
    (30,64):-4, (32,67):-4, (33,58):-1, (33,68):-4, (36,64):-4,
    (36,69):-4, (38,58):-1, (39,64):-4, (41,64):-4, (45,64):-4, (47,67):-4,
}


def check_unique_204():
    positions = range(5)
    edges = range(4)
    path = tuple(tuple(abs(i-j) for j in positions) for i in positions)
    adjacent = [tuple(min(4, d+1) for d in x) for x in path]
    links = [tuple(j for j in positions if abs(i-j)==1) for i in positions]
    bounds = (3, 1, 1, 3)
    words = []
    for x in product(range(5), repeat=5):
        if any(abs(x[i]-x[i+1])>1 or x[i]==x[i+1]<3 for i in edges):
            continue
        if any(x[i]+x[j]<abs(i-j) for i in positions for j in positions):
            continue
        h = min(x)
        if (h==0 and x not in path) or (h==1 and x not in adjacent) or (h==2 and x.count(2)!=1):
            continue
        words.append(x)
    index = {x:j for j,x in enumerate(words)}
    unique = {j for j,x in enumerate(words) if x in path or any(x[i]==x[i+1]==3 for i in (1,2))}

    def can_join(x, y):
        if any(abs(v-w)>1 or v==w<3 for v,w in zip(x,y)):
            return False
        if any(x[i]==x[i+1]==y[i]==y[i+1]==4 for i in edges):
            return False
        return x not in adjacent or y not in adjacent

    def parents(i, x):
        if x[i]<4:
            return {int(x[i]>0)}
        if x in (path[0],path[4]):
            return {1}
        if i in (0,4) and x==adjacent[4-i]:
            return {3}
        known = sum(x[j]==3 for j in links[i])
        minimum = max(known, 1+int(i in (0,4)))
        return set(range(minimum, known+5-len(links[i])))

    stars = []
    for n,x in enumerate(words):
        h = min(x)
        i = x.index(h)
        if h==0:
            ns = [index[path[j]] for j in links[i]] + [index[adjacent[i]]] * (4-len(links[i]))
            choices = (tuple(sorted(ns)),)
        else:
            candidates = [j for j,y in enumerate(words) if y not in path and can_join(x,y)]
            fixed = (index[path[i]],) if h==1 else ()
            low = [j for j in candidates if h<4 and words[j][i]<h]
            high = [j for j in candidates if j not in low]
            nr = int(1<h<4)
            choices = (tuple(sorted(fixed+s+t)) for s in combinations_with_replacement(low,nr)
                       for t in combinations_with_replacement(high,4-nr-len(fixed)))
        allowed = [parents(j,x) for j in positions]
        for ns in choices:
            if any(ns.count(j)>1 for j in set(ns)&unique):
                continue
            ys = [words[j] for j in ns]
            if any(sum(y[j]==v-1 for y in ys) not in allowed[j] for j,v in enumerate(x)):
                continue
            if any(sum(y[j]==y[j+1]==3 for y in ys)>bounds[j] for j in edges):
                continue
            if h==1 and any(y!=path[i] and (min(y)!=2 or y[i]!=2) for y in ys):
                continue
            stars.append((n,ns))
    stars = reflect_stars(stars)
    assert len(words)==70 and len(stars)==14189
    for n,ns in stars:
        x = words[n]
        cost = sum(SPINE_SPHERES.get((i,d),0) for i,d in enumerate(x))
        cost += sum(w for i,w in SPINE_OPPOSITES.items() if x[i]==x[i+1]==3)
        for j in ns:
            if n<j:
                cost += SPINE_EDGES.get((n,j),0)
            elif n>j:
                cost -= SPINE_EDGES.get((j,n),0)
        assert cost>=0
    target = sum((1,4,12,36,49)[d]*w for (i,d),w in SPINE_SPHERES.items())
    target += 3*sum(SPINE_OPPOSITES.values())
    assert target<0
    print('204 edges, girth seven: unique geodesic excluded;',len(stars),'stars, signed total',target)


LOW_SEED = {
    ('d', 2, 3):-1, ('H', 2):-2, ('d', 3, 3):2, ('d', 4, 3):2, ('e', 5, 9):-1,
    ('d', 1, 3):-1, ('H', 1):-2, ('e', 6, 10):-1, ('d', 0, 3):1, ('d', 3, 4):-1,
    ('d', 4, 4):-1, ('e', 11, 16):-3, ('e', 13, 17):-3, ('ct', (4, 3, 3, 3, 3)):-2, ('ct', (4, 3, 3, 3, 4)):2,
    ('e', 16, 20):-2, ('e', 16, 22):-2, ('e', 16, 23):-1, ('ct', (4, 3, 3, 4, 3)):2, ('e', 17, 19):-2,
    ('e', 17, 21):-2, ('e', 17, 23):-1, ('e', 18, 23):2,
}

LOW_CERTIFICATES = {
2: {
    ('d', 3, 1):-34, ('d', 4, 1):-14, ('d', 5, 3):24, ('d', 6, 3):24, ('d', 5, 2):9,
    ('e', 3, 13):35, ('e', 3, 16):-34, ('e', 3, 17):-34, ('d', 6, 2):9, ('e', 4, 18):35,
    ('e', 4, 21):-34, ('e', 4, 22):-34, ('d', 0, 2):-24, ('H', 2):27, ('d', 3, 3):-12,
    ('H', 3):18, ('H', 4):18, ('e', 5, 28):-12, ('e', 6, 25):24, ('e', 6, 27):24,
    ('e', 6, 28):-12, ('e', 7, 25):24, ('e', 7, 26):24, ('e', 7, 28):-12, ('H', 1):27,
    ('e', 9, 34):-12, ('e', 10, 31):24, ('e', 10, 33):24, ('e', 10, 34):-12, ('e', 11, 31):24,
    ('e', 11, 32):24, ('e', 11, 34):-12, ('e', 13, 45):33, ('e', 16, 46):-24, ('ct', (2, 3, 3, 3, 1)):-8,
    ('e', 18, 62):33, ('e', 21, 61):-24, ('d', 0, 3):-12, ('H', 0):165, ('d', 2, 4):-12,
    ('d', 4, 4):12, ('e', 23, 75):-21, ('e', 23, 95):-21, ('e', 24, 82):-21, ('e', 24, 102):-21,
    ('e', 25, 72):-12, ('e', 25, 73):-12, ('e', 25, 88):-12, ('e', 25, 108):-12, ('e', 25, 81):-12,
    ('e', 25, 94):-12, ('e', 25, 101):-12, ('e', 26, 76):36, ('e', 26, 83):36, ('e', 26, 89):36,
    ('e', 26, 103):36, ('e', 26, 73):-12, ('e', 26, 81):-12, ('e', 26, 88):-12, ('e', 26, 94):-12,
    ('e', 26, 101):-12, ('e', 26, 108):-12, ('e', 27, 77):36, ('e', 27, 84):36, ('e', 27, 90):36,
    ('e', 27, 97):36, ('e', 27, 72):-12, ('e', 27, 81):-12, ('e', 27, 88):-12, ('e', 27, 94):-12,
    ('e', 27, 101):-12, ('e', 27, 108):-12, ('d', 1, 4):-12, ('e', 29, 75):-21, ('e', 29, 109):-21,
    ('e', 30, 82):-21, ('e', 30, 116):-21, ('e', 31, 72):-12, ('e', 31, 73):-12, ('e', 31, 74):-12,
    ('e', 31, 88):-12, ('e', 31, 122):-12, ('e', 31, 81):-12, ('e', 31, 94):-12, ('e', 31, 115):-12,
    ('e', 32, 76):36, ('e', 32, 83):36, ('e', 32, 89):36, ('e', 32, 117):36, ('e', 32, 73):-12,
    ('e', 32, 74):-12, ('e', 32, 81):-12, ('e', 32, 88):-12, ('e', 32, 94):-12, ('e', 32, 115):-12,
    ('e', 32, 122):-12, ('e', 33, 77):36, ('e', 33, 84):36, ('e', 33, 90):36, ('e', 33, 111):36,
    ('e', 33, 72):-12, ('e', 33, 74):-12, ('e', 33, 81):-12, ('e', 33, 88):-12, ('e', 33, 94):-12,
    ('e', 33, 115):-12, ('e', 33, 122):-12, ('d', 5, 0):-75, ('e', 35, 75):-36, ('e', 35, 95):-36,
    ('e', 35, 109):-36, ('e', 35, 123):-54, ('e', 39, 78):-48, ('e', 39, 80):-72, ('e', 39, 124):-27,
    ('e', 40, 77):-99, ('e', 40, 78):-48, ('e', 40, 79):-72, ('e', 40, 80):-72, ('e', 40, 81):-72,
    ('e', 40, 76):-72, ('e', 41, 78):-48, ('e', 41, 79):-72, ('e', 41, 80):-72, ('e', 41, 81):-72,
    ('e', 41, 76):-72, ('e', 42, 77):-99, ('e', 42, 78):-48, ('e', 42, 79):-72, ('e', 42, 80):-72,
    ('e', 42, 81):-72, ('e', 43, 80):-72, ('e', 43, 79):-72, ('e', 43, 78):-48, ('ct', (3, 4, 4, 2, 4)):-12,
    ('e', 45, 71):12, ('e', 45, 72):12, ('e', 45, 98):12, ('e', 45, 99):12, ('e', 45, 112):12,
    ('e', 45, 113):12, ('e', 45, 127):12, ('e', 45, 128):12, ('e', 46, 71):12, ('e', 46, 73):12,
    ('e', 46, 98):12, ('e', 46, 100):12, ('e', 46, 112):12, ('e', 46, 114):12, ('e', 46, 127):12,
    ('e', 46, 129):12, ('e', 46, 124):-45, ('e', 48, 125):12, ('e', 49, 97):12, ('e', 49, 111):12,
    ('e', 49, 126):12, ('e', 50, 71):12, ('e', 50, 72):12, ('e', 50, 73):12, ('e', 50, 100):12,
    ('e', 50, 114):12, ('e', 50, 129):12, ('e', 50, 99):12, ('e', 50, 113):12, ('e', 50, 128):12,
    ('e', 50, 98):12, ('e', 50, 112):12, ('e', 50, 127):12, ('ct', (3, 4, 4, 3, 2)):12, ('d', 6, 0):-75,
    ('e', 51, 82):-36, ('e', 51, 102):-36, ('e', 51, 116):-36, ('e', 51, 124):-54, ('e', 54, 85):-48,
    ('e', 54, 86):-72, ('e', 54, 123):-27, ('e', 56, 83):-99, ('e', 56, 85):-48, ('e', 56, 86):-72,
    ('e', 56, 87):-72, ('e', 56, 88):-72, ('e', 56, 84):-72, ('e', 57, 83):-99, ('e', 57, 85):-48,
    ('e', 57, 86):-72, ('e', 57, 87):-72, ('e', 57, 88):-72, ('e', 58, 85):-48, ('e', 58, 86):-72,
    ('e', 58, 87):-72, ('e', 58, 88):-72, ('e', 58, 84):-72, ('e', 59, 87):-72, ('e', 59, 86):-72,
    ('e', 59, 85):-48, ('e', 61, 71):12, ('e', 61, 72):12, ('e', 61, 105):12, ('e', 61, 106):12,
    ('e', 61, 119):12, ('e', 61, 120):12, ('e', 61, 127):12, ('e', 61, 128):12, ('e', 61, 123):-45,
    ('e', 62, 71):12, ('e', 62, 73):12, ('e', 62, 105):12, ('e', 62, 107):12, ('e', 62, 119):12,
    ('e', 62, 121):12, ('e', 62, 127):12, ('e', 62, 129):12, ('e', 64, 103):12, ('e', 64, 117):12,
    ('e', 64, 125):12, ('e', 65, 126):12, ('e', 66, 71):12, ('e', 66, 72):12, ('e', 66, 73):12,
    ('e', 66, 107):12, ('e', 66, 121):12, ('e', 66, 129):12, ('e', 66, 106):12, ('e', 66, 120):12,
    ('e', 66, 128):12, ('e', 66, 105):12, ('e', 66, 119):12, ('e', 66, 127):12, ('ct', (4, 3, 3, 3, 4)):-114,
    ('e', 75, 125):9, ('e', 76, 123):63, ('e', 77, 102):27, ('e', 77, 116):27, ('e', 77, 124):36,
    ('ct', (4, 3, 3, 4, 3)):-114, ('e', 82, 126):9, ('e', 83, 95):27, ('e', 83, 109):27, ('e', 83, 123):36,
    ('e', 84, 124):63, ('e', 89, 123):45, ('e', 89, 127):-6, ('e', 89, 128):-18, ('e', 90, 124):45,
    ('e', 90, 127):-6, ('e', 90, 129):-18, ('e', 91, 127):-6, ('e', 91, 128):-18, ('e', 91, 129):-18,
    ('e', 91, 130):-18, ('e', 91, 126):-18, ('e', 91, 125):-18, ('e', 92, 127):-6, ('e', 92, 128):-18,
    ('e', 92, 129):-18, ('e', 92, 130):-18, ('e', 92, 125):-18, ('e', 93, 127):-6, ('e', 93, 128):-18,
    ('e', 93, 129):-18, ('e', 93, 130):-18, ('e', 93, 126):-18, ('e', 94, 128):-18, ('e', 94, 129):-18,
    ('e', 94, 127):-6, ('e', 95, 117):-27, ('e', 97, 116):27, ('e', 102, 111):-27, ('e', 103, 109):27,
    ('Hbound', 0):165, ('Hbound', 1):27, ('Hbound', 2):27, ('Hbound', 3):18, ('Hbound', 4):18,
},
3: {
    ('d', 3, 1):-3256, ('d', 4, 1):-3256, ('d', 5, 3):3400, ('d', 6, 3):3400, ('d', 7, 2):-144,
    ('d', 8, 2):-144, ('d', 0, 1):-1713, ('d', 7, 3):1221, ('d', 8, 3):1221, ('e', 1, 19):-243,
    ('e', 1, 25):-243, ('e', 2, 44):-243, ('e', 2, 50):-243, ('d', 5, 2):-2908, ('d', 6, 2):-2908,
    ('d', 2, 3):996, ('H', 2):149, ('d', 3, 3):1327, ('d', 4, 3):1327, ('d', 7, 4):-3319,
    ('d', 8, 4):-3319, ('e', 13, 71):-655, ('e', 13, 73):-655, ('e', 13, 74):-655, ('e', 13, 72):-655,
    ('e', 19, 71):-655, ('e', 19, 72):-655, ('e', 25, 73):-655, ('e', 25, 74):-655, ('d', 1, 3):996,
    ('H', 1):149, ('e', 38, 91):-655, ('e', 38, 93):-655, ('e', 38, 94):-655, ('e', 38, 92):-655,
    ('e', 44, 91):-655, ('e', 44, 92):-655, ('e', 50, 93):-655, ('e', 50, 94):-655, ('e', 55, 111):1624,
    ('e', 60, 135):-3400, ('e', 63, 144):1624, ('e', 68, 164):-3400, ('H', 0):1561, ('d', 2, 4):-395,
    ('e', 71, 191):-150, ('e', 71, 199):-1167, ('e', 71, 273):-1167, ('e', 71, 299):-1018, ('e', 71, 323):-1167,
    ('e', 71, 317):-2027, ('e', 72, 220):2513, ('e', 72, 226):2513, ('e', 72, 266):2513, ('e', 72, 268):2513,
    ('e', 72, 270):2513, ('e', 72, 272):2513, ('e', 72, 292):2513, ('e', 72, 298):2513, ('e', 72, 199):-1167,
    ('e', 72, 323):-1167, ('e', 73, 187):-150, ('e', 73, 205):-1167, ('e', 73, 277):-1167, ('e', 73, 303):-1167,
    ('e', 73, 329):-1018, ('e', 73, 289):-2027, ('e', 74, 244):2513, ('e', 74, 254):2513, ('e', 74, 266):2513,
    ('e', 74, 267):2513, ('e', 74, 274):2513, ('e', 74, 275):2513, ('e', 74, 316):2513, ('e', 74, 326):2513,
    ('e', 74, 205):-1167, ('e', 74, 303):-1167, ('e', 75, 185):-1877, ('e', 76, 195):-2569, ('e', 77, 203):-2569,
    ('e', 78, 262):915, ('e', 78, 264):794, ('e', 78, 199):-907, ('e', 78, 205):-907, ('e', 78, 215):56,
    ('e', 78, 239):177, ('e', 78, 331):-738, ('e', 78, 311):177, ('e', 78, 306):-738, ('e', 78, 287):56,
    ('e', 79, 185):-1877, ('e', 79, 199):-85, ('e', 79, 205):-907, ('e', 79, 209):-2177, ('e', 79, 273):-85,
    ('e', 79, 299):-85, ('e', 79, 306):-738, ('e', 79, 329):-85, ('e', 79, 203):-2569, ('e', 79, 195):-981,
    ('e', 79, 295):-981, ('e', 80, 306):-738, ('e', 80, 205):-907, ('e', 80, 329):-85, ('e', 81, 239):177,
    ('e', 81, 270):1485, ('e', 81, 271):1485, ('e', 81, 274):1485, ('e', 81, 275):1485, ('e', 81, 278):1485,
    ('e', 81, 279):1485, ('e', 81, 316):1485, ('e', 81, 321):1485, ('e', 81, 326):1485, ('e', 81, 331):1485,
    ('e', 81, 244):1485, ('e', 81, 262):177, ('e', 81, 263):177, ('e', 81, 311):177, ('e', 81, 249):1485,
    ('e', 81, 254):1485, ('e', 81, 259):1485, ('e', 81, 324):1093, ('e', 81, 199):-85, ('e', 81, 203):-2569,
    ('e', 81, 205):-907, ('e', 81, 209):-2177, ('e', 81, 299):-85, ('e', 81, 306):-738, ('e', 82, 262):4371,
    ('e', 82, 270):4194, ('e', 82, 278):4194, ('e', 82, 205):-907, ('e', 82, 239):177, ('e', 82, 311):177,
    ('e', 82, 274):4194, ('e', 82, 306):-738, ('e', 83, 185):-1877, ('e', 83, 199):-907, ('e', 83, 205):-85,
    ('e', 83, 209):-2177, ('e', 83, 277):-85, ('e', 83, 299):-85, ('e', 83, 329):-85, ('e', 83, 331):-738,
    ('e', 83, 203):-981, ('e', 83, 327):-981, ('e', 83, 195):-2569, ('e', 84, 215):177, ('e', 84, 270):1485,
    ('e', 84, 272):1485, ('e', 84, 274):1485, ('e', 84, 276):1485, ('e', 84, 278):1485, ('e', 84, 280):1485,
    ('e', 84, 292):1485, ('e', 84, 298):1485, ('e', 84, 302):1485, ('e', 84, 306):1485, ('e', 84, 220):1485,
    ('e', 84, 264):177, ('e', 84, 265):177, ('e', 84, 287):177, ('e', 84, 226):1485, ('e', 84, 230):1485,
    ('e', 84, 234):1485, ('e', 84, 294):1093, ('e', 84, 195):-2569, ('e', 84, 199):-907, ('e', 84, 205):-85,
    ('e', 84, 209):-2177, ('e', 84, 323):-149, ('e', 84, 329):-85, ('e', 84, 331):-738, ('e', 85, 331):-738,
    ('e', 85, 199):-907, ('e', 85, 299):-85, ('e', 86, 264):4371, ('e', 86, 274):4194, ('e', 86, 278):4194,
    ('e', 86, 199):-907, ('e', 86, 215):177, ('e', 86, 270):4194, ('e', 86, 331):-738, ('e', 86, 287):177,
    ('e', 87, 185):-1877, ('e', 87, 199):-85, ('e', 87, 205):-85, ('e', 87, 277):-85, ('e', 87, 329):-85,
    ('e', 87, 273):-85, ('e', 87, 299):-85, ('e', 87, 203):-981, ('e', 87, 327):-981, ('e', 87, 195):-981,
    ('e', 87, 295):-981, ('e', 88, 205):-85, ('e', 88, 226):1485, ('e', 88, 294):1093, ('e', 88, 270):1485,
    ('e', 88, 272):1485, ('e', 88, 298):1485, ('e', 88, 329):-85, ('e', 89, 199):-85, ('e', 89, 254):1485,
    ('e', 89, 324):1093, ('e', 89, 274):1485, ('e', 89, 275):1485, ('e', 89, 326):1485, ('e', 89, 299):-85,
    ('d', 1, 4):-395, ('e', 91, 191):-150, ('e', 91, 199):-1167, ('e', 91, 273):-1167, ('e', 91, 351):-1018,
    ('e', 91, 375):-1167, ('e', 91, 369):-2027, ('e', 92, 220):2513, ('e', 92, 226):2513, ('e', 92, 266):2513,
    ('e', 92, 268):2513, ('e', 92, 270):2513, ('e', 92, 272):2513, ('e', 92, 344):2513, ('e', 92, 350):2513,
    ('e', 92, 199):-1167, ('e', 92, 375):-1167, ('e', 93, 187):-150, ('e', 93, 205):-1167, ('e', 93, 277):-1167,
    ('e', 93, 355):-1167, ('e', 93, 381):-1018, ('e', 93, 341):-2027, ('e', 94, 244):2513, ('e', 94, 254):2513,
    ('e', 94, 266):2513, ('e', 94, 267):2513, ('e', 94, 274):2513, ('e', 94, 275):2513, ('e', 94, 368):2513,
    ('e', 94, 378):2513, ('e', 94, 205):-1167, ('e', 94, 355):-1167, ('e', 95, 185):-1877, ('e', 96, 195):-2569,
    ('e', 97, 203):-2569, ('e', 98, 262):915, ('e', 98, 264):794, ('e', 98, 199):-907, ('e', 98, 205):-907,
    ('e', 98, 215):56, ('e', 98, 239):177, ('e', 98, 383):-738, ('e', 98, 363):177, ('e', 98, 358):-738,
    ('e', 98, 339):56, ('e', 99, 185):-1877, ('e', 99, 199):-85, ('e', 99, 205):-907, ('e', 99, 209):-1653,
    ('e', 99, 273):-85, ('e', 99, 351):-85, ('e', 99, 358):-738, ('e', 99, 381):-85, ('e', 99, 203):-2569,
    ('e', 99, 195):-981, ('e', 99, 347):-981, ('e', 100, 358):-738, ('e', 100, 205):-907, ('e', 100, 381):-85,
    ('e', 101, 239):177, ('e', 101, 270):1485, ('e', 101, 271):1485, ('e', 101, 274):1485, ('e', 101, 275):1485,
    ('e', 101, 278):1485, ('e', 101, 279):1485, ('e', 101, 368):1485, ('e', 101, 373):1485, ('e', 101, 378):1485,
    ('e', 101, 383):1485, ('e', 101, 244):1485, ('e', 101, 262):177, ('e', 101, 263):177, ('e', 101, 363):177,
    ('e', 101, 249):1485, ('e', 101, 254):1485, ('e', 101, 259):1485, ('e', 101, 376):569, ('e', 101, 199):-85,
    ('e', 101, 203):-2569, ('e', 101, 205):-907, ('e', 101, 209):-1653, ('e', 101, 351):-85, ('e', 101, 358):-738,
    ('e', 102, 262):4371, ('e', 102, 270):4194, ('e', 102, 278):4194, ('e', 102, 205):-907, ('e', 102, 239):177,
    ('e', 102, 363):177, ('e', 102, 274):4194, ('e', 102, 358):-738, ('e', 103, 185):-1877, ('e', 103, 199):-907,
    ('e', 103, 205):-85, ('e', 103, 209):-1653, ('e', 103, 277):-85, ('e', 103, 351):-85, ('e', 103, 381):-85,
    ('e', 103, 383):-738, ('e', 103, 203):-981, ('e', 103, 379):-981, ('e', 103, 195):-2569, ('e', 104, 215):177,
    ('e', 104, 270):1485, ('e', 104, 272):1485, ('e', 104, 274):1485, ('e', 104, 276):1485, ('e', 104, 278):1485,
    ('e', 104, 280):1485, ('e', 104, 344):1485, ('e', 104, 350):1485, ('e', 104, 354):1485, ('e', 104, 358):1485,
    ('e', 104, 220):1485, ('e', 104, 264):177, ('e', 104, 265):177, ('e', 104, 339):177, ('e', 104, 226):1485,
    ('e', 104, 230):1485, ('e', 104, 234):1485, ('e', 104, 346):569, ('e', 104, 195):-2569, ('e', 104, 199):-907,
    ('e', 104, 205):-85, ('e', 104, 209):-1653, ('e', 104, 381):-85, ('e', 104, 383):-738, ('e', 105, 383):-738,
    ('e', 105, 199):-907, ('e', 105, 351):-85, ('e', 106, 264):4371, ('e', 106, 274):4194, ('e', 106, 278):4194,
    ('e', 106, 199):-907, ('e', 106, 215):177, ('e', 106, 270):4194, ('e', 106, 383):-738, ('e', 106, 339):177,
    ('e', 107, 185):-1877, ('e', 107, 199):-85, ('e', 107, 205):-85, ('e', 107, 277):-85, ('e', 107, 381):-85,
    ('e', 107, 273):-85, ('e', 107, 351):-85, ('e', 107, 203):-981, ('e', 107, 379):-981, ('e', 107, 195):-981,
    ('e', 107, 347):-981, ('e', 108, 205):-85, ('e', 108, 226):1485, ('e', 108, 346):1093, ('e', 108, 270):1485,
    ('e', 108, 272):1485, ('e', 108, 350):1485, ('e', 108, 381):-85, ('e', 109, 199):-85, ('e', 109, 254):1485,
    ('e', 109, 376):1093, ('e', 109, 274):1485, ('e', 109, 275):1485, ('e', 109, 378):1485, ('e', 109, 351):-85,
    ('d', 5, 0):-2617, ('e', 111, 177):-603, ('e', 111, 210):2890, ('e', 111, 282):-603, ('e', 111, 334):-603,
    ('e', 111, 386):-603, ('e', 120, 178):-64, ('e', 120, 387):-588, ('e', 122, 203):-972, ('e', 123, 199):-822,
    ('e', 123, 205):-822, ('e', 123, 408):-822, ('e', 123, 414):-673, ('e', 124, 203):-972, ('e', 125, 205):-822,
    ('e', 125, 414):-673, ('e', 128, 199):-822, ('e', 128, 209):-822, ('e', 128, 408):-822, ('e', 128, 418):-822,
    ('e', 128, 235):-1570, ('ct', (3, 4, 4, 2, 4)):-2268, ('e', 131, 185):5715, ('e', 131, 187):2185, ('e', 131, 195):2185,
    ('e', 131, 404):-2185, ('e', 131, 394):1345, ('e', 132, 187):4035, ('e', 132, 288):4035, ('e', 132, 294):4035,
    ('e', 132, 340):4035, ('e', 132, 346):4035, ('e', 132, 195):4035, ('e', 132, 404):-2185, ('e', 135, 178):-64,
    ('e', 135, 205):-1082, ('e', 135, 303):-1316, ('e', 135, 355):-1316, ('e', 135, 414):-1606, ('e', 135, 387):-588,
    ('e', 140, 199):-822, ('e', 140, 209):-822, ('e', 140, 408):-673, ('e', 140, 418):-822, ('e', 141, 292):2578,
    ('e', 141, 298):2578, ('e', 141, 302):2578, ('e', 141, 306):2578, ('e', 141, 344):2578, ('e', 141, 350):2578,
    ('e', 141, 354):2578, ('e', 141, 358):2578, ('e', 141, 199):-822, ('e', 141, 209):-822, ('e', 141, 408):-822,
    ('e', 141, 418):-822, ('e', 142, 191):616, ('e', 142, 203):616, ('e', 142, 412):616, ('e', 142, 400):616,
    ('e', 143, 298):2578, ('e', 143, 350):2578, ('d', 6, 0):-2617, ('e', 144, 178):-603, ('e', 144, 236):2890,
    ('e', 144, 308):-603, ('e', 144, 360):-603, ('e', 144, 387):-603, ('e', 147, 177):-64, ('e', 147, 386):-588,
    ('e', 155, 195):-972, ('e', 156, 199):-822, ('e', 156, 205):-822, ('e', 156, 408):-673, ('e', 156, 414):-822,
    ('e', 159, 205):-822, ('e', 159, 209):-822, ('e', 159, 414):-822, ('e', 159, 418):-822, ('e', 159, 261):-1570,
    ('e', 160, 195):-972, ('e', 161, 199):-822, ('e', 161, 408):-673, ('ct', (3, 4, 4, 4, 2)):-2268, ('e', 164, 177):-64,
    ('e', 164, 199):-1082, ('e', 164, 323):-1167, ('e', 164, 375):-1316, ('e', 164, 408):-1606, ('e', 164, 386):-588,
    ('e', 165, 185):5715, ('e', 165, 191):2185, ('e', 165, 203):2185, ('e', 165, 412):-2185, ('e', 165, 394):1345,
    ('e', 167, 191):4035, ('e', 167, 314):4035, ('e', 167, 324):4035, ('e', 167, 366):4035, ('e', 167, 376):4035,
    ('e', 167, 203):4035, ('e', 167, 412):-2185, ('e', 171, 205):-822, ('e', 171, 209):-822, ('e', 171, 414):-673,
    ('e', 171, 418):-822, ('e', 172, 316):2578, ('e', 172, 321):2578, ('e', 172, 326):2578, ('e', 172, 331):2578,
    ('e', 172, 368):2578, ('e', 172, 373):2578, ('e', 172, 378):2578, ('e', 172, 383):2578, ('e', 172, 205):-822,
    ('e', 172, 209):-822, ('e', 172, 414):-822, ('e', 172, 418):-822, ('e', 175, 187):616, ('e', 175, 195):616,
    ('e', 175, 404):616, ('e', 175, 396):616, ('e', 176, 326):2578, ('e', 176, 378):2578, ('ct', (4, 3, 3, 3, 3)):-3774,
    ('d', 0, 4):292, ('ct', (4, 3, 3, 3, 4)):1308, ('e', 210, 311):-347, ('e', 210, 363):-347, ('ct', (4, 3, 3, 4, 3)):1308,
    ('e', 236, 287):-347, ('e', 236, 339):-347, ('e', 262, 386):758, ('e', 262, 400):2766, ('e', 263, 386):758,
    ('e', 263, 408):-1082, ('e', 264, 387):758, ('e', 264, 396):2766, ('e', 265, 387):758, ('e', 265, 414):-1082,
    ('e', 267, 408):-149, ('e', 268, 414):-149, ('e', 269, 408):-149, ('e', 269, 414):-149, ('e', 270, 418):-1419,
    ('e', 272, 400):1831, ('e', 272, 414):-149, ('e', 272, 418):-1419, ('e', 272, 412):1831, ('e', 273, 414):-149,
    ('e', 274, 418):-1419, ('e', 275, 396):1831, ('e', 275, 408):-149, ('e', 275, 418):-1419, ('e', 275, 404):1831,
    ('e', 277, 408):-149, ('e', 278, 404):1831, ('e', 278, 412):1831, ('e', 278, 394):2989, ('e', 278, 414):673,
    ('e', 278, 396):1831, ('e', 278, 408):673, ('e', 278, 400):1831, ('e', 278, 402):673, ('e', 279, 396):2111,
    ('e', 279, 414):673, ('e', 280, 400):2111, ('e', 280, 408):673, ('e', 282, 363):-496, ('e', 287, 381):-933,
    ('e', 287, 360):496, ('e', 288, 378):-1569, ('e', 288, 383):-3792, ('e', 289, 378):-1569, ('e', 289, 383):-3792,
    ('e', 292, 383):-149, ('e', 293, 383):-149, ('e', 294, 378):-1569, ('e', 294, 383):-1569, ('e', 295, 378):-1569,
    ('e', 298, 366):1569, ('e', 298, 369):1569, ('e', 298, 376):1569, ('e', 298, 379):1569, ('e', 299, 363):933,
    ('e', 302, 383):-149, ('e', 303, 383):-149, ('e', 306, 376):1569, ('e', 306, 373):149, ('e', 306, 375):149,
    ('e', 306, 369):3792, ('e', 306, 371):149, ('e', 306, 366):3792, ('e', 306, 368):149, ('e', 308, 339):-496,
    ('e', 311, 351):-933, ('e', 311, 334):496, ('e', 314, 350):-1569, ('e', 314, 358):-3792, ('e', 316, 358):-149,
    ('e', 317, 350):-1569, ('e', 317, 358):-3792, ('e', 319, 358):-149, ('e', 321, 358):-149, ('e', 323, 358):-149,
    ('e', 324, 350):-1569, ('e', 324, 358):-1569, ('e', 326, 340):1569, ('e', 326, 341):1569, ('e', 326, 346):1569,
    ('e', 326, 347):1569, ('e', 327, 350):-1569, ('e', 329, 339):933, ('e', 331, 346):1569, ('e', 331, 354):149,
    ('e', 331, 355):149, ('e', 331, 340):3792, ('e', 331, 341):3792, ('e', 331, 345):149, ('e', 331, 344):149,
    ('Hbound', 0):1561, ('Hbound', 1):149, ('Hbound', 2):149,
}
}


def low_root_model(fours):
    """Known distance words from a root on exactly one heptagon and its four neighbors."""
    anchors = ((0,1,1,1,1),) + tuple((1,)+tuple(2*int(i!=j) for j in DIRS) for i in DIRS)
    linked = ((1,2,3,4),(0,),(0,),(0,),(0,))
    counts = Counter(anchors)
    for i in DIRS:
        counts[(2,)+tuple(1 if i==j else 3 for j in DIRS)] = 3
        counts[(3,)+tuple(2 if i==j else 4 for j in DIRS)] = 9-int(i>=2)
    opposite = ((3,4,4,2,3),(3,4,4,3,2))
    counts.update(opposite)
    counts[(4,3,3,3,4)] = 4-fours
    counts[(4,3,3,4,3)] = 4-fours
    counts[(4,3,3,3,3)] = fours
    ordinary_pairs = {(4,)+tuple(3 if has(m,i) else 4 for i in DIRS) for m in (3,5,6,9,10,12)}
    words = sorted(set(counts) | ordinary_pairs)
    index = {w:i for i,w in enumerate(words)}
    unique = {index[w] for w,n in counts.items() if n==1}
    bounds = (0,0,1,1)
    def adjacent(x,y):
        if any(abs(a-b)>1 or a==b<3 for a,b in zip(x,y)):
            return False
        return x[0]!=4 or y[0]!=4 or all(x[j]!=4 or y[j]!=4 for j in range(1,5))
    stars = []
    for i,x in enumerate(words):
        candidates = [j for j,y in enumerate(words) if adjacent(x,y)]
        h = x[0]
        if h==0:
            neighborhoods = (tuple(index[w] for w in anchors[1:]),)
        elif h<4:
            lower = [j for j in candidates if words[j][0]==h-1]
            upper = [j for j in candidates if words[j][0]==h+1]
            between = (index[opposite[1-opposite.index(x)]],) if x in opposite else ()
            neighborhoods = (tuple(sorted((p,)+between+rest)) for p in lower
                             for rest in combinations_with_replacement(upper,3-len(between)))
        else:
            a = x[1:].count(3)
            lower = [j for j in candidates if words[j][0]==3]
            outer = [j for j in candidates if words[j][0]==4]
            neighborhoods = (tuple(sorted(p+t)) for p in combinations_with_replacement(lower,a)
                             for t in combinations_with_replacement(outer,4-a))
        for ns in neighborhoods:
            if any(ns.count(j)>1 for j in set(ns)&unique):
                continue
            ys = [words[j] for j in ns]
            if any(sum(y[k]==d-1 for y in ys) not in ({int(d>0)} if d<4 else {2,3,4})
                   for k,d in enumerate(x)):
                continue
            if any(sum(y[0]==y[k+1]==3 for y in ys)>bounds[k] for k in DIRS):
                continue
            stars.append((i,ns))
    common = {(0,i+1):(bound,bound) for i,bound in enumerate(bounds)}
    return LayerModel(words,reflect_stars(stars),anchors,linked,(),(),common),counts,opposite


def check_parent_directions(model):
    keep = []
    for n,ns in model.stars:
        x = model.words[n]
        for i,v in enumerate(x):
            if v!=4:
                continue
            parents = sum(model.words[j][i]==3 for j in ns)
            known = sum(x[j]==3 for j in model.linked[i])
            if parents<2 or not known<=parents<=known+4-len(model.linked[i]):
                break
        else:
            keep.append((n,ns))
    model.stars = reflect_stars(keep)


def low_certificate(model,counts,fours,weights,final):
    def wt(*key):
        return weights.get(key,0)
    target = weights.get('count',0)*102
    target += sum(wt('ct',w)*number for w,number in counts.items())
    for i in range(len(model.anchors)):
        target += sum(wt('d',i,d)*v for d,v in enumerate((1,4,12,36,49)))
        lo,hi = (1,1) if i<3 else (1+int(fours==2),2) if i<5 else (1,4)
        assert wt('Hbound',i)>=0 and wt('Hbound',i)>=wt('H',i)
        target += 2*lo*wt('H',i)+2*(hi-lo)*wt('Hbound',i)
    for e,(lo,hi) in model.opposite.items():
        assert wt('zmax',e)>=0 and wt('zmax',e)>=wt('z',e)
        target += lo*wt('z',e)+(hi-lo)*wt('zmax',e)
    remain = []
    for n,ns in model.stars:
        x = model.words[n]
        cost = weights.get('count',0)+wt('ct',x[:5])
        cost += sum(wt('d',i,v) for i,v in enumerate(x))
        cost += sum(wt('H',i)*sum(model.words[j][i]==3 for j in ns) for i,v in enumerate(x) if v==3)
        cost += sum(wt('z',(i,k)) for i,k in model.opposite if x[i]==x[k]==3)
        cost += sum(wt('e',n,j) if n<j else -wt('e',j,n) for j in ns if j!=n)
        assert cost>=0
        if cost==0:
            remain.append((n,ns))
    if final:
        assert target<0
    else:
        assert target==0
        model.stars = remain
    return target


def check_low_204():
    for f in (2,3):
        model,counts,opposite = low_root_model(f)
        check_parent_directions(model)
        if f==3:
            low_certificate(model,counts,f,LOW_SEED,False)
        mid = lambda direction: (2,)+tuple(1 if i==direction else 3 for i in DIRS)
        path = [(opposite[0],{}),(opposite[1]+(1,),{5:(1,3)})]
        if f==3:
            path.extend([(mid(2)+(1,2),{3:(1,2),5:(1,3)}),
                         (mid(3)+(2,1,3),{4:(1,2),6:(1,3)})])
        for distances,common in path:
            model = attach(model,distances,(0,0,1,4),common,{})
            check_parent_directions(model)
        target = low_certificate(model,counts,f,LOW_CERTIFICATES[f],True)
        assert (len(model.stars),target)=={2:(37184,-120),3:(49836,-2354)}[f]
        print('204 edges, girth seven: root on one heptagon excluded;',f,'four-parent vertices, signed total',target)


FOUR_ARM_COUNT = 70
FOUR_ARM_SPHERES = {(3, 2): -1932, (4, 3): 1715, (1, 3): 1210, (2, 2): -143, (3, 3): -84, (4, 4): -124, (0, 2): -2537, (1, 2): -2451, (2, 3): 1629, (3, 4): -1753, (0, 3): 1267, (2, 4): -210}
# Each row gives a degree coefficient and fourteen parent coefficients.
FOUR_ARM_WEIGHTS = (
    (-204, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (-46, 0, 111, 0, 0, 0, 91, 0, 0, 91, 0, 0, 91, 0, 0),
    (-41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (70, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1448),
    (70, 0, 0, 0, 0, 0, 0, -1277, 0, 0, 0, 1448, 0, 0, 1448),
    (70, 0, 0, 0, 0, 0, 0, -221, 0, 0, 0, 0, 0, 0, 0),
    (70, 0, 0, 0, 0, 0, 0, 0, -25, 0, 0, -25, 0, 0, 0),
    (70, 0, 0, 0, 0, 0, 0, 0, -1890, 0, 0, 0, 0, 0, 0),
    (-46, 111, 0, 0, 0, 0, 0, 120, 0, 0, 120, 0, 0, 120, 0),
    (702, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (65, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (-89, 155, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (511, -445, 0, 0, 0, 0, 192, 0, 0, 0, -247, 0, 0, -247, 0),
    (511, -445, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -131),
    (65, 0, 0, 0, 0, 0, -201, 0, 0, 0, -434, 0, 0, 0, 0),
    (65, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -464, 0, 0, 0),
    (-609, 675, 0, 0, 0, 0, -280, 0, 0, 0, 0, 0, 0, 0, 0),
    (511, -445, 0, 0, 0, 0, 0, -157, 0, 0, -157, 0, 0, -157, 0),
    (511, -445, 0, 0, 0, 0, 0, -247, 0, 0, -247, 0, 0, 0, 192),
    (65, 0, 0, 0, 0, 0, 0, -403, 0, 0, -403, 0, 0, 0, 0),
    (65, 0, 0, 0, 0, 0, 0, -434, 0, 0, 0, -201, 0, 0, 0),
    (-609, 675, 0, 0, 0, 0, 0, -450, 0, 0, 0, 0, 0, 0, 0),
    (-609, 675, 0, 0, 0, 0, 0, 0, -280, 0, 0, 0, 0, 0, 0),
    (-1316, 1381, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (1518, 0, -1246, 0, -984, 0, 0, 0, -969, 0, 0, 0, 0, 0, 0),
    (1518, -1734, -1260, 0, 0, 0, 0, -1874, 0, 0, 0, 0, 0, 0, 0),
    (508, 798, 985, 0, 537, 0, -496, 0, -310, 0, 351, 0, 0, -847, 0),
    (346, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (508, -643, 1294, 0, 114, 0, -74, 0, 0, 0, 41, 0, 0, -1555, 0),
    (508, -529, 0, 0, 0, 0, -122, 0, 0, 0, 0, 0, 0, 0, 0),
    (346, -936, -366, 0, -538, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (508, 0, 0, 0, 1335, 0, 0, 1335, 0, 0, -1832, 0, 0, -1832, 0),
    (508, 0, -607, 0, 1335, 0, 0, 78, 0, 0, -1591, 0, 0, 0, -37),
    (346, -366, -366, 0, 0, 0, 0, 0, 0, 0, -1277, 0, 0, 0, 0),
    (346, -33, -1473, 0, -334, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (346, -1125, -1304, 0, -714, 0, 0, -536, 0, 0, 0, 0, 0, 0, 0),
    (913, 319, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (159, 0, 0, 0, 1072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (617, 615, 0, 0, 0, 0, 0, 296, 0, 0, 0, 0, 0, 0, 0),
    (216, 0, 0, 0, 1016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (159, 0, 0, 0, 1072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 1220, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (-397, 0, 0, 0, 1629, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (421, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (421, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (211, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 89, 0),
    (421, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (211, 0, 0, 0, 0, 0, 0, 0, 0, 0, 89, 0, 0, 0, 0),
    (55, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (421, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (309, 0, 0, 0, 0, 240, 0, 0, 0, 0, 0, 0, 0, 0, 240),
    (55, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 177, 0, 0, 177),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (-525, 121, 0, 0, 359, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (1232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (617, 0, 0, 0, 615, 0, 296, 0, 0, 0, 0, 0, 0, 0, 0),
    (216, 1016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (159, 1072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (159, 1072, 0, 0, 0, 0, 0, 0, 0, 0, -57, 0, 0, 0, 57),
    (216, 0, 0, 0, 1016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 1204, 0, 0, 15, 0, 0, -471, -219, 0, 0, -537, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (446, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 103),
    (421, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (446, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 103),
    (55, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 177, 0, 0, 177),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (421, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (421, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (55, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (446, 0, 0, 0, 0, 0, 0, 0, 103, 0, 0, 103, 0, 0, 103),
    (446, 0, 0, 0, 0, 0, 0, 0, 103, 0, 0, 103, 0, 0, 0),
    (446, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 103),
    (421, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (421, -121, 0, 0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 128),
    (55, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 177, 0, 0, 177),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (55, -101, 0, 0, 0, 0, 0, -423, 0, 0, 0, 177, 0, 0, 177),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (-1160, 0, 0, 0, 1115, 0, 0, 0, 953, 0, 0, 953, 0, 0, 0),
    (-290, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (70, 0, 0, 0, 0, 0, 1448, 0, 0, 1448, 0, 0, 0, -1277, 0),
    (70, 0, 0, 0, 0, 0, -25, 0, 0, -25, 0, 0, 0, 0, 0),
    (70, 0, 0, 0, 0, 0, 1448, 0, 0, 0, 0, 0, 0, 0, 0),
    (70, 0, 0, 0, 0, 0, -25, 0, 0, 0, -196, 0, 0, 0, 0),
    (70, 0, 0, 0, 0, 0, -1890, 0, 0, 0, 0, 0, 0, 0, 0),
    (913, 0, 0, 0, 0, 0, 0, 319, 0, 0, 0, 0, 0, 0, 0),
    (159, 0, 1072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (216, 0, 1016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 1220, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (617, 0, 615, 0, 296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (159, 0, 0, 0, 0, 0, 0, 1072, 0, 0, 0, 0, 0, 0, 0),
    (-397, 0, 1629, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (913, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 319, 0),
    (216, 0, 1016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (617, 0, 0, 296, 0, 0, 0, 0, 0, 0, 615, 0, 0, 0, 0),
    (159, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1072, 0, 0, 0, 0),
    (216, 0, 1016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (159, 0, 1016, 0, 0, 0, 57, 0, 0, 0, 57, 0, 0, -57, 0),
    (12, 0, 1220, 0, -690, 0, -537, 0, 0, 0, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (421, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (421, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (309, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (55, 0, 0, 0, 0, 0, 177, 0, 0, 177, 0, 0, 0, 0, 0),
    (55, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (309, 0, 0, 240, 0, 0, 240, 0, 0, 0, 0, 0, 0, 0, 0),
    (309, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (-525, 0, 479, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (446, 0, 0, 0, 0, 0, 0, 0, 0, 103, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (421, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (446, 0, 0, 0, 0, 0, 0, 0, 0, 103, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (55, 0, 0, 0, 0, 0, 177, 0, 0, 177, 0, 0, 0, 0, 0),
    (421, 0, -121, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 25, 0),
    (421, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (55, 0, 0, 0, 0, 0, 177, 0, 0, 177, 0, 0, 0, 0, 0),
    (446, 0, 0, 0, 0, 0, 103, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (55, 0, -101, 177, 0, 0, 177, 0, 0, 0, 0, 0, 0, -423, 0),
    (55, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (-1160, 0, 0, 953, 0, 0, 953, 0, 0, 0, 1115, 0, 0, 0, 0),
    (12, 0, 0, 944, 0, 0, 944, 0, 0, 944, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (369, 0, 0, 587, 0, 128, 587, 0, 128, 2810, 0, 0, 0, 0, 0),
    (854, 0, 0, 55, 0, 175, 55, 0, 175, 0, 0, 0, 0, 0, 0),
    (393, 0, 0, 0, 0, 0, 0, 0, 0, 2223, -311, 0, 0, 0, 563),
    (361, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (901, 0, 0, 55, 0, 128, 55, 0, 128, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 349, 0, 0, 349, 0, 0, 0, 0, 0, 0, 0),
    (82, 0, 0, 311, 0, 0, 311, 0, 0, 947, 0, 0, 0, 0, 2150),
    (393, 0, 0, 0, 0, 0, 0, 0, 0, 636, 0, 0, 0, 0, 0),
    (-322, 0, 0, 45, 0, 36, 45, 0, 36, 3212, 0, 0, 0, 0, 288),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (854, 0, 0, 102, 0, 128, 102, 0, 128, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 349, 0, 0, 349, 0, 0, 0, 0, 0, 0, 0, 0),
    (-143, 0, 0, 536, 155, 536, 536, 155, 536, 0, 78, 0, 0, 78, 0),
    (393, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 563),
    (-290, 0, 0, 0, 0, 651, 0, 0, 651, 0, 224, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (-322, 0, 0, -8, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0),
    (1347, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (633, 0, 0, 0, 0, 0, 714, 0, 0, 714, 0, 0, 0, 0, 0),
    (1347, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (684, 0, 0, 0, 656, 0, 664, 0, 0, 0, 0, 0, 0, 0, 0),
    (765, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 582, 0, 0, 582),
    (202, 0, 0, 0, 0, 431, 0, 0, 0, 0, 0, 1145, 0, 0, 0),
    (633, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 714),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1335),
    (1340, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 8),
    (598, 0, 0, 0, 741, 0, 0, 0, 0, 0, 0, 749, 0, 0, 0),
    (633, 0, 0, 0, 0, 0, 714, 0, 0, 0, 0, 0, 0, 0, 0),
    (117, 0, 0, 0, 0, 516, 1230, 0, 0, 0, 0, 0, 0, 0, 0),
    (117, 0, 0, 276, 240, 0, 1230, 0, 0, 0, 0, 0, 0, 0, 0),
    (346, 0, 0, 0, 0, 0, 1001, 0, 0, 0, 0, 0, 0, 0, 0),
    (-772, 0, 0, 375, -429, 784, 496, 784, 0, 0, 0, 1623, 0, 0, 0),
    (190, 0, 0, 0, 791, 359, 202, 0, 955, 202, 0, 955, 0, 0, 0),
    (-772, 0, 0, 784, -163, 784, 697, 0, 1423, 697, 0, 1423, 0, 0, 0),
    (765, 0, 0, 0, 0, 0, 0, 0, 0, 582, 0, 0, 0, 0, 582),
    (393, 0, 0, 0, 0, 240, 0, 0, 955, 0, 0, 0, 0, -381, 0),
    (-97, 0, 0, 109, -163, 109, 1423, 0, 0, 1445, 0, 0, 0, 0, 22),
    (-167, 0, 0, 179, -146, 92, -255, 0, 1423, 92, 0, 0, 0, 0, 0),
    (684, 0, 0, 656, 0, 0, 0, 0, 0, 0, 0, 664, 0, 0, 0),
    (202, 0, 0, 0, 0, 431, 1145, 0, 0, 0, 0, 0, 0, 0, 0),
    (393, 0, 0, 0, 0, 947, 0, 0, 0, 0, -152, 0, 0, -152, 0),
    (393, 0, 0, 240, 0, 0, 955, 0, 0, 0, -381, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 621, -124, 0, 0, 0, 0, 0, 0, 0, 0),
    (-167, 0, 0, 92, -146, 179, 1423, 0, -255, 0, 0, 92, 0, 0, 0),
    (-361, 0, 0, 0, 34, 285, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (70, 0, 0, 0, 0, 0, 828, 0, 0, 828, 0, 0, 0, 0, 449),
    (-72, 0, 0, 42, -456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1420),
    (680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 668, 0, 0, 668),
    (117, 0, 0, 0, 516, 0, 97, 0, 0, 0, 0, 1133, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 1335, 0, 0, 0, 0, 0, 0, 0, 0),
    (-772, 0, 0, 784, -429, 375, 1633, 0, 0, 0, 784, 487, 0, 0, 0),
    (-772, 0, 0, 742, -752, 742, 496, 0, 0, 0, 784, 0, 0, 0, 1623),
    (-72, 0, 0, -115, -341, 42, 1420, 0, 0, 0, 0, 0, 0, 0, 0),
    (-992, 0, 0, 595, -684, 595, 716, 0, 0, 0, 0, 1623, 0, 0, 0),
    (1184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (1016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (121, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 428, 0, 0, 428),
    (1184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (1184, 0, 0, 0, -388, 0, 0, 0, 0, 0, 0, 0, 0, -117, 0),
    (1016, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 168, 0, 0, 0),
    (12, 0, 0, 0, 784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (1016, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 1004, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (1184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (1016, 0, 0, 0, -220, 0, 168, 0, 168, 0, -119, 0, 0, 0, 0),
    (1016, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0),
    (400, 0, 0, 0, 396, 0, 0, 0, 0, 0, 396, 0, 0, 0, 0),
    (796, 0, 0, -784, 0, 0, -369, 0, 388, 0, 220, 0, 0, 0, -247),
    (549, 0, 0, -515, 247, 0, 0, 0, 635, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, -87, 784, 0, -21, 0, 0, 0, 0, 0, 0, 0, 0),
    (549, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 109, 0, 0, 0, 0, 0, 224, 0, 0, 0, 0),
    (12, 0, 0, 0, 109, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (1240, 0, 0, -55, 0, -55, -55, 0, -55, -55, 0, -55, 0, -224, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (1016, 0, 0, 168, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0),
    (1016, 0, 0, 168, 0, -919, 168, 0, -919, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (1184, 0, 0, 0, 0, 0, 0, 0, 0, 0, -388, 0, 0, -117, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 784, 0, 0, 0, 0),
    (2690, 0, 0, -1506, 0, -1506, -1506, 0, -1506, 0, -1172, 0, 0, -1172, 0),
    (1016, 0, 0, -919, 0, 168, -919, 0, 168, 0, 0, 0, 0, 0, 0),
    (120, 0, 0, -108, 0, -108, -108, 0, -108, 0, 676, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, -409, 0, -87, -409, 0, -87, 0, 0, 0, 0, 0, 0),
    (549, 0, 0, 635, 0, -515, 0, 0, 0, 0, 0, 0, 0, 247, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (1016, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (796, 0, 0, 388, 0, -369, -247, 0, 0, 0, 0, -784, 0, 220, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1004, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, -21, 0, 0, 0, 0, 784, -87, 0, 0, 0),
    (255, 0, 0, -285, 0, -285, -243, 0, 0, 0, 761, 0, 0, 0, -243),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, -409, 0, -409, -87, 0, 0, 0, 0, -87, 0, 0, 0),
    (121, 0, 0, 428, 0, 0, 428, 0, 0, 0, 0, 0, 0, 0, 0),
    (12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 109, 0, 0, 0, 0),
    (12, 0, 0, -199, 0, 0, -199, 0, 0, 0, 0, -297, 0, 0, -297),
)

def four_arm_core():
    branches = [(2+3*i,3+3*i,4+3*i) for i in DIRS]
    graph = [set() for _ in range(14)]
    for arm in branches:
        chain = (0,)+arm+(1,)
        for i,j in zip(chain,chain[1:]):
            graph[i].add(j)
            graph[j].add(i)
    distances = []
    for i in range(14):
        d = [14]*14
        d[i] = 0
        queue = [i]
        for j in queue:
            for k in graph[j]:
                if d[k]>1+d[j]:
                    d[k] = 1+d[j]
                    queue.append(k)
        distances.append(tuple(d))
    return graph,distances


def arm_blocks(x):
    return tuple(x[j:j+3] for j in (2,5,8,11))


def four_arm_words(distances):
    core = {r[:2]+sum(sorted(arm_blocks(r)),()) for r in distances}
    words = []
    for i,j in product(range(5),repeat=2):
        if i+j<4:
            continue
        options = []
        for triple in product(range(5),repeat=3):
            chain = (i,)+triple+(j,)
            if any(abs(d-e)>1 or d==e<3 for d,e in zip(chain,chain[1:])):
                continue
            if any((d in (1,2,3) and l==r==d-1) or l==d==r==3 for l,d,r in zip(chain,chain[1:],chain[2:])):
                continue
            options.append(triple)
        for arms in combinations_with_replacement(options,4):
            x = (i,j)+sum(arms,())
            if (min(x)==0 or min(i,j)==1 or (i,j)==(2,2)) and x not in core:
                continue
            if min(x)==1:
                k = x.index(1)
                if x.count(1)!=1 or min(i,j)<2 or any(x[t]!=1+d for t,d in enumerate(distances[k]) if d<=2):
                    continue
            if any(not abs(x[t]-x[k])<=distances[t][k]<=x[t]+x[k] for t in range(14) for k in range(t)):
                continue
            for side,d in enumerate((i,j)):
                near = [arm[2*side] for arm in arms]
                count = sum(e==d-1 for e in near)
                allowed = {int(d>0)} if d<4 else {4} if x[1-side]==0 else {2,3}
                if count not in allowed or (d==3 and near.count(3)>1):
                    break
            else:
                words.append(x)
    return sorted(words)


def check_four_arms_204():
    graph,distances = four_arm_core()
    words = four_arm_words(distances)
    assert len(words)==len(FOUR_ARM_WEIGHTS)==264
    permutations_by_word = [sorted({w[:2]+sum(order,()) for order in permutations(arm_blocks(w))}) for w in words]
    def sector(l):
        return l if l<2 else 2+(l-2)%3
    def weights_in_order(n,x):
        result = list(FOUR_ARM_WEIGHTS[n][1:3])
        blocks = arm_blocks(words[n])
        for block in arm_blocks(x):
            i = blocks.index(block)
            result.extend(FOUR_ARM_WEIGHTS[n][3+3*i:6+3*i])
        return result
    directions = {w:weights_in_order(n,w) for n,pp in enumerate(permutations_by_word) for w in pp}
    for n,x in enumerate(words):
        weight = FOUR_ARM_COUNT-4*FOUR_ARM_WEIGHTS[n][0]
        weight += sum(FOUR_ARM_SPHERES.get((sector(i),d),0) for i,d in enumerate(x))
        weight -= sum(directions[x][i] for i,d in enumerate(x) if d in (1,2,3))
        assert weight>=0
    total = 0
    for n,x in enumerate(words):
        bx = arm_blocks(x)
        for m in range(n,len(words)):
            w = words[m]
            if any(abs(x[i]-w[i])>1 or x[i]==w[i]<3 for i in (0,1)) or min(x)==min(w)==1:
                continue
            for y in permutations_by_word[m]:
                by = arm_blocks(y)
                if any(bx[i]==bx[i+1] and by[i]>by[i+1] for i in range(3)):
                    continue
                if n==m and tuple(sorted(zip(bx,by)))>tuple(sorted(zip(by,bx))):
                    continue
                if any(abs(l-r)>1 or l==r<3 for l,r in zip(x,y)):
                    continue
                high = {i for i in range(14) if x[i]==y[i]==4}
                equal = {i for i in range(14) if x[i]==y[i]==3}
                if any(graph[i]&high for i in high) or len(equal)>3 or any(graph[i]&equal for i in equal):
                    continue
                weight = FOUR_ARM_WEIGHTS[n][0]+FOUR_ARM_WEIGHTS[m][0]
                weight += sum(directions[x][i] for i,d in enumerate(x) if d in (1,2,3) and y[i]==d-1)
                weight += sum(directions[y][i] for i,d in enumerate(y) if d in (1,2,3) and x[i]==d-1)
                assert weight>=0
                total += 1
    target = 102*FOUR_ARM_COUNT + sum((1 if k<2 else 4)*(1,4,12,36,49)[d]*v
                                      for (k,d),v in FOUR_ARM_SPHERES.items())
    assert total==32712 and target==-2756
    print('204 edges, girth seven: a shared three-edge path is necessary;',total,'edge types, signed total',target)


K4_CERTIFICATES = {1: {
    'cnt':80, ('deg', 0):1067, ('D', 0, 1):771, ('D', 0, 3):563, ('D', 4, 1):1396, ('D', 4, 2):-901,
    ('p', 0, 8):-526, ('D', 4, 3):1036, ('deg', 1):374, ('p', 1, 0):-1413, ('D', 0, 2):-2950, ('p', 1, 2):-360,
    ('D', 4, 0):-405, ('deg', 2):-346, ('D', 0, 4):-1149, ('p', 2, 4):-346, ('deg', 3):149, ('p', 3, 4):135,
    ('p', 3, 6):90, ('deg', 4):149, ('p', 4, 1):135, ('p', 4, 4):90, ('deg', 5):149, ('p', 5, 1):135,
    ('p', 5, 4):90, ('deg', 6):149, ('p', 6, 6):225, ('deg', 7):149, ('p', 7, 1):135, ('p', 7, 6):90,
    ('deg', 8):374, ('deg', 9):374, ('deg', 10):149, ('p', 10, 0):135, ('p', 10, 6):90, ('deg', 11):374,
    ('deg', 12):149, ('p', 12, 1):135, ('p', 12, 6):90, ('deg', 13):149, ('p', 13, 4):113, ('deg', 14):14,
    ('p', 14, 0):-360, ('p', 14, 11):-45, ('deg', 15):-346, ('deg', 16):374, ('deg', 17):149, ('deg', 18):374,
    ('deg', 19):149, ('deg', 20):149, ('deg', 21):149, ('p', 21, 4):225, ('deg', 22):149, ('deg', 23):374,
    ('deg', 24):374, ('deg', 25):14, ('deg', 26):374, ('deg', 27):374, ('deg', 28):14, ('deg', 29):14,
    ('p', 29, 4):225, ('p', 29, 6):135, ('deg', 30):14, ('deg', 31):284, ('p', 31, 6):90, ('deg', 32):14,
    ('deg', 33):374, ('deg', 34):149, ('deg', 35):374, ('deg', 36):374, ('deg', 37):374, ('deg', 38):149,
    ('deg', 39):374, ('deg', 40):374, ('deg', 41):374, ('deg', 42):149, ('deg', 43):149, ('p', 43, 0):135,
    ('p', 43, 4):90, ('deg', 44):149, ('deg', 45):149, ('p', 45, 0):135, ('p', 45, 4):90, ('deg', 46):149,
    ('p', 46, 0):-405, ('deg', 47):374, ('deg', 48):374, ('deg', 49):14, ('deg', 50):374, ('deg', 51):374,
    ('p', 51, 0):-270, ('deg', 52):374, ('p', 52, 8):-135, ('p', 52, 11):-135, ('deg', 53):14, ('deg', 54):374,
    ('deg', 55):374, ('p', 55, 0):-270, ('deg', 56):374, ('p', 56, 9):-270, ('deg', 57):14, ('deg', 58):14,
    ('p', 58, 4):225, ('p', 58, 6):135, ('deg', 59):14, ('deg', 60):14, ('p', 60, 4):225, ('p', 60, 6):135,
    ('p', 60, 11):-225, ('deg', 61):14, ('p', 61, 0):-901, ('deg', 62):374, ('deg', 63):14, ('deg', 64):14,
    ('deg', 65):374, ('deg', 66):14, ('deg', 67):374, ('deg', 68):14, ('deg', 69):-99, ('p', 69, 5):-45,
    ('deg', 70):374, ('deg', 71):14, ('deg', 72):14, ('deg', 73):374, ('deg', 74):374, ('p', 74, 0):-946,
    ('deg', 75):14, ('deg', 76):14, ('p', 76, 0):-541, ('deg', 77):14, ('deg', 78):14, ('deg', 79):14,
    ('p', 79, 0):-541, ('deg', 80):127, ('deg', 81):127, ('deg', 82):127, ('p', 82, 3):113, ('deg', 83):14,
    ('deg', 84):127, ('deg', 85):127, ('deg', 86):127, ('deg', 87):127, ('deg', 88):127, ('deg', 89):239,
    ('deg', 90):239, ('deg', 91):127, ('deg', 92):14, ('deg', 93):296, ('deg', 94):127, ('deg', 95):374,
    ('deg', 96):374, ('deg', 97):374, ('deg', 98):374, ('deg', 99):296, ('deg', 100):296, ('deg', 101):14,
    ('deg', 102):374, ('p', 102, 7):90, ('deg', 103):374, ('p', 103, 7):90, ('deg', 104):374, ('p', 104, 7):90,
    ('deg', 105):374, ('p', 105, 7):90, ('deg', 106):374, ('p', 106, 7):90, ('deg', 107):296, ('deg', 108):296,
    ('deg', 109):296, ('deg', 110):127, ('deg', 111):127, ('deg', 112):14, ('deg', 113):14, ('deg', 114):127,
    ('deg', 115):14, ('deg', 116):127, ('deg', 117):14, ('deg', 118):127, ('deg', 119):14, ('deg', 120):127,
    ('p', 120, 7):113, ('deg', 121):374, ('p', 121, 8):90, ('deg', 122):374, ('p', 122, 8):90, ('deg', 123):127,
    ('p', 123, 7):113, ('deg', 124):374, ('deg', 125):374, ('deg', 126):374, ('deg', 127):59, ('p', 127, 7):180,
    ('deg', 128):239, ('p', 128, 5):135, ('deg', 129):239, ('p', 129, 2):135, ('deg', 130):239, ('p', 130, 4):135,
    ('deg', 131):127, ('p', 131, 1):113, ('deg', 132):127, ('deg', 133):296, ('deg', 134):14, ('deg', 135):127,
    ('deg', 136):14, ('deg', 137):296, ('deg', 138):14, ('deg', 139):14, ('deg', 140):127, ('deg', 141):14,
    ('deg', 142):127, ('deg', 143):14, ('deg', 144):374, ('p', 144, 5):90, ('deg', 145):127, ('deg', 146):352,
    ('p', 146, 10):23, ('deg', 147):239, ('deg', 148):127, ('deg', 149):127, ('deg', 150):239, ('deg', 151):14,
    ('deg', 152):374, ('deg', 153):183, ('deg', 154):352, ('p', 154, 7):23, ('deg', 155):374, ('deg', 156):183,
    ('deg', 157):374, ('deg', 158):239, ('deg', 159):374, ('deg', 160):127, ('deg', 161):239, ('deg', 162):239,
    ('deg', 163):374, ('p', 163, 9):90, ('deg', 164):239, ('deg', 165):239, ('deg', 166):239, ('deg', 167):352,
    ('p', 167, 1):23, ('deg', 168):239, ('deg', 169):239, ('deg', 170):239, ('deg', 171):127, ('deg', 172):127,
    ('deg', 173):183, ('deg', 174):239, ('deg', 175):239, ('deg', 176):127, ('deg', 177):127, ('deg', 178):239,
    ('deg', 179):239, ('deg', 180):239, ('deg', 181):14, ('deg', 182):352, ('p', 182, 7):23, ('deg', 183):374,
    ('p', 183, 5):90, ('deg', 184):183, ('deg', 185):374, ('p', 185, 5):90, ('deg', 186):239, ('deg', 187):374,
    ('p', 187, 5):90, ('deg', 188):127, ('deg', 189):352, ('p', 189, 11):23, ('deg', 190):239, ('deg', 191):127,
    ('deg', 192):239, ('deg', 193):239, ('deg', 194):239, ('p', 194, 10):135, ('deg', 195):239, ('deg', 196):239,
    ('deg', 197):14, ('deg', 198):239, ('deg', 199):239, ('deg', 200):352, ('p', 200, 10):23, ('deg', 201):239,
    ('deg', 202):239, ('deg', 203):239, ('deg', 204):127, ('deg', 205):127, ('deg', 206):127, ('deg', 207):239,
    ('deg', 208):239, ('deg', 209):239, ('deg', 210):14, ('deg', 211):239, ('p', 211, 11):113, ('deg', 212):127,
    ('p', 212, 2):113, ('deg', 213):239, ('p', 213, 11):113, ('deg', 214):127, ('deg', 215):127, ('deg', 216):127,
    ('deg', 217):127, ('deg', 218):127, ('deg', 219):127, ('deg', 220):14, ('deg', 221):127, ('deg', 222):127,
    ('deg', 223):14, ('deg', 224):352, ('p', 224, 4):23, ('deg', 225):14, ('deg', 226):374, ('p', 226, 7):90,
    ('deg', 227):374, ('p', 227, 7):90, ('deg', 228):374, ('p', 228, 7):90, ('deg', 229):14, ('deg', 230):183,
    ('deg', 231):14, ('deg', 232):374, ('deg', 233):14, ('p', 233, 8):338, ('deg', 234):374, ('deg', 235):374,
    ('deg', 236):14, ('deg', 237):14, ('deg', 238):374, ('p', 238, 7):90, ('deg', 239):374, ('p', 239, 7):90,
    ('deg', 240):352, ('p', 240, 0):23, ('deg', 241):14, ('deg', 242):374, ('p', 242, 7):90, ('deg', 243):374,
    ('p', 243, 7):90, ('deg', 244):374, ('p', 244, 7):90, ('deg', 245):374, ('p', 245, 0):-360, ('p', 245, 1):-113,
    ('p', 245, 7):90, ('p', 245, 9):-23, ('deg', 246):183, ('deg', 247):14, ('deg', 248):183, ('deg', 249):14,
    ('deg', 250):14, ('deg', 251):14, ('deg', 252):14, ('deg', 253):14, ('deg', 254):14, ('deg', 255):14,
    ('deg', 256):239, ('deg', 257):14, ('deg', 258):239, ('deg', 259):239, ('deg', 260):239, ('deg', 261):14,
    ('p', 261, 4):225, ('deg', 262):239, ('deg', 263):14, ('deg', 264):239, ('deg', 265):239, ('deg', 266):239,
    ('deg', 267):239, ('deg', 268):239, ('deg', 269):239, ('deg', 270):14, ('deg', 271):239, ('deg', 272):239,
    ('deg', 273):14, ('deg', 274):14, ('p', 274, 5):225, ('deg', 275):374, ('p', 275, 7):90, ('deg', 276):374,
    ('p', 276, 7):90, ('deg', 277):374, ('p', 277, 7):90, ('deg', 278):374, ('p', 278, 7):90, ('deg', 279):296,
    ('p', 279, 9):56, ('deg', 280):149, ('p', 280, 5):225, ('deg', 281):14, ('deg', 282):296, ('deg', 283):296,
    ('deg', 284):14, ('deg', 285):14, ('deg', 286):374, ('deg', 287):374, ('deg', 288):374, ('deg', 289):374,
    ('deg', 290):374, ('deg', 291):374, ('deg', 292):374, ('p', 292, 4):-405, ('deg', 293):296, ('deg', 294):296,
    ('deg', 295):149, ('deg', 296):14, ('deg', 297):296, ('deg', 298):296, ('p', 298, 4):-90, ('deg', 299):14,
    ('deg', 300):14, ('deg', 301):374, ('p', 301, 7):90, ('deg', 302):374, ('p', 302, 7):90, ('deg', 303):374,
    ('p', 303, 7):90, ('deg', 304):374, ('p', 304, 7):90, ('deg', 305):374, ('p', 305, 7):90, ('deg', 306):374,
    ('p', 306, 7):90, ('deg', 307):374, ('p', 307, 7):90, ('deg', 308):374, ('p', 308, 5):-360, ('p', 308, 7):90,
    ('p', 308, 8):-135, ('deg', 309):352, ('p', 309, 5):23, ('deg', 310):296, ('p', 310, 9):56, ('deg', 311):149,
    ('p', 311, 4):135, ('p', 311, 5):90, ('deg', 312):14, ('deg', 313):296, ('deg', 314):296, ('p', 314, 4):-90,
    ('deg', 315):14, ('deg', 316):14, ('deg', 317):127, ('deg', 318):14, ('deg', 319):127, ('deg', 320):14,
    ('deg', 321):127, ('deg', 322):14, ('deg', 323):127, ('deg', 324):14, ('deg', 325):127, ('deg', 326):14,
    ('deg', 327):14, ('p', 327, 0):113, ('deg', 328):14, ('deg', 329):127, ('deg', 330):14, ('deg', 331):14,
    ('deg', 332):-211, ('p', 332, 4):-135, ('deg', 333):127, ('p', 333, 10):113, ('deg', 334):127, ('p', 334, 10):113,
    ('deg', 335):127, ('deg', 336):374, ('p', 336, 5):90, ('deg', 337):352, ('p', 337, 7):23, ('deg', 338):352,
    ('p', 338, 0):23, ('deg', 339):183, ('deg', 340):352, ('p', 340, 6):23, ('deg', 341):239, ('p', 341, 6):135,
    ('deg', 342):14, ('deg', 343):374, ('p', 343, 5):90, ('deg', 344):239, ('deg', 345):14, ('p', 345, 2):225,
    ('deg', 346):14, ('deg', 347):239, ('deg', 348):239, ('deg', 349):239, ('deg', 350):239, ('deg', 351):239,
    ('deg', 352):14, ('deg', 353):239, ('deg', 354):239, ('deg', 355):239, ('deg', 356):239, ('deg', 357):239,
    ('deg', 358):239, ('deg', 359):127, ('deg', 360):239, ('deg', 361):239, ('deg', 362):14, ('deg', 363):239,
    ('deg', 364):127, ('p', 364, 10):113, ('deg', 365):127, ('p', 365, 11):113, ('deg', 366):127, ('p', 366, 6):-315,
    ('deg', 367):374, ('deg', 368):352, ('p', 368, 0):23, ('deg', 369):352, ('p', 369, 0):23, ('deg', 370):183,
    ('deg', 371):374, ('deg', 372):352, ('p', 372, 6):23, ('deg', 373):352, ('p', 373, 6):23, ('deg', 374):183,
    ('deg', 375):374, ('deg', 376):352, ('p', 376, 6):23, ('deg', 377):239, ('p', 377, 7):135, ('deg', 378):14,
    ('deg', 379):374, ('deg', 380):239, ('deg', 381):14, ('p', 381, 2):225, ('deg', 382):14, ('deg', 383):374,
    ('p', 383, 4):90, ('deg', 384):352, ('p', 384, 9):23, ('deg', 385):352, ('p', 385, 9):23, ('deg', 386):183,
    ('deg', 387):239, ('deg', 388):239, ('deg', 389):239, ('deg', 390):239, ('deg', 391):239, ('deg', 392):239,
    ('deg', 393):239, ('deg', 394):239, ('deg', 395):239, ('deg', 396):239, ('deg', 397):127, ('deg', 398):374,
    ('p', 398, 4):90, ('deg', 399):239, ('p', 399, 8):135, ('deg', 400):352, ('p', 400, 9):23, ('deg', 401):14,
    ('deg', 402):239, ('deg', 403):239, ('deg', 404):239, ('deg', 405):239, ('deg', 406):239, ('deg', 407):239,
    ('deg', 408):239, ('deg', 409):239, ('deg', 410):239, ('deg', 411):239, ('deg', 412):14, ('deg', 413):239,
    ('deg', 414):239, ('deg', 415):239, ('deg', 416):14, ('deg', 417):374, ('p', 417, 4):90, ('deg', 418):352,
    ('p', 418, 9):23, ('deg', 419):352, ('p', 419, 9):23, ('deg', 420):183, ('deg', 421):239, ('deg', 422):239,
    ('deg', 423):239, ('deg', 424):239, ('deg', 425):239, ('deg', 426):239, ('deg', 427):239, ('deg', 428):239,
    ('deg', 429):239, ('deg', 430):239, ('deg', 431):239, ('deg', 432):239, ('deg', 433):239, ('deg', 434):239,
    ('deg', 435):239, ('deg', 436):127, ('deg', 437):374, ('p', 437, 4):90, ('deg', 438):14, ('p', 438, 0):225,
    ('deg', 439):239, ('deg', 440):14, ('deg', 441):239, ('deg', 442):239, ('deg', 443):239, ('deg', 444):127,
    ('deg', 445):239, ('deg', 446):239, ('deg', 447):239, ('deg', 448):127, ('deg', 449):239, ('deg', 450):239,
    ('deg', 451):239, ('deg', 452):14, ('deg', 453):239, ('deg', 454):239, ('deg', 455):239, ('deg', 456):14,
    ('p', 456, 0):-135, ('deg', 457):59, ('p', 457, 10):180, ('deg', 458):-166, ('p', 458, 0):180, ('p', 458, 2):180,
    ('p', 458, 6):-135, ('p', 458, 7):180, ('p', 458, 8):158, ('p', 458, 9):-113, ('p', 458, 10):405, ('deg', 459):14,
    ('p', 459, 6):-450, ('deg', 460):352, ('p', 460, 6):23, ('deg', 461):239, ('p', 461, 0):135, ('deg', 462):352,
    ('p', 462, 0):23, ('deg', 463):127, ('deg', 464):352, ('p', 464, 7):23, ('deg', 465):239, ('p', 465, 0):135,
    ('deg', 466):239, ('p', 466, 6):135, ('p', 466, 8):-113, ('p', 466, 11):113, ('deg', 467):127, ('p', 467, 6):-450,
    ('deg', 468):239, ('p', 468, 6):135, ('deg', 469):239, ('p', 469, 0):135, ('deg', 470):239, ('p', 470, 6):135,
    ('deg', 471):14, ('deg', 472):127, ('p', 472, 2):113, ('deg', 473):127, ('p', 473, 2):113, ('p', 473, 7):-113,
    ('p', 473, 10):-450, ('deg', 474):-211, ('p', 474, 0):225, ('p', 474, 2):450, ('p', 474, 11):225, ('deg', 475):-211,
    ('p', 475, 0):225, ('p', 475, 6):-360, ('deg', 476):239, ('deg', 477):239, ('deg', 478):239, ('deg', 479):239,
    ('deg', 480):239, ('deg', 481):239, ('deg', 482):239, ('deg', 483):239, ('deg', 484):239, ('deg', 485):239,
    ('deg', 486):127, ('deg', 487):127, ('deg', 488):14, ('deg', 489):14, ('deg', 490):239, ('deg', 491):239,
    ('deg', 492):239, ('deg', 493):239, ('deg', 494):127, ('deg', 495):127, ('deg', 496):14, ('deg', 497):127,
    ('deg', 498):127, ('deg', 499):14, ('deg', 500):14, ('p', 500, 6):-135, ('deg', 501):239, ('deg', 502):239,
    ('deg', 503):239, ('deg', 504):127, ('deg', 505):127, ('deg', 506):14, ('deg', 507):14, ('p', 507, 7):-135,
    ('deg', 508):127, ('deg', 509):14, ('p', 509, 10):-135, ('deg', 510):-211, ('p', 510, 0):-135, ('deg', 511):374,
    ('p', 511, 7):90, ('deg', 512):464, ('deg', 513):374, ('p', 513, 7):90, ('deg', 514):374, ('p', 514, 7):90,
    ('p', 514, 9):-135, ('deg', 515):374, ('deg', 516):37, ('p', 516, 8):315, ('deg', 517):352, ('p', 517, 4):23,
    ('deg', 518):14, ('deg', 519):352, ('p', 519, 0):23, ('deg', 520):296, ('p', 520, 9):56, ('deg', 521):149,
    ('p', 521, 5):225, ('deg', 522):14, ('deg', 523):183, ('deg', 524):14, ('deg', 525):14, ('deg', 526):-155,
    ('deg', 527):374, ('deg', 528):374, ('p', 528, 4):-45, ('deg', 529):14, ('p', 529, 8):338, ('deg', 530):14,
    ('p', 530, 8):338, ('deg', 531):296, ('deg', 532):149, ('p', 532, 4):-180, ('deg', 533):14, ('deg', 534):-99,
    ('p', 534, 4):-338, ('p', 534, 11):113, ('deg', 535):374, ('p', 535, 7):90, ('deg', 536):374, ('p', 536, 0):-135,
    ('p', 536, 7):90, ('deg', 537):374, ('p', 537, 7):90, ('p', 537, 9):-135, ('deg', 538):374, ('p', 538, 0):-360,
    ('p', 538, 7):90, ('p', 538, 9):-811, ('deg', 539):352, ('p', 539, 5):23, ('deg', 540):14, ('p', 540, 8):338,
    ('p', 540, 10):23, ('deg', 541):239, ('p', 541, 4):135, ('p', 541, 7):-563, ('p', 541, 8):113, ('p', 541, 11):-225,
    ('deg', 542):-211, ('p', 542, 5):225, ('deg', 543):352, ('p', 543, 5):23, ('deg', 544):296, ('p', 544, 4):-282,
    ('p', 544, 7):-282, ('p', 544, 9):56, ('p', 544, 10):-259, ('deg', 545):149, ('p', 545, 0):135, ('p', 545, 5):90,
    ('p', 545, 7):-135, ('p', 545, 9):-135, ('p', 545, 11):-135, ('deg', 546):-211, ('p', 546, 0):225, ('p', 546, 4):-113,
    ('p', 546, 5):113, ('p', 546, 7):225, ('p', 546, 9):-225, ('deg', 547):183, ('p', 547, 4):-315, ('deg', 548):14,
    ('p', 548, 4):-676, ('deg', 549):14, ('p', 549, 4):-676, ('deg', 550):-211, ('p', 550, 4):-867, ('p', 550, 5):56,
    ('deg', 551):14, ('deg', 552):14, ('deg', 553):14, ('deg', 554):14, ('p', 554, 4):-676, ('deg', 555):14,
    ('deg', 556):14, ('p', 556, 4):-676, ('deg', 557):14, ('p', 557, 4):-676, ('deg', 558):-211, ('p', 558, 0):90,
    ('p', 558, 4):-901, ('deg', 559):239, ('deg', 560):239, ('deg', 561):14, ('deg', 562):239, ('deg', 563):14,
    ('deg', 564):14, ('deg', 565):239, ('deg', 566):239, ('deg', 567):239, ('deg', 568):239, ('deg', 569):239,
    ('deg', 570):14, ('p', 570, 5):225, ('deg', 571):14, ('deg', 572):239, ('deg', 573):239, ('deg', 574):239,
    ('deg', 575):239, ('deg', 576):239, ('deg', 577):239, ('deg', 578):239, ('deg', 579):14, ('deg', 580):239,
    ('deg', 581):239, ('deg', 582):239, ('deg', 583):14, ('deg', 584):239, ('deg', 585):14, ('deg', 586):14,
    ('deg', 587):14, ('deg', 588):239, ('deg', 589):127, ('p', 589, 11):113, ('deg', 590):239, ('deg', 591):14,
    ('p', 591, 11):225, ('deg', 592):239, ('deg', 593):14, ('p', 593, 11):225, ('deg', 594):14, ('p', 594, 5):225,
    ('deg', 595):14, ('deg', 596):239, ('deg', 597):194, ('p', 597, 8):45, ('deg', 598):14, ('p', 598, 4):180,
    ('deg', 599):239, ('deg', 600):239, ('deg', 601):239, ('deg', 602):14, ('p', 602, 7):225, ('deg', 603):239,
    ('deg', 604):239, ('deg', 605):239, ('deg', 606):14, ('deg', 607):14, ('p', 607, 10):225, ('deg', 608):14,
    ('deg', 609):14, ('p', 609, 10):225, ('deg', 610):14, ('deg', 611):239, ('deg', 612):239, ('deg', 613):239,
    ('deg', 614):239, ('deg', 615):239, ('deg', 616):239, ('deg', 617):14, ('deg', 618):239, ('deg', 619):14,
    ('deg', 620):-99, ('p', 620, 0):-248, ('p', 620, 5):-56, ('deg', 621):239, ('deg', 622):127, ('p', 622, 11):113,
    ('deg', 623):239, ('deg', 624):14, ('p', 624, 11):225, ('deg', 625):239, ('deg', 626):14, ('p', 626, 11):225,
    ('deg', 627):14, ('p', 627, 5):225, ('deg', 628):-211, ('p', 628, 0):225, ('p', 628, 11):-135, ('deg', 629):14,
    ('deg', 630):14, ('deg', 631):-99, ('p', 631, 0):-23, ('p', 631, 9):-169, ('deg', 632):239, ('deg', 633):239,
    ('deg', 634):14, ('deg', 635):239, ('deg', 636):239, ('deg', 637):14, ('deg', 638):239, ('deg', 639):104,
    ('p', 639, 8):135, ('p', 639, 11):90, ('deg', 640):239, ('deg', 641):14, ('deg', 642):14, ('p', 642, 4):225,
    ('p', 642, 5):180, ('p', 642, 7):180, ('deg', 643):-99, ('deg', 644):-99, ('deg', 645):-99, ('deg', 646):14,
    ('p', 646, 4):-113,
},
2: {
    'cnt':80, ('deg', 0):14, ('deg', 1):14, ('deg', 2):14, ('D', 5, 0):-5000, ('p', 2, 8):-2500,
    ('deg', 3):14, ('deg', 4):14, ('deg', 5):14, ('deg', 6):14, ('deg', 7):14, ('deg', 8):14,
    ('deg', 9):14, ('deg', 10):14, ('deg', 11):14, ('deg', 12):14, ('deg', 13):14, ('deg', 14):14,
    ('deg', 15):14, ('deg', 16):14, ('deg', 17):14, ('deg', 18):14, ('deg', 19):14, ('deg', 20):14,
    ('deg', 21):14, ('deg', 22):14, ('deg', 23):14, ('deg', 24):14, ('deg', 25):14, ('deg', 26):14,
    ('deg', 27):14, ('deg', 28):14, ('deg', 29):14, ('deg', 30):14, ('deg', 31):14, ('deg', 32):14,
    ('deg', 33):14, ('deg', 34):14, ('deg', 35):14, ('deg', 36):14, ('deg', 37):14, ('deg', 38):14,
    ('deg', 39):14, ('deg', 40):14, ('deg', 41):14, ('deg', 42):14, ('deg', 43):14, ('deg', 44):14,
    ('deg', 45):14, ('deg', 46):14, ('deg', 47):14, ('deg', 48):14, ('deg', 49):14, ('deg', 50):14,
    ('deg', 51):14, ('deg', 52):14, ('deg', 53):14, ('deg', 54):14, ('deg', 55):14, ('deg', 56):14,
    ('deg', 57):14, ('deg', 58):14, ('deg', 59):14, ('deg', 60):14, ('deg', 61):14, ('deg', 62):14,
    ('deg', 63):14, ('deg', 64):14, ('deg', 65):14, ('deg', 66):14, ('deg', 67):14, ('deg', 68):14,
    ('deg', 69):14, ('deg', 70):14, ('deg', 71):14, ('deg', 72):14, ('deg', 73):14, ('deg', 74):14,
    ('deg', 75):14, ('deg', 76):14, ('deg', 77):14, ('deg', 78):14, ('deg', 79):14, ('deg', 80):14,
    ('deg', 81):14, ('deg', 82):14, ('deg', 83):14, ('deg', 84):14, ('deg', 85):14, ('deg', 86):14,
    ('deg', 87):14, ('deg', 88):14, ('deg', 89):14, ('deg', 90):14, ('deg', 91):14, ('deg', 92):14,
    ('deg', 93):14, ('deg', 94):14, ('deg', 95):14, ('deg', 96):14, ('deg', 97):14, ('deg', 98):14,
    ('deg', 99):14, ('deg', 100):14, ('deg', 101):14, ('deg', 102):14, ('deg', 103):14, ('deg', 104):14,
    ('deg', 105):14, ('deg', 106):14, ('deg', 107):14, ('deg', 108):14, ('deg', 109):14, ('deg', 110):14,
    ('deg', 111):14, ('deg', 112):14, ('deg', 113):14, ('deg', 114):14, ('deg', 115):14, ('deg', 116):14,
    ('deg', 117):14, ('deg', 118):14, ('deg', 119):14, ('deg', 120):14, ('deg', 121):14, ('deg', 122):14,
    ('deg', 123):14, ('deg', 124):14, ('deg', 125):14, ('deg', 126):14, ('deg', 127):14, ('deg', 128):14,
    ('deg', 129):14, ('deg', 130):14, ('deg', 131):14, ('deg', 132):14, ('deg', 133):14, ('deg', 134):14,
    ('deg', 135):14, ('deg', 136):14, ('deg', 137):14, ('deg', 138):14, ('deg', 139):14, ('deg', 140):14,
    ('deg', 141):14, ('deg', 142):14, ('deg', 143):14, ('deg', 144):14, ('deg', 145):14, ('deg', 146):14,
    ('deg', 147):14, ('deg', 148):14, ('deg', 149):14, ('deg', 150):14, ('deg', 151):14, ('deg', 152):14,
    ('deg', 153):14, ('deg', 154):14, ('deg', 155):14, ('deg', 156):14, ('deg', 157):14, ('deg', 158):14,
    ('deg', 159):14, ('deg', 160):14, ('deg', 161):14, ('deg', 162):14, ('deg', 163):14, ('deg', 164):14,
    ('deg', 165):14, ('deg', 166):14, ('deg', 167):14, ('deg', 168):14, ('deg', 169):14, ('deg', 170):14,
    ('deg', 171):14, ('deg', 172):14, ('deg', 173):14, ('deg', 174):14, ('deg', 175):14, ('deg', 176):14,
    ('deg', 177):14, ('deg', 178):14, ('deg', 179):14, ('deg', 180):14, ('deg', 181):14, ('deg', 182):14,
    ('deg', 183):14, ('deg', 184):14, ('deg', 185):14, ('deg', 186):14, ('deg', 187):14, ('deg', 188):14,
    ('deg', 189):14, ('deg', 190):14, ('deg', 191):14, ('deg', 192):14, ('deg', 193):14, ('deg', 194):14,
    ('deg', 195):14, ('deg', 196):14, ('deg', 197):14, ('deg', 198):14, ('deg', 199):14, ('deg', 200):14,
    ('deg', 201):14, ('deg', 202):14, ('deg', 203):14, ('deg', 204):14, ('deg', 205):14, ('deg', 206):14,
    ('deg', 207):14, ('deg', 208):14, ('deg', 209):14, ('deg', 210):14, ('deg', 211):14, ('deg', 212):14,
    ('deg', 213):14, ('deg', 214):14, ('deg', 215):14, ('deg', 216):14, ('deg', 217):14, ('deg', 218):14,
    ('deg', 219):14, ('deg', 220):14, ('deg', 221):14, ('deg', 222):14, ('deg', 223):14, ('deg', 224):14,
    ('deg', 225):14, ('deg', 226):14, ('deg', 227):14, ('deg', 228):14, ('deg', 229):14, ('deg', 230):14,
    ('deg', 231):14, ('deg', 232):14, ('deg', 233):14, ('deg', 234):14, ('deg', 235):14, ('deg', 236):14,
    ('deg', 237):14, ('deg', 238):14, ('deg', 239):14, ('deg', 240):14, ('deg', 241):14, ('deg', 242):14,
    ('deg', 243):14, ('deg', 244):14, ('deg', 245):14, ('deg', 246):14, ('deg', 247):14, ('deg', 248):14,
    ('deg', 249):14, ('deg', 250):14, ('deg', 251):14, ('deg', 252):14, ('deg', 253):14, ('deg', 254):14,
    ('deg', 255):14, ('deg', 256):14, ('deg', 257):14, ('deg', 258):14, ('deg', 259):14, ('deg', 260):14,
    ('deg', 261):14, ('deg', 262):14, ('deg', 263):14, ('deg', 264):14, ('deg', 265):14, ('deg', 266):14,
    ('deg', 267):14, ('deg', 268):14, ('deg', 269):14, ('deg', 270):14, ('deg', 271):14, ('deg', 272):14,
    ('deg', 273):14, ('deg', 274):14, ('deg', 275):14, ('deg', 276):14, ('deg', 277):14, ('deg', 278):14,
    ('deg', 279):14, ('deg', 280):14, ('deg', 281):14, ('deg', 282):14, ('deg', 283):14, ('deg', 284):14,
    ('deg', 285):14, ('deg', 286):14, ('deg', 287):14, ('deg', 288):14, ('deg', 289):14, ('deg', 290):14,
    ('deg', 291):14, ('deg', 292):14, ('deg', 293):14, ('deg', 294):14, ('deg', 295):14, ('deg', 296):14,
    ('deg', 297):14, ('deg', 298):14, ('deg', 299):14, ('deg', 300):14, ('deg', 301):14, ('deg', 302):14,
    ('deg', 303):14, ('deg', 304):14, ('deg', 305):14, ('deg', 306):14, ('deg', 307):14, ('deg', 308):14,
    ('deg', 309):14, ('deg', 310):14, ('deg', 311):14, ('deg', 312):14, ('deg', 313):14, ('deg', 314):14,
    ('deg', 315):14, ('deg', 316):14, ('deg', 317):14, ('deg', 318):14, ('deg', 319):14, ('deg', 320):14,
    ('deg', 321):14, ('deg', 322):14, ('deg', 323):14, ('deg', 324):14, ('deg', 325):14, ('deg', 326):14,
    ('deg', 327):14, ('deg', 328):14, ('deg', 329):14, ('deg', 330):14, ('deg', 331):14, ('deg', 332):14,
    ('deg', 333):14, ('deg', 334):14, ('deg', 335):14, ('deg', 336):14, ('deg', 337):14, ('deg', 338):14,
    ('deg', 339):14, ('deg', 340):14, ('deg', 341):14, ('deg', 342):14, ('deg', 343):14, ('deg', 344):14,
    ('deg', 345):14, ('deg', 346):14, ('deg', 347):14, ('deg', 348):14, ('deg', 349):14, ('deg', 350):14,
    ('deg', 351):14, ('deg', 352):14, ('deg', 353):14, ('deg', 354):14, ('deg', 355):14, ('deg', 356):14,
    ('deg', 357):14, ('deg', 358):14, ('deg', 359):14, ('deg', 360):14, ('deg', 361):14, ('deg', 362):14,
    ('deg', 363):14, ('deg', 364):14, ('deg', 365):14, ('deg', 366):14, ('deg', 367):14, ('deg', 368):14,
    ('deg', 369):14, ('deg', 370):14, ('deg', 371):14, ('deg', 372):14, ('deg', 373):14, ('deg', 374):14,
    ('deg', 375):14, ('deg', 376):14, ('deg', 377):14, ('deg', 378):14, ('deg', 379):14, ('deg', 380):14,
    ('deg', 381):14, ('deg', 382):14, ('deg', 383):14, ('deg', 384):14, ('deg', 385):14, ('deg', 386):14,
    ('deg', 387):14, ('deg', 388):14, ('deg', 389):14, ('deg', 390):14, ('deg', 391):14, ('deg', 392):14,
    ('deg', 393):14, ('deg', 394):14, ('deg', 395):14, ('deg', 396):14, ('deg', 397):14, ('deg', 398):14,
    ('deg', 399):14, ('deg', 400):14, ('deg', 401):14, ('deg', 402):14, ('deg', 403):14, ('deg', 404):14,
    ('deg', 405):14, ('deg', 406):14, ('deg', 407):14, ('deg', 408):14, ('deg', 409):14, ('deg', 410):14,
    ('deg', 411):14, ('deg', 412):14, ('deg', 413):14, ('deg', 414):14, ('deg', 415):14, ('deg', 416):14,
    ('deg', 417):14, ('deg', 418):14, ('deg', 419):14, ('deg', 420):14, ('deg', 421):14, ('deg', 422):14,
    ('deg', 423):14, ('deg', 424):14, ('deg', 425):14, ('deg', 426):14, ('deg', 427):14, ('deg', 428):14,
    ('deg', 429):14, ('deg', 430):14, ('deg', 431):14, ('deg', 432):14, ('deg', 433):14, ('deg', 434):14,
    ('deg', 435):14, ('deg', 436):14, ('deg', 437):14, ('deg', 438):14, ('deg', 439):14, ('deg', 440):14,
    ('deg', 441):14, ('deg', 442):14, ('deg', 443):14, ('deg', 444):14, ('deg', 445):14, ('deg', 446):14,
    ('deg', 447):14, ('deg', 448):14, ('deg', 449):14, ('deg', 450):14, ('deg', 451):14, ('deg', 452):14,
    ('deg', 453):14, ('deg', 454):14, ('deg', 455):14, ('deg', 456):14, ('deg', 457):14, ('deg', 458):14,
    ('deg', 459):14, ('deg', 460):14, ('deg', 461):14, ('deg', 462):14, ('deg', 463):14, ('deg', 464):14,
    ('deg', 465):14, ('deg', 466):14, ('deg', 467):14, ('deg', 468):14, ('deg', 469):14, ('deg', 470):14,
    ('deg', 471):14, ('deg', 472):14, ('deg', 473):14, ('deg', 474):14, ('deg', 475):14, ('deg', 476):14,
    ('deg', 477):14, ('deg', 478):14, ('deg', 479):14, ('deg', 480):14, ('deg', 481):14, ('deg', 482):14,
    ('deg', 483):14, ('deg', 484):14, ('deg', 485):14, ('deg', 486):14, ('deg', 487):14, ('deg', 488):14,
    ('deg', 489):14, ('deg', 490):14, ('deg', 491):14, ('deg', 492):14, ('deg', 493):14, ('deg', 494):14,
    ('deg', 495):14, ('deg', 496):14, ('deg', 497):14, ('deg', 498):14, ('deg', 499):14, ('deg', 500):14,
    ('deg', 501):14, ('deg', 502):14, ('deg', 503):14, ('deg', 504):14, ('deg', 505):14, ('deg', 506):14,
    ('deg', 507):14, ('deg', 508):14, ('deg', 509):14, ('deg', 510):14, ('deg', 511):14, ('deg', 512):14,
    ('deg', 513):14, ('deg', 514):14, ('deg', 515):14, ('deg', 516):14, ('deg', 517):14, ('deg', 518):14,
    ('deg', 519):14, ('deg', 520):14, ('deg', 521):14, ('deg', 522):14, ('deg', 523):14, ('deg', 524):14,
    ('deg', 525):14, ('deg', 526):14, ('deg', 527):14, ('deg', 528):14, ('deg', 529):14, ('deg', 530):14,
    ('deg', 531):14, ('deg', 532):14, ('deg', 533):14, ('deg', 534):14, ('deg', 535):14, ('deg', 536):14,
    ('deg', 537):14, ('deg', 538):14, ('deg', 539):14, ('deg', 540):14, ('deg', 541):14, ('deg', 542):14,
    ('deg', 543):14, ('deg', 544):14, ('deg', 545):14, ('deg', 546):14, ('deg', 547):14, ('deg', 548):14,
    ('deg', 549):14, ('deg', 550):14, ('deg', 551):14, ('deg', 552):14, ('deg', 553):14, ('deg', 554):14,
    ('deg', 555):14, ('deg', 556):14, ('deg', 557):14, ('deg', 558):14, ('deg', 559):14, ('deg', 560):14,
    ('deg', 561):14, ('deg', 562):14, ('deg', 563):14, ('deg', 564):14, ('deg', 565):14, ('deg', 566):14,
    ('deg', 567):14, ('deg', 568):14, ('deg', 569):14, ('deg', 570):14, ('deg', 571):14, ('deg', 572):14,
    ('deg', 573):14, ('deg', 574):14, ('deg', 575):14, ('deg', 576):14, ('deg', 577):14, ('deg', 578):14,
    ('deg', 579):14, ('deg', 580):14, ('deg', 581):14, ('deg', 582):14, ('deg', 583):14, ('deg', 584):14,
    ('deg', 585):14, ('deg', 586):14, ('deg', 587):14, ('deg', 588):14, ('deg', 589):14, ('deg', 590):14,
    ('deg', 591):14, ('deg', 592):14, ('deg', 593):14, ('deg', 594):14, ('deg', 595):14, ('deg', 596):14,
    ('deg', 597):14, ('deg', 598):14, ('deg', 599):14, ('deg', 600):14, ('deg', 601):14, ('deg', 602):14,
    ('deg', 603):14, ('deg', 604):14, ('deg', 605):14, ('deg', 606):14, ('deg', 607):14, ('deg', 608):14,
    ('deg', 609):14, ('deg', 610):14, ('deg', 611):14, ('deg', 612):14, ('deg', 613):14, ('deg', 614):14,
    ('deg', 615):14, ('deg', 616):14, ('deg', 617):14, ('deg', 618):14, ('deg', 619):14, ('deg', 620):14,
    ('deg', 621):14, ('deg', 622):14, ('deg', 623):14, ('deg', 624):14, ('deg', 625):14, ('deg', 626):14,
    ('deg', 627):14, ('deg', 628):14, ('deg', 629):14, ('deg', 630):14, ('deg', 631):14, ('deg', 632):14,
    ('deg', 633):14, ('deg', 634):14, ('deg', 635):14, ('deg', 636):14, ('deg', 637):14, ('deg', 638):14,
    ('deg', 639):14, ('deg', 640):14, ('deg', 641):14, ('deg', 642):14, ('deg', 643):14, ('deg', 644):14,
    ('deg', 645):14, ('deg', 646):14, ('deg', 647):14, ('deg', 648):14, ('deg', 649):14, ('deg', 650):14,
    ('deg', 651):14, ('deg', 652):14, ('deg', 653):14, ('deg', 654):14, ('deg', 655):14, ('deg', 656):14,
    ('deg', 657):14, ('deg', 658):14, ('deg', 659):14, ('deg', 660):14, ('deg', 661):14, ('deg', 662):14,
    ('deg', 663):14, ('deg', 664):14, ('deg', 665):14, ('deg', 666):14, ('deg', 667):14, ('deg', 668):14,
    ('deg', 669):14, ('deg', 670):14, ('deg', 671):14, ('deg', 672):14, ('deg', 673):14, ('deg', 674):14,
    ('deg', 675):14, ('deg', 676):14, ('deg', 677):14, ('deg', 678):14, ('deg', 679):14, ('deg', 680):14,
    ('deg', 681):14, ('deg', 682):14, ('deg', 683):14, ('deg', 684):14, ('deg', 685):14, ('deg', 686):14,
    ('deg', 687):14, ('deg', 688):14, ('deg', 689):14, ('deg', 690):14, ('deg', 691):14, ('deg', 692):14,
    ('deg', 693):14, ('deg', 694):14,
}}


def marked_graph(chains):
    size = max(max(path) for path in chains)+1
    graph = [set() for _ in range(size)]
    for path in chains:
        for i,j in zip(path,path[1:]):
            graph[i].add(j)
            graph[j].add(i)
    distances = []
    for i in range(size):
        d = [size]*size
        d[i] = 0
        queue = [i]
        for v in queue:
            for w in graph[v]:
                if d[w]>d[v]+1:
                    d[w] = 1+d[v]
                    queue.append(w)
        distances.append(tuple(d))
    return graph,distances


def subdivided_k4(length):
    paths = {}
    next_vertex = 4
    for (u,v),steps in zip(combinations(range(4),2),(length,3,4-length,4-length,3,length)):
        path = (u,)+tuple(range(next_vertex,next_vertex+steps-1))+(v,)
        next_vertex += steps-1
        paths[u,v],paths[v,u] = path,path[::-1]
    group = []
    for p in permutations(range(4)):
        if any(len(path)!=len(paths[p[i],p[j]]) for (i,j),path in paths.items()):
            continue
        transform = list(p)+[0]*8
        for (i,j),path in paths.items():
            for u,v in zip(path,paths[p[i],p[j]]):
                transform[u] = v
        group.append(tuple(transform))
    chains = [paths[p] for p in combinations(range(4),2)]
    graph,distances = marked_graph(chains)
    return graph,distances,chains,group


def transformed(x,p):
    return tuple(x[i] for i in p)


def valid_chain(chain):
    return (not any(abs(a-b)>1 or a==b<3 for a,b in zip(chain,chain[1:]))
            and not any(v in (1,2,3) and a==b==v-1 for a,v,b in zip(chain,chain[1:],chain[2:])))


def k4_words(graph,distances,chains,group):
    words = []
    for corners in product(range(5),repeat=4):
        if any(tuple(corners[p[i]] for i in range(4))<corners for p in group):
            continue
        options = []
        for path in chains:
            lo,hi = corners[path[0]],corners[path[-1]]
            options.append([s for s in product(range(5),repeat=len(path)-2) if valid_chain((lo,)+s+(hi,))])
        for extra in product(*options):
            x = corners+sum(extra,())
            if any(transformed(x,p)<x for p in group) or (min(x)==0 and x not in distances):
                continue
            if min(x)==1:
                i = x.index(1)
                if x.count(1)!=1 or any(x[j]!=d+1 for j,d in enumerate(distances[i]) if d<=3):
                    continue
            if min(x)==2 and any(distances[i][j]<4 for i,j in combinations([i for i in range(12) if x[i]==2],2)):
                continue
            if any(not abs(x[i]-x[j])<=distances[i][j]<=x[i]+x[j] for i in range(12) for j in range(i)):
                continue
            if any(sum(x[j]==h-1 for j in graph[i])>1 for i,h in enumerate(x) if h in (1,2,3)):
                continue
            if any(sum(x[j]==3 for j in graph[i])+4-len(graph[i])<2 for i,h in enumerate(x) if h==4):
                continue
            if any(sum(x[j]==3 for j in graph[i])>2 for i,h in enumerate(x) if h==3):
                continue
            if sum(x[i]==x[j]==3 for i in range(12) for j in graph[i] if i<j)>4:
                continue
            words.append(x)
    return sorted(words)


def orbit_maps(words,group):
    transforms = defaultdict(list)
    orbits = []
    for x in words:
        images = set()
        for p in group:
            y = transformed(x,p)
            transforms[y].append(p)
            images.add(y)
        orbits.append(sorted(images))
    position = {y:tuple(min(p[i] for p in maps) for i in range(len(y))) for y,maps in transforms.items()}
    return orbits,position


def marked_edges(words,orbits,graph,group,distinct_parents=False):
    for n,x in enumerate(words):
        stabilizer = [p for p in group if transformed(x,p)==x]
        for m in range(n,len(words)):
            if min(x)==min(words[m])==1:
                continue
            for y in orbits[m]:
                if any(transformed(y,p)<y for p in stabilizer):
                    continue
                if n==m and any((transformed(y,p),transformed(x,p))<(x,y) for p in group):
                    continue
                if any(abs(v-w)>1 or v==w<3 for v,w in zip(x,y)):
                    continue
                if sum(v==w==3 for v,w in zip(x,y))>3:
                    continue
                far = {i for i,v in enumerate(x) if v==y[i]==4}
                if any(graph[i]&far for i in far):
                    continue
                if distinct_parents:
                    invalid = False
                    for i,v in enumerate(x):
                        if v!=3 or y[i]!=3:
                            continue
                        a = next((j for j in graph[i] if x[j]==2),-1)
                        b = next((j for j in graph[i] if y[j]==2),-1)
                        if a==b and (a!=-1 or len(graph[i])==3):
                            invalid = True
                            break
                    if invalid:
                        continue
                yield n,m,x,y


def check_subdivisions_204():
    for length in (1,2):
        graph,distances,chains,group = subdivided_k4(length)
        words = k4_words(graph,distances,chains,group)
        orbits,pos = orbit_maps(words,group)
        sectors = [min(p[i] for p in group) for i in range(12)]
        weights = K4_CERTIFICATES[length]
        parents = {y:tuple(weights.get(('p',n,j),0) for j in pos[y]) for n,orb in enumerate(orbits) for y in orb}
        for n,x in enumerate(words):
            cost = weights['cnt']-4*weights['deg',n]
            cost += sum(weights.get(('D',sectors[i],d),0) for i,d in enumerate(x))
            cost -= sum(parents[x][i] for i,v in enumerate(x) if v in (1,2,3))
            assert cost>=0
        total = 0
        for n,m,x,y in marked_edges(words,orbits,graph,group):
            cost = weights['deg',n]+weights['deg',m]
            cost += sum(parents[x][i] for i,d in enumerate(x) if d in (1,2,3) and y[i]==d-1)
            cost += sum(parents[y][i] for i,d in enumerate(y) if d in (1,2,3) and x[i]==d-1)
            assert cost>=0
            total += 1
        target = 102*weights['cnt']+sum(weights.get(('D',v,d),0)*s for v in sectors
                                        for d,s in enumerate((1,4,12,36,49)))
        assert (len(words),total,target)=={1:(647,319060,-11932),2:(695,322188,-11840)}[length]
        print('204 edges, girth seven: subdivided K4 excluded;',length,total,target)


THETA_204_WEIGHTS = {
    'cnt':350, ('deg', 0):-14307, ('D', 0, 3):4793, ('D', 2, 1):-38719, ('D', 2, 2):-14187,
    ('D', 4, 1):-37177, ('p', 0, 4):-3329, ('D', 5, 2):-1950, ('D', 4, 3):1945, ('Z', (0, 4)):29248,
    ('deg', 1):-13031, ('D', 0, 2):-19000, ('D', 4, 2):-24333, ('p', 1, 4):372, ('p', 1, 6):-1428,
    ('Z', (4, 5)):24082, ('deg', 2):-12716, ('p', 2, 0):-488, ('p', 2, 1):-6162, ('D', 2, 3):1977,
    ('D', 5, 1):-16196, ('fsum', 2, 9):24832, ('Z', (0, 2)):39484, ('deg', 4):-4125, ('deg', 5):37793,
    ('D', 0, 4):-3765, ('p', 5, 6):-81832, ('deg', 6):-19824, ('p', 6, 0):-50070, ('fsum', 6, 1):194947,
    ('p', 6, 6):-104081, ('deg', 7):-76687, ('fsum', 7, 1):262139, ('p', 7, 4):-30060, ('fsum', 7, 6):20117,
    ('deg', 8):-22644, ('D', 5, 4):5591, ('fsum', 8, 8):21734, ('Z', (2, 3)):29967, ('deg', 13):1184,
    ('p', 14, 5):-7530, ('p', 15, 9):-2359, ('deg', 16):-2003, ('p', 16, 0):-7287, ('p', 16, 5):-31072,
    ('fsum', 16, 8):6390, ('fsum', 16, 9):6557, ('deg', 18):1184, ('p', 18, 0):-4696, ('p', 18, 6):-27335,
    ('fsum', 18, 9):6557, ('deg', 19):-29159, ('p', 19, 4):9893, ('fsum', 19, 5):15927, ('fsum', 19, 6):6557,
    ('p', 21, 9):1059, ('deg', 24):18811, ('p', 25, 2):18141, ('p', 25, 7):646, ('deg', 26):336,
    ('deg', 27):1199, ('deg', 28):10636, ('deg', 30):8541, ('deg', 31):18591, ('deg', 33):-1432,
    ('p', 33, 1):11686, ('deg', 35):-3019, ('p', 35, 1):3112, ('fsum', 35, 3):774, ('fsum', 35, 8):-10853,
    ('fsum', 35, 9):6557, ('p', 36, 0):21179, ('deg', 37):1174, ('p', 37, 2):10892, ('deg', 38):-2942,
    ('p', 38, 0):36149, ('p', 38, 4):2966, ('p', 38, 7):942, ('deg', 39):-9881, ('fsum', 39, 3):22867,
    ('p', 39, 4):25018, ('p', 39, 5):-2444, ('p', 39, 6):-19386, ('p', 39, 7):17063, ('fsum', 39, 8):-13008,
    ('fsum', 39, 9):6557, ('deg', 40):823, ('deg', 42):3394, ('horizontal', 42, 6):3949, ('deg', 43):823,
    ('deg', 44):10614, ('deg', 45):7944, ('p', 45, 0):-35788, ('fsum', 45, 6):9544, ('fsum', 45, 8):15927,
    ('horizontal', 46, 6):2321, ('deg', 47):12395, ('p', 47, 0):-27800, ('fsum', 47, 5):5823, ('fsum', 47, 9):6557,
    ('deg', 48):21708, ('p', 48, 0):-29335, ('p', 48, 1):-28225, ('p', 48, 2):-37117, ('p', 48, 4):-8432,
    ('fsum', 48, 5):7298, ('fsum', 48, 6):6557, ('p', 49, 9):3628, ('deg', 51):-8658, ('p', 51, 9):18181,
    ('deg', 52):-3430, ('p', 52, 0):-2109, ('p', 52, 3):-2567, ('deg', 53):517, ('p', 54, 2):5169,
    ('deg', 55):3088, ('deg', 57):1380, ('p', 57, 9):252, ('p', 58, 7):545, ('p', 59, 4):10540,
    ('deg', 60):5181, ('fsum', 60, 5):7558, ('deg', 62):-3589, ('p', 62, 9):8533, ('deg', 63):-7962,
    ('deg', 64):-40624, ('p', 64, 0):5587, ('fsum', 64, 1):25802, ('fsum', 64, 3):23296, ('fsum', 64, 8):21734,
    ('p', 64, 9):37727, ('deg', 65):-34651, ('p', 65, 0):5587, ('fsum', 65, 1):44479, ('fsum', 65, 3):23296,
    ('fsum', 65, 8):15927, ('fsum', 65, 9):-963, ('p', 66, 4):12394, ('p', 68, 0):40699, ('p', 69, 7):3937,
    ('deg', 70):876, ('horizontal', 70, 5):3085, ('deg', 71):-23986, ('fsum', 71, 1):25088, ('p', 71, 2):24010,
    ('p', 71, 4):17446, ('fsum', 71, 5):21734, ('p', 71, 6):-16600, ('deg', 72):-18791, ('p', 72, 2):11893,
    ('fsum', 72, 5):21734, ('p', 72, 6):6052, ('fsum', 72, 8):15927, ('fsum', 72, 9):15927, ('deg', 73):673,
    ('deg', 74):780, ('p', 79, 8):23849, ('deg', 83):5134, ('p', 83, 5):14903, ('deg', 84):5134,
    ('p', 84, 8):13321, ('deg', 87):921, ('deg', 89):13345, ('deg', 98):4448, ('p', 98, 8):15588,
    ('deg', 99):-4351, ('fsum', 99, 4):18985, ('p', 99, 6):-17392, ('fsum', 99, 7):470, ('p', 99, 8):27996,
    ('p', 100, 2):4424, ('deg', 102):5134, ('p', 102, 8):8211, ('p', 105, 5):18430, ('p', 106, 9):155,
    ('horizontal', 108, 1):1796, ('p', 108, 3):2366, ('horizontal', 109, 1):3576, ('deg', 111):3112, ('deg', 112):760,
    ('deg', 113):3112, ('deg', 115):760, ('deg', 116):760, ('deg', 118):1853, ('deg', 120):1117,
    ('p', 121, 5):368, ('deg', 122):760, ('deg', 123):7866, ('deg', 125):3112, ('deg', 126):3112,
    ('p', 128, 0):-6494, ('p', 128, 2):-8056, ('p', 128, 8):736, ('deg', 129):3112, ('deg', 130):2828,
    ('p', 130, 0):-8490, ('p', 130, 2):-31619, ('fsum', 130, 3):20117, ('fsum', 130, 8):583, ('deg', 134):2588,
    ('deg', 135):1117, ('horizontal', 135, 6):2801, ('p', 140, 1):990, ('deg', 141):760, ('p', 141, 4):-562,
    ('deg', 143):3543, ('p', 143, 1):2836, ('p', 143, 8):9801, ('deg', 144):2588, ('deg', 145):1984,
    ('p', 145, 1):15255, ('deg', 148):698, ('deg', 150):7804, ('deg', 154):1117, ('p', 154, 1):1811,
    ('p', 159, 1):2904, ('p', 166, 8):7986, ('deg', 170):1447, ('p', 170, 1):9436, ('deg', 172):6682,
    ('deg', 174):1853, ('p', 174, 1):9030, ('p', 174, 6):5255, ('p', 178, 5):1860, ('deg', 180):10883,
    ('deg', 182):1447, ('deg', 183):11498, ('deg', 187):-5512, ('fsum', 187, 2):13342, ('fsum', 187, 3):13342,
    ('p', 187, 7):-36219, ('fsum', 187, 8):15927, ('fsum', 187, 9):-2677, ('deg', 188):-21692, ('p', 188, 0):-2308,
    ('fsum', 188, 2):13342, ('fsum', 188, 7):24832, ('p', 188, 8):-40078, ('deg', 189):-70466, ('p', 189, 0):59980,
    ('fsum', 189, 2):13342, ('fsum', 189, 7):-40112, ('fsum', 189, 8):165937, ('deg', 191):1317, ('deg', 194):1317,
    ('deg', 195):1317, ('deg', 197):3599, ('p', 197, 8):2315, ('deg', 198):2588, ('p', 199, 0):2904,
    ('p', 199, 4):7636, ('horizontal', 199, 6):3894, ('deg', 202):580, ('horizontal', 202, 7):3018, ('p', 202, 8):1403,
    ('deg', 204):1317, ('p', 204, 4):3608, ('horizontal', 204, 7):6629, ('fsum', 205, 2):2601, ('p', 205, 4):-22124,
    ('deg', 206):5001, ('deg', 207):-19047, ('p', 207, 1):-18460, ('fsum', 207, 3):13342, ('p', 207, 4):-6188,
    ('p', 207, 5):4931, ('fsum', 207, 6):24832, ('fsum', 207, 7):24832, ('p', 207, 8):-6518, ('fsum', 207, 9):24832,
    ('deg', 208):2588, ('p', 208, 0):10368, ('deg', 209):-15195, ('p', 209, 0):20293, ('p', 209, 1):6822,
    ('fsum', 209, 2):-1496, ('fsum', 209, 3):13342, ('p', 209, 4):-10606, ('p', 209, 5):15093, ('fsum', 209, 6):24832,
    ('fsum', 209, 7):6557, ('fsum', 209, 8):-29576, ('fsum', 209, 9):6557, ('deg', 220):9059, ('p', 222, 8):4793,
    ('p', 224, 1):2904, ('p', 230, 4):9948, ('p', 232, 1):10859, ('p', 233, 5):4793, ('deg', 234):-3246,
    ('p', 234, 0):7589, ('fsum', 234, 7):6557, ('fsum', 235, 4):5753, ('fsum', 235, 5):-1074, ('deg', 238):1162,
    ('p', 238, 3):2132, ('deg', 239):307, ('deg', 240):9118, ('p', 241, 2):10438, ('p', 241, 3):2883,
    ('deg', 242):1162, ('p', 242, 0):15453, ('deg', 243):3518, ('p', 243, 3):2227, ('horizontal', 243, 4):5669,
    ('deg', 244):7223, ('p', 244, 0):-3198, ('deg', 248):1054, ('p', 248, 8):12291, ('horizontal', 249, 4):2964,
    ('deg', 252):921, ('horizontal', 252, 4):2723, ('deg', 256):5490, ('p', 256, 9):2207, ('deg', 259):3865,
    ('p', 259, 6):472, ('p', 260, 6):4389, ('deg', 261):921, ('p', 261, 4):-4510, ('p', 261, 6):15208,
    ('fsum', 261, 7):1687, ('p', 261, 8):11588, ('p', 262, 6):6184, ('deg', 263):5388, ('p', 263, 6):9000,
    ('deg', 267):6282, ('p', 267, 9):8106, ('p', 270, 0):8856, ('p', 270, 3):1146, ('p', 270, 5):-8477,
    ('p', 270, 8):13321, ('deg', 271):4671, ('p', 271, 9):3794, ('deg', 273):-14623, ('fsum', 273, 1):13007,
    ('p', 273, 2):-3030, ('p', 273, 3):8151, ('fsum', 273, 4):16318, ('p', 273, 5):-1655, ('deg', 274):-9629,
    ('fsum', 274, 1):24222, ('p', 274, 3):5549, ('fsum', 274, 4):24832, ('p', 274, 5):-28795, ('fsum', 274, 7):-4884,
    ('fsum', 274, 8):15927, ('p', 274, 9):-1820, ('deg', 275):-4406, ('fsum', 275, 1):6557, ('p', 275, 2):-4430,
    ('p', 275, 3):1160, ('fsum', 275, 6):2336, ('fsum', 275, 7):6557, ('deg', 276):-14913, ('p', 276, 0):8394,
    ('fsum', 276, 1):50577, ('fsum', 276, 4):2307, ('fsum', 276, 5):-14232, ('p', 276, 6):14298, ('deg', 277):-5921,
    ('p', 277, 0):22286, ('fsum', 277, 1):35724, ('p', 277, 2):-21251, ('fsum', 277, 4):-41440, ('fsum', 277, 5):15927,
    ('p', 277, 6):1280, ('fsum', 277, 7):6557, ('fsum', 277, 8):6557, ('fsum', 277, 9):183, ('horizontal', 279, 0):3339,
    ('deg', 285):1117, ('deg', 286):1275, ('p', 286, 9):741, ('p', 291, 8):7911, ('horizontal', 292, 2):5221,
    ('p', 293, 4):10705, ('p', 294, 5):5172, ('p', 295, 6):78812, ('deg', 298):1275, ('deg', 300):6339,
    ('deg', 302):1733, ('horizontal', 312, 0):3270, ('deg', 314):1117, ('p', 317, 9):2957, ('p', 319, 5):456,
    ('deg', 320):1733, ('deg', 321):760, ('p', 322, 6):10938, ('deg', 323):1707, ('p', 324, 0):5707,
    ('p', 325, 9):10002, ('p', 326, 8):4533, ('p', 330, 8):17854, ('deg', 331):2588, ('deg', 333):2079,
    ('p', 333, 7):6601, ('horizontal', 334, 9):4533, ('deg', 335):244, ('p', 336, 8):17854, ('deg', 337):599,
    ('horizontal', 338, 0):11834, ('p', 339, 2):2055, ('p', 340, 6):85475, ('p', 341, 2):10010, ('deg', 342):2006,
    ('deg', 344):9962, ('deg', 345):1323, ('deg', 347):1733, ('deg', 351):1733, ('p', 353, 2):4839,
    ('deg', 354):2441, ('deg', 356):4709, ('p', 356, 6):4549, ('p', 357, 6):880, ('horizontal', 358, 0):2482,
    ('p', 358, 4):4181, ('deg', 360):1544, ('p', 361, 5):8252, ('deg', 362):1733, ('p', 362, 9):9620,
    ('deg', 363):415, ('deg', 364):1733, ('p', 364, 9):6663, ('deg', 365):8370, ('p', 365, 6):10938,
    ('deg', 366):8370, ('deg', 367):8569, ('p', 367, 3):1707, ('horizontal', 374, 5):646, ('deg', 375):1117,
    ('p', 375, 0):1811, ('p', 375, 5):517, ('deg', 376):1275, ('p', 376, 0):-6586, ('p', 376, 3):6551,
    ('p', 376, 7):4890, ('p', 377, 4):2248, ('deg', 378):915, ('horizontal', 378, 7):3937, ('p', 378, 8):1403,
    ('p', 379, 0):7300, ('deg', 380):915, ('p', 380, 0):11892, ('p', 381, 4):15569, ('p', 381, 8):-6036,
    ('p', 381, 9):-4832, ('deg', 382):-20433, ('p', 382, 0):-15223, ('fsum', 382, 2):28325, ('p', 382, 3):-18111,
    ('p', 382, 5):7165, ('fsum', 382, 6):20117, ('fsum', 382, 7):24832, ('p', 382, 8):-6655, ('fsum', 382, 9):20117,
    ('deg', 383):-18591, ('p', 383, 0):15500, ('fsum', 383, 1):25492, ('fsum', 383, 2):8560, ('p', 383, 3):-21184,
    ('p', 383, 5):15803, ('fsum', 383, 6):8120, ('fsum', 383, 7):5041, ('fsum', 383, 8):3607, ('p', 383, 9):-191,
    ('deg', 384):-33277, ('fsum', 384, 2):28325, ('p', 384, 3):10561, ('p', 384, 5):17710, ('fsum', 384, 6):20117,
    ('fsum', 384, 7):6557, ('fsum', 384, 9):34262, ('horizontal', 385, 0):9320, ('p', 388, 6):72920, ('deg', 389):5277,
    ('deg', 391):2864, ('p', 391, 3):3142, ('p', 392, 3):6347, ('deg', 393):9970, ('deg', 405):2219,
    ('p', 405, 3):3270, ('p', 406, 3):1160, ('p', 409, 6):5339, ('deg', 410):511, ('p', 410, 6):8609,
    ('p', 413, 3):8151, ('deg', 416):2440, ('deg', 417):7809, ('p', 417, 3):366, ('p', 419, 3):1146,
    ('p', 420, 9):5836, ('deg', 421):3780, ('deg', 422):-1478, ('fsum', 422, 2):3021, ('fsum', 422, 4):2307,
    ('p', 422, 5):714, ('p', 423, 0):-15657, ('fsum', 423, 1):4523, ('fsum', 423, 2):28325, ('p', 423, 3):-10859,
    ('fsum', 423, 4):3021, ('p', 423, 5):-1503, ('p', 423, 9):2738, ('deg', 424):-3010, ('p', 424, 0):2591,
    ('fsum', 424, 2):6083, ('p', 424, 3):1160, ('fsum', 424, 4):13595, ('p', 424, 5):-10207, ('fsum', 424, 6):5378,
    ('fsum', 424, 7):721, ('fsum', 424, 9):1488, ('deg', 425):1696, ('p', 425, 6):5695, ('deg', 426):3613,
    ('p', 426, 0):2651, ('fsum', 426, 1):12895, ('fsum', 426, 2):9255, ('p', 426, 3):-16331, ('p', 426, 6):-10028,
    ('fsum', 426, 8):3383, ('deg', 427):-18686, ('p', 427, 0):18938, ('fsum', 427, 2):23062, ('p', 427, 3):8151,
    ('fsum', 427, 4):6557, ('fsum', 427, 5):7203, ('fsum', 427, 6):5734, ('deg', 430):1317, ('p', 430, 8):8218,
    ('deg', 432):1317, ('fsum', 434, 3):1309, ('p', 434, 4):-4844, ('p', 434, 6):-16558, ('p', 434, 8):21538,
    ('fsum', 434, 9):1309, ('deg', 435):2588, ('deg', 437):556, ('fsum', 437, 3):3061, ('p', 437, 5):2710,
    ('horizontal', 438, 9):9510, ('deg', 439):244, ('deg', 440):-4514, ('fsum', 440, 1):1991, ('fsum', 440, 2):3751,
    ('fsum', 440, 6):5358, ('fsum', 440, 7):8454, ('p', 440, 8):20479, ('p', 440, 9):-19093, ('deg', 441):-22192,
    ('fsum', 441, 1):2224, ('fsum', 441, 2):13342, ('fsum', 441, 3):9587, ('p', 441, 5):7129, ('fsum', 441, 6):20117,
    ('fsum', 441, 7):-5898, ('fsum', 441, 8):15927, ('p', 441, 9):10766, ('deg', 443):2705, ('deg', 444):3058,
    ('deg', 445):2705, ('deg', 447):3441, ('deg', 448):4789, ('p', 448, 6):776, ('deg', 449):9962,
    ('deg', 450):1323, ('p', 450, 6):1943, ('deg', 451):2881, ('deg', 453):2147, ('p', 453, 6):1946,
    ('deg', 454):5417, ('p', 454, 6):1946, ('deg', 455):1544, ('p', 455, 9):11388, ('deg', 456):1969,
    ('deg', 457):6152, ('deg', 458):5417, ('deg', 459):1317, ('p', 459, 9):14885, ('deg', 460):6475,
    ('deg', 461):381, ('deg', 462):5741, ('p', 462, 6):14264, ('deg', 463):3783, ('fsum', 463, 2):10471,
    ('p', 463, 6):14264, ('deg', 464):4709, ('p', 464, 9):8223, ('deg', 465):1969, ('p', 465, 6):8462,
    ('deg', 467):1317, ('p', 467, 9):9114, ('deg', 468):5006, ('deg', 469):8276, ('p', 469, 0):-5954,
    ('deg', 470):1544, ('p', 470, 9):28511, ('deg', 471):2705, ('deg', 472):-18762, ('p', 472, 0):-16884,
    ('fsum', 472, 1):839, ('fsum', 472, 2):13342, ('fsum', 472, 3):20073, ('p', 472, 5):-6683, ('fsum', 472, 6):20117,
    ('fsum', 472, 8):15927, ('p', 472, 9):37057, ('deg', 473):-6517, ('fsum', 473, 4):6557, ('fsum', 473, 5):15927,
    ('p', 473, 6):-1321, ('deg', 474):-3215, ('p', 474, 0):-1175, ('fsum', 474, 1):378, ('fsum', 474, 3):989,
    ('fsum', 474, 5):5158, ('p', 474, 6):20082, ('fsum', 474, 8):1740, ('p', 475, 4):1786, ('p', 476, 4):7166,
    ('deg', 478):-13110, ('p', 478, 4):45173, ('deg', 480):3294, ('deg', 481):8504, ('p', 484, 7):7528,
    ('deg', 489):10822, ('deg', 492):13063, ('p', 492, 9):7800, ('deg', 496):3294, ('p', 496, 4):8430,
    ('deg', 499):3294, ('p', 499, 4):20838, ('deg', 501):1117, ('p', 501, 4):11315, ('deg', 502):1114,
    ('deg', 503):3294, ('deg', 505):-33816, ('fsum', 505, 0):60257, ('p', 505, 2):5375, ('p', 505, 4):2983,
    ('p', 505, 5):31051, ('p', 506, 6):20995, ('p', 507, 2):10495, ('deg', 508):-15061, ('fsum', 508, 0):60257,
    ('fsum', 508, 1):25802, ('p', 508, 2):-20012, ('fsum', 508, 3):9970, ('p', 508, 4):17005, ('p', 508, 5):48680,
    ('p', 508, 6):10342, ('p', 508, 7):-39563, ('p', 508, 9):-46226, ('deg', 509):-4819, ('p', 509, 2):23294,
    ('deg', 510):955, ('p', 510, 2):-303, ('fsum', 510, 3):5301, ('fsum', 510, 7):13723, ('deg', 511):-13822,
    ('fsum', 511, 0):31789, ('fsum', 511, 1):2477, ('fsum', 511, 3):12006, ('p', 511, 5):-22404, ('fsum', 511, 7):20117,
    ('p', 511, 8):-12249, ('fsum', 511, 9):20117, ('deg', 512):6767, ('fsum', 512, 0):33898, ('p', 512, 2):-29599,
    ('fsum', 512, 3):23296, ('p', 512, 4):4597, ('p', 512, 5):-28062, ('fsum', 512, 8):4868, ('p', 512, 9):-32000,
    ('deg', 513):-8228, ('fsum', 513, 0):6934, ('p', 513, 2):-25277, ('fsum', 513, 3):23296, ('p', 513, 4):6526,
    ('p', 513, 6):13321, ('fsum', 513, 9):10235, ('p', 515, 2):2054, ('deg', 516):4428, ('p', 516, 7):7419,
    ('deg', 517):10033, ('p', 517, 7):4181, ('deg', 518):1544, ('deg', 519):2476, ('deg', 520):1914,
    ('p', 520, 9):14922, ('deg', 522):5077, ('p', 522, 2):271, ('deg', 523):2476, ('p', 523, 2):12912,
    ('deg', 524):1914, ('p', 524, 2):2258, ('p', 524, 9):18193, ('deg', 526):-582, ('p', 526, 2):13885,
    ('deg', 527):3617, ('p', 527, 4):9919, ('fsum', 527, 5):3179, ('p', 527, 6):2500, ('deg', 528):-6994,
    ('fsum', 528, 0):23055, ('fsum', 528, 1):14413, ('p', 528, 2):-10221, ('fsum', 528, 5):13342, ('p', 528, 6):-7419,
    ('p', 528, 8):-1834, ('fsum', 528, 9):725, ('deg', 529):1149, ('fsum', 529, 1):1798, ('p', 529, 2):-1681,
    ('fsum', 529, 3):1129, ('p', 529, 4):-14021, ('fsum', 529, 5):21442, ('p', 529, 6):-3127, ('fsum', 529, 7):1488,
    ('fsum', 530, 5):13342, ('p', 530, 6):-3808, ('p', 531, 2):23320, ('p', 531, 4):27501, ('p', 531, 8):-6900,
    ('p', 531, 9):-15911, ('deg', 532):-1269, ('fsum', 532, 0):2601, ('p', 532, 2):2855, ('fsum', 532, 3):2601,
    ('p', 532, 4):-1293, ('fsum', 532, 8):15927, ('p', 532, 9):-7956, ('horizontal', 534, 6):3598, ('p', 534, 8):4654,
    ('deg', 535):2352, ('p', 535, 2):942, ('p', 535, 9):17754, ('deg', 537):-15523, ('fsum', 537, 0):26276,
    ('fsum', 537, 1):16906, ('p', 537, 2):-3841, ('fsum', 537, 4):4849, ('p', 537, 5):-5253, ('fsum', 537, 8):15927,
    ('p', 537, 9):9369, ('p', 538, 2):9518, ('fsum', 538, 5):5145, ('p', 538, 6):-5129, ('deg', 539):-2393,
    ('fsum', 539, 0):4851, ('p', 539, 2):-897, ('p', 539, 6):11510, ('fsum', 539, 8):1811, ('deg', 540):-1066,
    ('fsum', 540, 0):369, ('deg', 541):2705, ('deg', 542):3058, ('deg', 543):2705, ('p', 543, 4):-1340,
    ('p', 543, 7):-2077, ('deg', 545):-1227, ('fsum', 545, 0):2519, ('p', 545, 5):-4339, ('p', 545, 8):-1251,
    ('deg', 548):2558, ('deg', 549):2881, ('deg', 553):6152, ('p', 553, 5):-662, ('p', 553, 7):4127,
    ('deg', 556):6475, ('p', 556, 4):-3594, ('deg', 557):-1805, ('p', 557, 4):12051, ('fsum', 557, 5):2202,
    ('p', 557, 7):-1093, ('fsum', 557, 8):2202, ('fsum', 557, 9):1488, ('deg', 558):-19412, ('fsum', 558, 0):4348,
    ('fsum', 558, 2):7279, ('p', 558, 4):9251, ('fsum', 558, 5):14228, ('fsum', 558, 7):20117, ('p', 558, 8):-16407,
    ('H', 4):6660, ('H', 0):9240, ('far', 2, 9):12408, ('far', 5, 1):10040, ('far', 6, 1):70928,
    ('far', 7, 1):131061, ('far', 7, 6):10050, ('H', 5):7956, ('far', 16, 8):3187, ('far', 16, 9):3270,
    ('far', 18, 9):3270, ('far', 19, 5):7956, ('far', 19, 6):3270, ('H', 2):9151, ('far', 8, 8):10859,
    ('dir', (4, 0)):1179, ('dir', (4, 5)):4569, ('far', 35, 3):379, ('far', 35, 8):-5434, ('far', 51, 1):10040,
    ('far', 64, 1):12893, ('far', 64, 3):11640, ('far', 64, 8):10859, ('far', 65, 1):22231, ('far', 65, 3):11640,
    ('far', 65, 8):7956, ('far', 39, 3):11426, ('far', 39, 8):-6512, ('far', 60, 5):3771, ('far', 71, 1):12536,
    ('far', 71, 5):10859, ('far', 72, 5):10859, ('far', 72, 8):7956, ('far', 72, 9):7956, ('far', 39, 9):3270,
    ('far', 45, 6):4764, ('far', 45, 8):7956, ('far', 47, 5):2904, ('far', 47, 9):3270, ('far', 48, 5):3641,
    ('far', 48, 6):3270, ('dir', (0, 2)):8614, ('dir', (0, 4)):6133, ('dir', (5, 4)):1452, ('far', 130, 3):10050,
    ('far', 187, 2):6663, ('far', 187, 3):6663, ('far', 187, 9):-1346, ('far', 188, 2):6663, ('far', 188, 7):12408,
    ('far', 189, 2):6663, ('far', 189, 7):-20064, ('far', 99, 4):9484, ('far', 99, 7):227, ('far', 205, 2):1293,
    ('far', 207, 3):6663, ('far', 207, 6):12408, ('far', 207, 7):12408, ('far', 207, 9):12408, ('far', 209, 2):-756,
    ('far', 209, 3):6663, ('far', 209, 6):12408, ('far', 209, 7):3270, ('far', 209, 9):3270, ('far', 209, 8):-14796,
    ('far', 234, 7):3270, ('far', 235, 4):2868, ('far', 235, 5):-545, ('far', 243, 1):5117, ('far', 249, 1):2195,
    ('far', 260, 1):10040, ('far', 261, 7):836, ('far', 262, 1):10040, ('far', 269, 1):6731, ('far', 271, 1):10040,
    ('far', 273, 1):6496, ('far', 273, 4):8151, ('far', 274, 1):12103, ('far', 274, 4):12408, ('far', 274, 7):-2450,
    ('far', 274, 8):7956, ('far', 275, 1):3270, ('far', 275, 6):1160, ('far', 275, 7):3270, ('far', 276, 1):26894,
    ('far', 276, 4):1146, ('far', 276, 5):-7124, ('far', 277, 1):17854, ('far', 277, 4):-20728, ('far', 277, 5):7956,
    ('far', 277, 7):3270, ('far', 277, 8):3270, ('far', 277, 9):84, ('far', 245, 1):1108, ('far', 284, 1):646,
    ('far', 382, 2):14155, ('far', 382, 6):10050, ('far', 382, 7):12408, ('far', 383, 1):12738, ('far', 383, 2):4272,
    ('far', 383, 6):4052, ('far', 383, 7):2513, ('far', 383, 8):1796, ('far', 384, 2):14155, ('far', 384, 6):10050,
    ('far', 384, 7):3270, ('far', 434, 3):646, ('far', 437, 3):1523, ('far', 440, 1):988, ('far', 440, 2):1868,
    ('far', 440, 6):2671, ('far', 440, 7):4219, ('far', 441, 1):1104, ('far', 441, 2):6663, ('far', 441, 3):4785,
    ('far', 441, 6):10050, ('far', 441, 7):-2957, ('far', 441, 8):7956, ('far', 382, 9):10050, ('far', 384, 9):17123,
    ('far', 434, 9):646, ('far', 35, 9):3270, ('far', 308, 1):2571, ('far', 317, 1):1709, ('far', 322, 1):1683,
    ('far', 388, 1):10040, ('far', 390, 1):8432, ('far', 392, 1):10040, ('far', 398, 1):2195, ('far', 409, 1):487,
    ('far', 411, 1):7356, ('far', 420, 1):10040, ('far', 423, 1):2254, ('far', 423, 2):14155, ('far', 423, 4):1503,
    ('far', 425, 1):10040, ('far', 426, 1):6439, ('far', 426, 2):4619, ('far', 426, 8):1683, ('far', 463, 2):5228,
    ('far', 472, 1):411, ('far', 472, 2):6663, ('far', 472, 3):10028, ('far', 472, 8):7956, ('far', 473, 4):3270,
    ('far', 473, 5):7956, ('far', 474, 1):181, ('far', 474, 3):487, ('far', 474, 5):2571, ('far', 474, 8):862,
    ('far', 472, 6):10050, ('far', 422, 2):1502, ('far', 422, 4):1146, ('far', 424, 2):3034, ('far', 424, 4):6790,
    ('far', 424, 7):353, ('far', 427, 2):11523, ('far', 427, 4):3270, ('far', 427, 5):3594, ('far', 424, 9):736,
    ('far', 424, 6):2681, ('far', 427, 6):2859, ('dir', (2, 0)):1257, ('dir', (2, 3)):3746, ('far', 65, 9):-490,
    ('far', 484, 0):10040, ('far', 488, 0):8430, ('far', 489, 0):10040, ('far', 515, 0):10040, ('far', 522, 0):10040,
    ('far', 528, 0):11520, ('far', 528, 1):7199, ('far', 528, 9):355, ('far', 537, 0):13130, ('far', 537, 1):8445,
    ('far', 537, 4):2416, ('far', 483, 0):2580, ('far', 507, 0):10040, ('far', 510, 3):2642, ('far', 510, 7):6854,
    ('far', 511, 0):15886, ('far', 511, 1):1231, ('far', 511, 3):5995, ('far', 511, 7):10050, ('far', 511, 9):10050,
    ('far', 527, 5):1581, ('far', 528, 5):6663, ('far', 537, 8):7956, ('far', 130, 8):283, ('far', 517, 0):10040,
    ('far', 478, 0):10040, ('far', 495, 0):3675, ('far', 508, 0):30120, ('far', 508, 1):12893, ('far', 508, 3):4977,
    ('far', 512, 0):16941, ('far', 512, 3):11640, ('far', 529, 1):891, ('far', 529, 3):556, ('far', 529, 5):10713,
    ('far', 529, 7):736, ('far', 538, 5):2564, ('far', 475, 0):10040, ('far', 505, 0):30120, ('far', 509, 0):10040,
    ('far', 512, 8):2426, ('far', 513, 0):3459, ('far', 513, 3):11640, ('far', 526, 0):10040, ('far', 530, 5):6663,
    ('far', 532, 0):1293, ('far', 532, 3):1293, ('far', 532, 8):7956, ('far', 539, 0):2417, ('far', 539, 8):897,
    ('far', 513, 9):5110, ('far', 545, 0):1251, ('far', 540, 0):177, ('far', 557, 5):1093, ('far', 557, 9):736,
    ('far', 557, 8):1093, ('far', 558, 0):2166, ('far', 558, 2):3631, ('far', 558, 5):7106, ('far', 558, 7):10050,
    ('far', 187, 8):7956, ('far', 189, 8):82961, ('surplus', 4):12408, ('surplus', 0):30120, ('surplus', 5):10859,
    ('surplus', 2):14155, ('hhi', 0):16, ('hhi', 2):16, ('hhi', 4):16, ('hhi', 5):16,
    ('zhi', (2, 3)):16, ('zhi', (0, 2)):16, ('zhi', (0, 4)):16, ('zhi', (4, 5)):16,
}


def theta_204_words(graph,distances,group):
    words = []
    for i,j in product(range(5),repeat=2):
        if not abs(i-j)<=3<=i+j:
            continue
        options = [[s for s in product(range(5),repeat=r) if valid_chain((i,)+s+(j,))] for r in (2,3)]
        for a,b,c in product(options[0],options[1],options[1]):
            x = (i,j)+a+b+c
            if min(x)==0 and x not in distances:
                continue
            if min(x)==1:
                k = x.index(1)
                if x.count(1)!=1 or any(x[l]!=1+d for l,d in enumerate(distances[k]) if d<=2):
                    continue
            if any(not abs(x[l]-x[k])<=distances[l][k]<=x[l]+x[k] for l in range(10) for k in range(l)):
                continue
            if any(sum(x[k]==v-1 for k in graph[l])>1 for l,v in enumerate(x) if v in (1,2,3)):
                continue
            if any(sum(x[k]==3 for k in graph[l])+4-len(graph[l])<2 for l,v in enumerate(x) if v==4):
                continue
            if sum(x[l]==x[k]==3 for l in range(10) for k in graph[l] if l<k)>4:
                continue
            if not any(transformed(x,p)<x for p in group):
                words.append(x)
    return sorted(words)


def check_theta_204():
    chains = ((0,2,3,1),(0,4,5,6,1),(0,7,8,9,1))
    graph,distances = marked_graph(chains)
    group = (tuple(range(10)),(0,1,2,3,7,8,9,4,5,6),(1,0,3,2,6,5,4,9,8,7),(1,0,3,2,9,8,7,6,5,4))
    words = theta_204_words(graph,distances,group)
    orbits,pos = orbit_maps(words,group)
    assert len(words)==561
    def wt(*key):
        return THETA_204_WEIGHTS.get(key, {'deg':24,'fsum':16}.get(key[0],0))
    vertex = [min(p[i] for p in group) for i in range(10)]
    edges = [(i,j) for i in range(10) for j in graph[i] if i<j]
    direction = {(i,j):min((p[i],p[j]) for p in group) for i in range(10) for j in graph[i]}
    edge = {(i,j):min(tuple(sorted((p[i],p[j]))) for p in group) for i,j in edges}
    coeff = THETA_204_WEIGHTS['cnt']
    for n,x in enumerate(words):
        cost = coeff-4*wt('deg',n)
        for i,d in enumerate(x):
            rep = pos[x][i]
            cost += wt('D',vertex[i],d)
            if d in (1,2,3):
                cost -= wt('p',n,rep)
            if d==3:
                cost -= 2*wt('horizontal',n,rep)
                assert wt('horizontal',n,rep)>=0
            if d==4:
                cost -= wt('fsum',n,rep)
        cost += sum(wt('Z',edge[i,j]) for i,j in edges if x[i]==x[j]==3)
        assert cost>=0
        for i in set(pos[x]):
            if x[i]!=4:
                continue
            lower = max(2,sum(x[j]==3 for j in graph[i]))
            upper = 4-sum(x[j]==4 for j in graph[i])
            for parents in range(lower,upper+1):
                cost = wt('fsum',n,i)-parents*wt('far',n,i)+(parents-2)*wt('surplus',vertex[i])
                if parents==3:
                    cost -= 2*sum(wt('dir',direction[i,j]) for j in graph[i] if x[j]==4)
                assert cost>=0
    # Precompute the oriented incidence weights for each distance word.
    weights = {}
    for n,orb in enumerate(orbits):
        for x in orb:
            weights[x] = tuple((wt('far' if d==4 else 'p',n,pos[x][i]),
                                wt('horizontal',n,pos[x][i])+wt('H',vertex[i]))
                               for i,d in enumerate(x))
    overlap = [(i,j,wt('dir',direction[i,j])) for i in range(10) for j in graph[i] if wt('dir',direction[i,j])]
    count = 0
    for n,m,x,y in marked_edges(words,orbits,graph,group,distinct_parents=True):
        cost = wt('deg',n)+wt('deg',m)
        for u,v in ((x,y),(y,x)):
            cost += sum(weights[u][i][0] for i,d in enumerate(u) if d and v[i]==d-1)
            cost += sum(weights[u][i][1] for i,d in enumerate(u) if d==v[i]==3)
        cost += 2*sum(t for i,j,t in overlap if x[i]==y[i]==4 and x[j]==y[j]==3)
        assert cost>=0
        count += 1
    target = coeff*102
    for i in range(10):
        v = vertex[i]
        cost = -2*wt('H',v)+wt('hlo',v)+wt('hhi',v)+2*wt('surplus',v)
        cost -= 2*sum(wt('dir',direction[i,j]) for j in graph[i])
        assert cost>=0 and wt('hlo',v)<=0<=wt('hhi',v)
        target += sum(wt('D',v,d)*s for d,s in enumerate((1,4,12,36,49)))
        target += 10*wt('surplus',v)+2*wt('hlo',v)+4*wt('hhi',v)
    for i,j in edges:
        e = edge[i,j]
        lower = 2 if i in chains[0] and j in chains[0] else 1
        cost = -wt('Z',e)+wt('zlo',e)+wt('zhi',e)+4*wt('dir',direction[i,j])+4*wt('dir',direction[j,i])
        assert cost>=0 and wt('zlo',e)<=0<=wt('zhi',e)
        target += lower*wt('zlo',e)+3*wt('zhi',e)
    assert count==89611 and target==-463088
    print('204 edges, girth seven: isometric theta excluded;',count,'edge types, signed total',target)


def check_mixed_three_204():
    # A six-cycle uses directions 0,1. The four-edge detour starts in direction 2.
    for extra_face in (3,5,9,12):
        faces = (5,6,extra_face)
        b = tuple(sum(has(f,i) for f in faces) for i in DIRS)
        rho = tuple(bound-int(i==2) for i,bound in enumerate(b))
        cyclic = sum(1<<i for i in DIRS if b[i])
        records = set()
        for dup in product(*(range(1+(1 if i<2 else 2)-int(bool(b[i]))) for i in DIRS)):
            for sp in special_lists(1,dup,True,1,cyclic):
                limit = sum((x.extra-int(x.repeat>=0))*(4-x.a)-2*int(x.a in (1,4)) for x in sp)
                if limit<0:
                    continue
                cap = [min(limit,(4,3,0)[int(i<2)+dup[i]]-b[i]) for i in DIRS]
                for sig in product(*(range(v+1) for v in cap)):
                    if sum(sig)>limit or (limit-sum(sig))%2:
                        continue
                    for overlap in overlap_degrees(sig):
                        for p in completions(1,dup,sp,overlap,2,1,rho,49):
                            for i in DIRS:
                                candidates = sum(x.a<4 and (x.mask | (1<<i))==15 for x in sp)
                                if p.singles[i] and p.triples[i]+candidates<3:
                                    break
                            else:
                                records.add((p,sig))
        if extra_face!=12:
            assert not records
        else:
            assert len(records)==3
            assert {p.duplicates for p,sig in records}=={(0,0,0,0),(0,0,0,1)}
            assert all(not any(p.singles) and p.fours==0 and sig[:3]==(0,0,0) for p,sig in records)
    print('204 edges: three heptagons at a hexagon vertex force direction pairs 02,12,23.')


def check_disjoint_204():
    for cycles,size in (((3,3),6),((3,5),4),((3,12),0)):
        records = no_seven_profiles_204(cycles,positive_neighbor=True)
        assert len(records)==size
        assert all(max(sig)<=2 and not any(p.singles) for p,sig in records)
    print('204 edges: disjoint-cycle boundary at two hexagons has 6, 4, 0 local records.')


TWO_HEXAGON_WEIGHTS = {
    'sum':200, ('deg', 0):12, ('s', 3, 1):-4628994, ('p', 0, 3):1283684, ('s', 4, 2):7422299,
    ('s', 3, 3):-1509622, ('deg', 1):2362348, ('s', 0, 1):-3434392, ('s', 3, 2):2898364, ('p', 1, 3):-1181168,
    ('deg', 2):-1283672, ('s', 0, 3):3894399, ('s', 2, 2):-2357302, ('s', 4, 1):-4799055, ('p', 2, 4):2725491,
    ('s', 3, 4):-1509622, ('deg', 3):293409, ('p', 3, 3):-146698, ('deg', 4):-803366, ('deg', 5):-2796092,
    ('s', 2, 3):3597564, ('deg', 6):1181772, ('s', 0, 4):-322573, ('p3l', 6, 8):-3187611, ('deg', 7):1435868,
    ('p', 7, 0):4137823, ('deg', 8):-97468, ('p', 8, 0):-399763, ('p3l', 8, 5):-986907, ('deg', 9):12,
    ('p3l', 9, 5):-2491275, ('p3l', 9, 6):-1641116, ('p4h', 9, 7):124129, ('p4l', 9, 8):-1508238, ('deg', 10):-879510,
    ('p3h', 10, 2):894009, ('deg', 11):2362348, ('p3l', 11, 4):-5028168, ('deg', 12):680208, ('p3h', 12, 0):451331,
    ('p3l', 12, 4):-3550240, ('deg', 13):-16647, ('p3h', 13, 0):410018, ('deg', 14):1441819, ('deg', 15):1217119,
    ('p3h', 15, 0):789498, ('deg', 16):3379227, ('p', 16, 3):-525075, ('p3l', 16, 7):-1900425, ('deg', 17):4427179,
    ('p', 17, 3):-5608928, ('p4h', 17, 7):1131758, ('deg', 18):3379227, ('p', 18, 3):-1475288, ('deg', 19):2669396,
    ('p3h', 19, 0):184755, ('p3l', 19, 1):-1525829, ('p3l', 19, 7):-3178166, ('deg', 20):2850136, ('p3l', 20, 1):-1867660,
    ('p', 20, 3):-4031884, ('deg', 21):1973578, ('p3l', 21, 0):-786161, ('p3l', 21, 4):-2285816, ('deg', 22):1482166,
    ('p3l', 22, 0):-1475577, ('p3l', 22, 4):-1907346, ('deg', 23):97492, ('deg', 24):12, ('p4h', 24, 1):2334289,
    ('p', 24, 3):-219107, ('p3l', 24, 4):-1064577, ('p3l', 24, 7):-1443570, ('deg', 25):1646486, ('p3l', 25, 0):-1492532,
    ('p', 25, 3):-238401, ('p3l', 25, 4):-1351397, ('p3l', 25, 8):-1492532, ('deg', 26):-86352, ('p3h', 26, 0):81920,
    ('p4h', 26, 1):1350990, ('p', 26, 3):-301027, ('p3l', 26, 4):-876290, ('deg', 27):1158526, ('p3l', 27, 0):-1264881,
    ('p4h', 27, 1):906427, ('p3l', 27, 4):-3824346, ('deg', 28):153954, ('p3l', 28, 4):-1748093, ('p3l', 28, 8):-1264627,
    ('deg', 29):12, ('p3l', 29, 0):-4443, ('p3l', 29, 4):-3142414, ('deg', 30):221713, ('p3h', 30, 0):657821,
    ('p3l', 30, 5):-1492532, ('deg', 31):-494028, ('p3h', 31, 0):2002278, ('p3l', 31, 5):-269348, ('deg', 32):-589686,
    ('p3h', 32, 0):687178, ('p4l', 32, 4):-397524, ('deg', 33):6391206, ('p4h', 33, 0):98983, ('p3h', 33, 2):1104839,
    ('p3l', 33, 3):-3925738, ('deg', 34):3142426, ('p3l', 34, 2):-272370, ('p3l', 34, 3):-2179760, ('p3l', 34, 6):-1800767,
    ('deg', 35):1594163, ('p4h', 35, 1):1202386, ('p3l', 35, 3):-1889228, ('p3l', 35, 5):-1601255, ('p3l', 35, 6):-2157050,
    ('deg', 36):1748105, ('p3h', 36, 2):1802147, ('p3l', 36, 3):-1142502, ('p3l', 36, 7):-2173285, ('deg', 37):1216016,
    ('p3h', 37, 2):1789925, ('p3l', 37, 3):-1158857, ('deg', 38):3040502, ('p3l', 38, 2):-3023831, ('p3l', 38, 3):-3056050,
    ('deg', 39):863784, ('p4l', 39, 0):-490206, ('p3l', 39, 2):-899821, ('p3l', 39, 3):-2635795, ('p3l', 39, 5):-709830,
    ('p3l', 39, 6):-2889009, ('p4h', 39, 8):615755, ('deg', 40):2405051, ('p3l', 40, 2):-1708185, ('p3l', 40, 3):-4066393,
    ('p3l', 40, 7):-2999053, ('deg', 41):910619, ('p3l', 41, 2):-1250705, ('p3l', 41, 3):-1312751, ('deg', 42):12,
    ('p4l', 42, 0):-1098981, ('p3l', 42, 2):-1001944, ('p3l', 42, 3):-1308992, ('p4h', 42, 5):455304, ('deg', 43):153954,
    ('p3l', 43, 3):-2838699, ('p3l', 43, 7):-793429, ('deg', 44):552702, ('p3l', 44, 2):-2607142, ('p3l', 44, 3):-1812010,
    ('p4h', 44, 5):178959, ('deg', 45):12, ('p3l', 45, 2):-1891533, ('p3l', 45, 3):-2198581, ('p4h', 45, 6):334681,
    ('deg', 46):529597, ('p3h', 46, 2):847466, ('p3l', 46, 4):-3025937, ('deg', 47):-1142044, ('p3h', 47, 2):1482154,
    ('deg', 48):-241232, ('p3l', 48, 2):-388770, ('p4l', 48, 4):-185965, ('deg', 49):5522301, ('p3l', 49, 3):-3482048,
    ('deg', 50):1142068, ('p3l', 50, 3):-1179581, ('p3l', 50, 6):-1987571, ('deg', 51):639499, ('p3l', 51, 5):-1819283,
    ('deg', 52):425204, ('p3l', 52, 3):-481051, ('deg', 53):594025, ('p3l', 53, 3):-877028, ('deg', 54):241256,
    ('p3l', 54, 3):-2711041, ('deg', 55):-334669, ('p3l', 55, 3):-2361501, ('p3l', 55, 5):-709830, ('p3l', 55, 6):-2361501,
    ('deg', 56):413628, ('p3l', 56, 3):-2720226, ('p3l', 56, 7):-1629620, ('deg', 57):-910595, ('p3l', 57, 3):-709830,
    ('deg', 58):-910595, ('p3l', 58, 3):-1450894, ('deg', 59):-1351436, ('p3l', 59, 3):-1149762, ('p4l', 59, 5):-128078,
    ('deg', 60):-910595, ('p3l', 60, 3):-709830, ('deg', 61):-1479515, ('p3l', 61, 3):-695818, ('deg', 62):-97468,
    ('p3l', 62, 4):-3146857, ('deg', 63):-1257096, ('p4h', 63, 0):57526, ('p4l', 63, 3):-942653, ('deg', 64):-1293358,
    ('p4l', 64, 3):-377538, ('kl', 0):-4216972, ('kh', 0):3, ('kl', 2):-3597564, ('kh', 2):3,
    ('kh', 3):3, ('kh', 4):3, ('part', 4, 4):-1412478, ('part', 5, 7):2504757, ('part', 6, 7):10,
    ('part', 7, 7):-8341807, ('part', 8, 4):10, ('part', 9, 4):2504757, ('part', 9, 7):10, ('part', 10, 4):-69699,
    ('part', 12, 7):-680186, ('part', 13, 4):-680186, ('part', 15, 7):-680186, ('part', 17, 7):680206, ('part', 20, 7):657356,
    ('part', 22, 7):680206, ('part', 23, 4):680206, ('part', 25, 7):-69699, ('part', 26, 7):680206, ('part', 28, 7):-69699,
    ('part', 29, 7):680206, ('part', 30, 4):-513101, ('part', 31, 4):-3583815, ('part', 31, 7):1360402, ('part', 32, 4):10,
    ('part', 34, 7):10, ('part', 35, 7):10, ('part', 37, 7):10, ('part', 38, 4):10, ('part', 39, 4):-203837,
    ('part', 39, 7):-69699, ('part', 40, 4):133806, ('part', 41, 4):-2852282, ('part', 41, 7):10, ('part', 42, 4):10,
    ('part', 43, 4):-69699, ('part', 44, 4):-69699, ('part', 45, 4):10, ('part', 45, 7):10, ('part', 47, 7):10,
    ('part', 48, 4):-680186, ('part', 50, 7):2504757, ('part', 51, 7):10, ('part', 53, 7):116679, ('part', 54, 4):1597786,
    ('part', 55, 4):157643, ('part', 55, 7):-69699, ('part', 56, 4):-1268013, ('part', 57, 4):-1621534, ('part', 57, 7):10,
    ('part', 58, 4):-69699, ('part', 59, 4):10, ('part', 60, 4):-810762, ('part', 61, 4):-69699, ('part', 61, 7):10,
    ('part', 63, 7):10, ('part', 64, 4):10, ('par', 4, 4):-779479, ('par', 5, 7):1354297, ('par', 6, 7):101923,
    ('par', 7, 7):-4289996, ('par', 8, 4):101923, ('par', 9, 4):1354297, ('par', 9, 7):-130705, ('par', 10, 4):-153942,
    ('par', 34, 7):101923, ('par', 35, 7):-130705, ('par', 37, 7):-340098, ('par', 38, 4):101923, ('par', 39, 7):-153942,
    ('par', 41, 4):-1324223, ('par', 41, 7):-340098, ('par', 42, 4):-130705, ('par', 44, 4):-153942, ('par', 45, 4):-130705,
    ('par', 45, 7):-340098, ('par', 48, 4):-680196, ('par', 12, 7):-680196, ('par', 40, 4):168821, ('par', 43, 4):-153942,
    ('par', 47, 7):-340098, ('par', 13, 4):-680196, ('par', 50, 7):1354297, ('par', 51, 7):-130705, ('par', 53, 7):-281764,
    ('par', 15, 7):-680196, ('par', 54, 4):900811, ('par', 55, 4):180740, ('par', 55, 7):-153942, ('par', 57, 4):-708849,
    ('par', 57, 7):-340098, ('par', 56, 4):-532088, ('par', 60, 4):-524473, ('par', 58, 4):-153942, ('par', 61, 4):-153942,
    ('par', 61, 7):-340098, ('par', 20, 7):-11425, ('par', 59, 4):-130705, ('par', 64, 4):-340098, ('par', 63, 7):-340098,
    ('par', 30, 4):-375643, ('par', 31, 4):-1911000, ('par', 31, 7):340098, ('par', 25, 7):-153942, ('par', 28, 7):-153942,
    ('par', 32, 4):-340098, ('tag', (4, (3, 5), (2,), 1)):633009, ('tag', (4, (3, 5), (2,), 2)):-146470, ('tag', (4, (3, 5), (), 1)):1528069, ('tag', (4, (3, 5), (), 2)):203847,
    ('tag', (4, (3, 5), (), 3)):1558143, ('tag', (4, (3, 5), (), 4)):2912440, ('tag', (4, (3,), (), 1)):4051821, ('tag', (4, (3,), (), 2)):-238175, ('tag', (4, (3,), (), 3)):-392116,
    ('tag', (4, (), (), 2)):-680196, ('tag', (4, (), (), 3)):-340098, ('root', 4):700, ('B', 4):8, ('M', 4, 0):101923,
    ('M', 4, 1):101923, ('M', 4, 2):-340098, ('M', 4, 3):-340098,
}


def two_hexagon_words(graph,distances,paths,group):
    words = []
    for i,j in product(range(5),repeat=2):
        if i>j or not abs(i-j)<=2<=i+j:
            continue
        choices = []
        for path in paths:
            candidates = []
            for middle in product(range(5),repeat=len(path)-2):
                line = (i,)+middle+(j,)
                if any(abs(t-u)>1 or t==u<4 for t,u in zip(line,line[1:])):
                    continue
                if any(h<=2 and a==b==h-1 for a,h,b in zip(line,line[1:],line[2:])):
                    continue
                candidates.append(middle)
            choices.append(candidates)
        for arms in product(*choices):
            x = (i,j)+sum(arms,())
            if any(transformed(x,p)<x for p in group) or (min(x)==0 and x not in distances):
                continue
            if min(x)==1:
                s = x.index(1)
                if x.count(1)!=1 or any(x[t]!=h+1 for t,h in enumerate(distances[s]) if h<=3):
                    continue
            if min(x)==2:
                nearby = [v for v,t in enumerate(x) if t==2]
                if any(distances[a][b] in (1,3) or
                       (distances[a][b]==2 and any(distances[a][z]+distances[z][b]==2 for z in paths[0]))
                       for a,b in combinations(nearby,2)):
                    continue
            if any(not abs(x[a]-x[b])<=distances[a][b]<=x[a]+x[b] for a in range(9) for b in range(a)):
                continue
            parents = [sum(x[t]==d-1 for t in graph[i]) for i,d in enumerate(x)]
            if any(p>(1 if d<=2 else 2) for p,d in zip(parents,x) if d<4):
                continue
            if sum(p==2 and d==3 for p,d in zip(parents,x))<=2:
                words.append(x)
    return sorted(words)


def check_two_hexagons_204():
    paths = ((0,2,1),(0,3,4,5,1),(0,6,7,8,1))
    graph,distances = marked_graph(paths)
    group = (tuple(range(9)),(0,1,2,6,7,8,3,4,5),(1,0,2,5,4,3,8,7,6),(1,0,2,8,7,6,5,4,3))
    words = two_hexagon_words(graph,distances,paths,group)
    orbits,pos = orbit_maps(words,group)
    sector = [min(p[i] for p in group) for i in range(9)]
    antipodes = defaultdict(set)
    for path in paths[1:]:
        cycle = paths[0]+path[-2:0:-1]
        for i,v in enumerate(cycle):
            antipodes[v].add(cycle[(i+3)%6])
    def tag(i,mask,opp,a):
        return min((p[i],tuple(sorted(p[j] for j in mask)),tuple(sorted(p[z] for z in opp)),a) for p in group)
    def wt(*key):
        return TWO_HEXAGON_WEIGHTS.get(key,0)
    def options_at_middle():
        root = 4
        neighbor = sorted(graph[root])
        found = set()
        for cycles in ((3,),(3,3),(3,5),(3,12)):
            profiles = [(p,(0,)*4) for p in no_seven_profiles_204(cycles)]
            profiles += no_seven_profiles_204(cycles,positive_neighbor=True)
            for p,sig in profiles:
                for perm in permutations(DIRS):
                    if any(sig[perm[k]] or not len(antipodes[t])<=p.side(perm[k])[1]<=2
                           for k,t in enumerate(neighbor)):
                        continue
                    c = (1<<perm[0])+(1<<perm[1])
                    if c not in cycles:
                        continue
                    ordered_cycles = list(cycles)
                    ordered_cycles.remove(c)
                    ordered_cycles.insert(0,c)
                    extra = tuple(z for z in p.specials if z.extra)
                    ordinary = [z for z in p.specials if not z.extra]
                    ordinary += [Special(1<<i,0,-1) for i in DIRS for _ in range(p.singles[i])]
                    ordinary += [Special(15^(1<<i),0,-1) for i in DIRS for _ in range(p.triples[i])]
                    ordinary += [Special(15,0,-1)]*p.fours
                    fixed = ordinary+list(extra)
                    margins = tuple(27-sum(has(cc,i) for cc in cycles)-p.duplicates[i]-
                                    sum(has(z.mask,i) for z in fixed) for i in perm)
                    def visible(z,marked):
                        mask = [t for k,t in enumerate(neighbor) if has(z.mask,perm[k])]
                        return tag(root,mask,(2,) if marked else (),z.a)
                    for ex in set(permutations(extra)):
                        if any(z.mask & ordered_cycles[j//2] != ordered_cycles[j//2] for j,z in enumerate(ex)):
                            continue
                        pattern = [visible(z,False) for z in ordinary]+[visible(z,i<2) for i,z in enumerate(ex)]
                        found.add((p.k,tuple(sorted(pattern)),margins,any(sig)))
        return found

    for n,x in enumerate(words):
        cost = TWO_HEXAGON_WEIGHTS['sum']-4*wt('deg',n)
        for i,d in enumerate(x):
            p = pos[x][i]
            cost += wt('s',sector[i],d)
            if d in (1,2):
                cost -= wt('p',n,p)
            if d==3:
                lo = 1+int(x in distances and distances.index(x) in antipodes[i])
                hi = 2 if len(antipodes[i])<2 else lo
                cost -= lo*wt('p3l',n,p)+hi*wt('p3h',n,p)
                assert wt('p3l',n,p)<=0<=wt('p3h',n,p)
            if d==4:
                b = sum(x[t]==3 for t in graph[i])
                lo,hi = max(1,b-1),min(4,b+5-len(graph[i]))
                if any(x[t]==4 for t in graph[i]):
                    hi = min(hi,3)
                cost -= lo*wt('p4l',n,p)+hi*wt('p4h',n,p)
                assert wt('p4l',n,p)<=0<=wt('p4h',n,p)
                if sector[i]==4:
                    cost -= wt('part',n,p)
        assert cost>=0
        for p in set(pos[x]):
            if sector[p]!=4 or x[p]!=4:
                continue
            mask = [t for t in graph[p] if x[t]==3]
            opp = [t for t in antipodes[p] if x[t]==1]
            for a in DIRS:
                cost = wt('part',n,p)-(a+1)*wt('par',n,p)+wt('tag',tag(p,mask,opp,a+1))
                assert cost>=0
    num = 0
    for n,m,x,y in marked_edges(words,orbits,graph,group):
        if any(a==b==3 for a,b in zip(x,y)):
            continue
        num += 1
        cost = wt('deg',n)+wt('deg',m)
        for k,s,t in ((n,x,y),(m,y,x)):
            for i,d in enumerate(s):
                if t[i]!=d-1:
                    continue
                p = pos[s][i]
                if d in (1,2):
                    cost += wt('p',k,p)
                elif d in (3,4):
                    cost += wt('p%dl'%d,k,p)+wt('p%dh'%d,k,p)
                    if d==4 and sector[i]==4:
                        cost += wt('par',k,p)
        assert cost>=0
    options = options_at_middle()
    for k,fixed,margins,boundary in options:
        cost = wt('root',4)-sum(wt('tag',f) for f in fixed)
        cost -= (49+k-len(fixed))*wt('B',4)+sum(wt('M',4,i)*j for i,j in enumerate(margins))
        assert cost>=0
    for m in (3,5,6,9,10,12):
        mask = [t for k,t in enumerate(sorted(graph[4])) if has(m,k)]
        assert wt('B',4)-wt('tag',tag(4,mask,(),2))+sum(wt('M',4,i) for i in DIRS if has(m,i))>=0
    target = TWO_HEXAGON_WEIGHTS['sum']*102+sector.count(4)*wt('root',4)
    for v in sector:
        assert wt('s',v,3)-wt('s',v,4)+wt('kl',v)+wt('kh',v)>=0
        assert wt('kl',v)<=0<=wt('kh',v)
        target += sum(wt('s',v,d)*s for d,s in enumerate((1,4,12,36,49)))
        target += wt('kl',v)*len(antipodes[v])+2*wt('kh',v)
    assert (len(words),num,len(options),target)==(65,293,454,-9978220)
    print('204 disjoint cycles: two hexagons cannot share a two-edge path;',num,'edge types, signed total',target)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run python3 check.py with assertions enabled.')
    check_layers()
    check_no_seven()
    check_seven_core()
    check_disjoint_boundary()
    check_mixed()
    check_hexagon_distance_words()
    check_204()
    check_unique_204()
    check_low_204()
    check_four_arms_204()
    check_subdivisions_204()
    check_theta_204()
    check_mixed_three_204()
    check_disjoint_204()
    check_two_hexagons_204()
