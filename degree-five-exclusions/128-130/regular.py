"""Root types and DIMACS for the remaining 52-vertex regular case."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, combinations_with_replacement, permutations, product

DIRECTIONS = tuple(range(5))
PAIRS = tuple(combinations(DIRECTIONS, 2))
S5 = tuple(permutations(DIRECTIONS))


def canonical(blocks):
    return min(tuple(sorted(tuple(sorted(p[i] for i in block)) for block in blocks))
               for p in S5)


def parent_types(b):
    """Enumerate excess-parent partitions, then the actual direction subsets."""
    subsets = [s for k in range(2, 6) for s in combinations(DIRECTIONS, k)]
    cases = set()

    def extend(prefix, start, excess):
        if excess == 0:
            cases.add(canonical(prefix))
            return
        for index in range(start, len(subsets)):
            s = subsets[index]
            if len(s) - 1 <= excess:
                extend(prefix + [s], index, excess - len(s) + 1)

    extend([], 0, b)
    return sorted(cases)


def degree_types(j):
    """(n1,n2,n3,n4,n5) for a root attaining max I in a square-free graph."""
    result = []
    for r, x, y in product(range(7), range(27), range(6)):
        e = 31 - 5*j - 2*(r+x) - 6*y
        n2 = 2*j - 2 - 2*r + x + 2*y
        n3 = 26 - r - x - y - n2
        if n2 >= 0 and n3 >= 0 and x >= 4*r and x-4*r <= e <= 3*j:
            result.append((r, n2, n3, x, y))
    return sorted(result)


@dataclass(frozen=True)
class Case:
    name: str
    b: int
    j: int
    multiple: tuple = ()
    counts: tuple = ()
    masks: tuple = ()
    square_profile: tuple = ()


def cases():
    all_cases = []
    for j in range(7):
        for i, counts in enumerate(degree_types(j), 1):
            masks = ()
            if j == 6:
                masks = ((0, 1),)*5 + ((2, 3, 4),)*8 + ((2, 3),)*5 + ((0, 1, 4),)*8
            all_cases.append(Case(f'free-{j}-{i:02}', 0, j, counts=counts, masks=masks))
    for b in (1, 2, 3):
        for i, multiple in enumerate(parent_types(b), 1):
            # A triple parent pays at least six more units in (6)/2 than 9B allows.
            extra = sum(3*(len(s)-1)*(len(s)-2) for s in multiple)
            for j in range((31-10*b-extra)//5 + 1):
                all_cases.append(Case(f'square-{b}-{i:02}-{j}', b, j, multiple))
    return {case.name: case for case in all_cases}


def neg(lit):
    return not lit if isinstance(lit, bool) else -lit


class CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []

    def var(self):
        self.nvars += 1
        return self.nvars

    def add(self, *args):
        if any(x is True for x in args):
            return
        lits = tuple(dict.fromkeys(x for x in args if x is not False))
        self.clauses.append(lits)

    def either(self, terms):
        if any(t is True for t in terms):
            return True
        lits = [t for t in terms if t is not False]
        if len(lits) <= 1:
            return lits[0] if lits else False
        out = self.var()
        self.add(-out, *lits)
        for t in lits:
            self.add(-t, out)
        return out

    def both(self, a, b):
        if a is False or b is False:
            return False
        if a is True:
            return b
        if b is True:
            return a
        out = self.var()
        self.add(-out, a)
        self.add(-out, b)
        self.add(-a, -b, out)
        return out

    def thresholds(self, terms, k):
        """The jth output means that at least j+1 inputs hold."""
        fixed = sum(t is True for t in terms)
        inputs = [t for t in terms if type(t) is int]
        prev = [True] + [False]*max(0, k-fixed)
        for i, lit in enumerate(inputs, 1):
            cur = prev.copy()
            for j in range(1, min(i, len(prev)-1)+1):
                # cur[j] iff prev[j] or (prev[j-1] and lit)
                out = self.var()
                self.add(neg(prev[j]), out)
                self.add(neg(prev[j-1]), -lit, out)
                self.add(-out, prev[j], prev[j-1])
                self.add(-out, prev[j], lit)
                cur[j] = out
            prev = cur
        return ([True]*fixed + prev[1:])[:k]

    def bound(self, terms, k, exact=False):
        fixed = sum(t is True for t in terms)
        terms = [t for t in terms if type(t) is int]
        k -= fixed
        if k < 0 or (exact and k > len(terms)):
            self.add()
        elif k == 0:
            for t in terms:
                self.add(-t)
        elif k == len(terms) and exact:
            for t in terms:
                self.add(t)
        elif len(terms) > k:
            if k == 1 and len(terms) <= 10:
                if exact:
                    self.add(*terms)
                for a,b in combinations(terms, 2):
                    self.add(-a, -b)
            else:
                th = self.thresholds(terms, k+1)
                self.add(neg(th[k]))
                if exact:
                    self.add(th[k-1])

    def lex(self, left, right, guard=True):
        eq = guard
        for a, b in zip(left, right):
            if type(a) is type(b) and a == b:
                continue
            self.add(neg(eq), a, neg(b))
            nxt = self.var()
            self.add(neg(eq), a, b, nxt)
            self.add(neg(eq), neg(a), neg(b), nxt)
            eq = nxt

    def write(self, filename):
        with open(filename, 'w') as f:
            f.write(f'p cnf {self.nvars} {len(self.clauses)}\n')
            for row in self.clauses:
                f.write(' '.join(map(str, row)) + ' 0\n')


def six_pentagon_edges(vertices):
    """Two copies of a subdivided five-vertex graph, joined at their leaves."""
    edges = set()
    leaves = []
    for start in (0, 13):
        left = vertices[start:start+5]
        right = vertices[start+5:start+13]
        # The complement on the left is a path of length two plus an edge.
        omitted = {(0,1), (0,2), (3,4)}
        pairs = [pair for pair in combinations(range(5), 2) if pair not in omitted]
        for (i,j), y in zip(pairs, right):
            edges.update(((left[i],y), (left[j],y)))
        edges.add((left[0],right[-1]))
        leaves.append(right[-1])
    edges.add(tuple(leaves))
    return edges


def encode(case):
    cnf = CNF()
    edges = {}
    nbr = [set() for _ in range(52)]

    def put(x, y, fixed=False):
        assert x < y and (x,y) not in edges
        edges[x,y] = True if fixed else cnf.var()
        nbr[x].add(y)
        nbr[y].add(x)
        return edges[x,y]

    def get(x, y):
        return edges.get((min(x,y), max(x,y)), False)

    parents = list(case.multiple)
    if case.square_profile:
        data, rr, left_counts = case.square_profile
        parents = [tuple(i for i in DIRECTIONS if s & (1<<i)) for s,vals in data]

    for i in DIRECTIONS:
        parents += [(i,)]*(4-sum(i in p for p in parents if len(p)>1))
    v2 = tuple(range(6, 6+len(parents)))
    u = tuple(range(6+len(parents), 52))
    branches = [[z for z, par in zip(v2, parents) if i in par] for i in DIRECTIONS]
    assert all(len(branch) == 4 for branch in branches)
    for i in DIRECTIONS:
        put(0, i+1, True)
        for z in branches[i]:
            put(i+1, z, True)
    masks = dict(zip(u, case.masks))
    a = {}
    if case.counts:
        a = dict(zip(u, [k for k, v in enumerate(case.counts, 1) for _ in range(v)]))
    if masks:
        a = {x: len(masks[x]) for x in u}
    if a:
        assert set(a) == set(u)

    owner = {}
    normal = {}
    if case.square_profile:
        available = iter(u)
        tagged_right = Counter()
        tagged_left = Counter()

        def point(mask, singletons, shared=None):
            x = next(available)
            masks[x] = tuple(i for i in DIRECTIONS if mask & (1<<i))
            normal[x] = tuple(i for i in DIRECTIONS if singletons & (1<<i))
            a[x] = len(normal[x]) + int(shared is not None)
            owner[x] = shared

        for z,(s,vals) in zip(v2,data):
            for v in vals:
                point(s|v,v,z)
                if v:
                    tagged_right[31^(s|v)] += 1
                else:
                    tagged_left[s] += 1
        for s,k in zip((i for i in range(32) if i.bit_count()==2),left_counts):
            h = 3*k + tagged_left[s]
            twice_right = h + rr.count(s) - tagged_right[s]
            assert twice_right >= 0 and twice_right % 2 == 0
            for _ in range(k-tagged_left[s]):
                point(s,s)
            for _ in range(twice_right//2-tagged_right[s]):
                point(31^s,31^s)
        assert next(available,None) is None
    i_v = [16 - sum(i in m for m in masks.values()) for i in DIRECTIONS] if masks and case.b==0 else None
    if case.square_profile and case.j>0:
        i_v = [16-sum(i in m for m in masks.values())-
               sum(i in pa for pa in case.multiple) for i in DIRECTIONS]
    first_only = {i: next(z for z in branches[i] if len(parents[z-6])==1)
                  for i in DIRECTIONS if i_v and i_v[i] == 1}
    inc = []
    for z, t in combinations(v2, 2):
        if case.square_profile and (len(parents[z-6])>1 or len(parents[t-6])>1): continue
        if i_v and any(i_v[i] == 0 or (i in first_only and z != first_only[i])
                       for i in parents[z-6]):
            continue
        if i_v and any(i_v[i] == 0 or (i in first_only and t != first_only[i])
                       for i in parents[t-6]):
            continue
        if case.j and set(parents[z-6]).isdisjoint(parents[t-6]):
            inc.append(put(z,t))
    cnf.bound(inc, case.j, True)
    if i_v:
        for i in DIRECTIONS:
            cnf.bound([get(z,t) for z in branches[i] for t in v2 if t not in branches[i]],
                      i_v[i], True)
    for x in u:
        for z in v2:
            if case.square_profile:
                if owner[x] == z:
                    put(z,x,True)
                elif len(parents[z-6]) == 1 and parents[z-6][0] in normal[x]:
                    put(z,x)
            elif not masks or set(parents[z-6]) <= set(masks[x]):
                put(z,x)
    fixed_h = six_pentagon_edges(u) if case.b == 0 and case.j == 6 else None
    for x, y in combinations(u, 2):
        if fixed_h is not None:
            if (x,y) in fixed_h:
                put(x, y, True)
            continue
        if a and (a[x] == 5 or a[y] == 5 or (not case.b and a[x]+a[y] < 5)):
            continue
        if masks and len(set(masks[x]) | set(masks[y])) != 5:
            continue
        if case.square_profile and len(masks[x])+len(masks[y])>5:
            missing = tuple(sorted(31^sum(1<<i for i in masks[z]) for z in (x,y)))
            if missing != tuple(rr): continue
        put(x, y)
    for z in v2:
        cnf.bound([get(z,t) for t in sorted(nbr[z])], 5, True)
    for x in u:
        if a:
            cnf.bound([get(x,z) for z in v2], a[x], True)
            cnf.bound([get(x,y) for y in u], 5-a[x], True)
        else:
            cnf.bound([get(x,t) for t in sorted(nbr[x])], 5, True)

    covers = {}
    for i in DIRECTIONS:
        for x in u:
            choices = [get(z,x) for z in branches[i]]
            if masks:
                cnf.bound(choices, int(i in masks[x]), True)
                covers[i,x] = i in masks[x]
            else:
                covers[i,x] = cnf.either(choices)
        for x,y in combinations(u, 2):
            if get(x,y) is not False:
                cnf.add(neg(get(x,y)), covers[i,x], covers[i,y])

    # Maximize the V2-U incidence matrix in row-major order.
    rowgroups = defaultdict(list)
    colgroups = defaultdict(list)
    for z, pa in zip(v2, parents):
        tag = z if case.square_profile and len(pa)>1 else None
        rowgroups[pa, z in first_only.values(), tag].append(z)
    for x in u:
        colgroups[x if fixed_h is not None else (masks.get(x, a.get(x, 0)), owner.get(x))].append(x)
    for group in rowgroups.values():
        for z,w in zip(group, group[1:]):
            cnf.lex([get(z,x) for x in u], [get(w,x) for x in u])
    for group in colgroups.values():
        for x,y in zip(group, group[1:]):
            cnf.lex([get(z,x) for z in v2], [get(z,y) for z in v2])

    near = {}
    excess = defaultdict(list)
    for x,y in combinations(range(52), 2):
        paths = [cnf.both(get(x,z),get(y,z)) for z in sorted(nbr[x] & nbr[y])]
        e = get(x,y)
        if e is not False:
            for p in paths:
                cnf.add(neg(e), neg(p))  # triangle-free
        if case.b == 0:
            cnf.bound(paths, 1)
        else:
            th = cnf.thresholds(paths, case.b+2)
            cnf.add(neg(th[-1]))
            if case.b==3: cnf.add(neg(th[3]))
            excess[x].extend(th[1:-1])
            excess[y].extend(th[1:-1])
        near[x,y] = cnf.either([e] + paths)
    for lits in excess.values():
        cnf.bound(lits, case.b)

    if case.b == 0:
        for i in DIRECTIONS:
            # Pentagons through i+1 containing the root, or with opposite edge in U.
            local = [get(z,t) for z in branches[i] for t in v2 if get(z,t) is not False]
            for x,y in combinations(u, 2):
                if get(x,y) is not False:
                    local.append(cnf.both(get(x,y), cnf.both(covers[i,x], covers[i,y])))
            cnf.bound(local, case.j)
    for (x,y), (z,t) in combinations(sorted(edges), 2):
        if len({x,y,z,t}) == 4:
            cnf.add(neg(get(x,y)), neg(get(z,t)),
                    *(near[min(a,b),max(a,b)] for a in (x,y) for b in (z,t)))
    return cnf


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('case', nargs='?')
    parser.add_argument('output', nargs='?')
    args = parser.parse_args()
    catalog = cases()
    if args.case is None:
        for name, item in catalog.items():
            print(name, item.multiple or item.counts)
    else:
        encode(catalog[args.case]).write(args.output)
