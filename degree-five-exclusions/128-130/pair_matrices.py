"""Nonisomorphic 3 by 3 parent tables of the pure opposite-pair vertices."""
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product

P3=tuple(permutations(range(3)))
MAPS=tuple(tuple(3*i+j for i in r for j in s) for r,s in product(P3,P3))


@lru_cache(None)
def tables(maximum=1):
    result=[[] for _ in range(13)]
    for m in product(range(3),repeat=9):
        rows=[m[3*i:3*i+3] for i in range(3)]+[m[i::3] for i in range(3)]
        if any(sum(r)>4 or r.count(2)>maximum for r in rows):continue
        if all(m<=tuple(m[i] for i in p) for p in MAPS):result[sum(m)].append(m)
    return result


def independent(maximum=1):
    # The rows are unordered and are generated as a multiset. Minimize over
    # column permutations, sorting the resulting three rows lexicographically.
    possible=[r for r in product(range(3),repeat=3) if sum(r)<=4 and r.count(2)<=maximum]
    answer=[set() for _ in range(13)]
    for rows in combinations_with_replacement(possible,3):
        if any(sum(col)>4 or col.count(2)>maximum for col in zip(*rows)):continue
        canon=min(tuple(t for r in sorted(tuple(row[j] for j in p) for row in rows) for t in r) for p in P3)
        answer[sum(canon)].add(canon)
    return answer


def choose(c, groups, vertices, maximum=1):
    """Return edge literals. Each choice fixes the parent pairs in table order."""
    matrices=tables(maximum)[len(vertices)]
    picks=[c.var() for _ in matrices]
    c.bound(picks,1,True)
    left,right=groups
    allowed={(w,y):[] for w in tuple(left)+tuple(right) for y in vertices}
    for m,pick in zip(matrices,picks):
        order=[(i,j) for i,j in product(range(3),repeat=2) for _ in range(m[3*i+j])]
        for y,(i,j) in zip(vertices,order):
            allowed[left[i],y].append(pick)
            allowed[right[j],y].append(pick)
    return {(w,y):(True if len(ls)==len(picks) and picks else c.either(ls)) for (w,y),ls in allowed.items()}
