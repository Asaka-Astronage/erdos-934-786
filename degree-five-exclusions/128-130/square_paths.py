"""Counts of two-step paths from the fixed square's three external neighbors."""
from itertools import combinations
from regular import neg


def add_path_counts(c, groups, outer, colors, get, maximum):
    # All values d(s,W_i) are known even when the individual W--Y edges vary.
    weights=[]
    lower=[]
    for i,group in enumerate(groups):
        weight={s:(colors[s][i] if s in colors else sum(get(s,w) is True for w in group))
                for s in range(52)}
        weights.append(weight)
        levels={}
        for x in range(4,52):
            if x in group: continue
            terms=[get(x,s) for s,k in weight.items() if k and x!=s and get(x,s) is not False
                   for _ in range(k)]
            levels[x]=c.thresholds(terms,3+maximum)
        lower.append(levels)
        for x,y in combinations(outer[i],2):
            e=get(x,y)
            if e is False: continue
            for k in range(1,4):
                c.add(neg(e),levels[x][k-1],levels[y][3-k])
    charges=[[] for _ in range(4)]
    for x,tag in colors.items():
        spent=sum(n==2 for n in tag)
        extra=[]
        for i,n in enumerate(tag):
            row=lower[i][x]
            # At most 3-n different W_i targets are reachable by a two-step path.
            # Every path in excess of this number consumes B(x) and B(target).
            add=row[3-n:]
            extra.extend(add)
            charges[i].extend(add)
        c.bound(extra,maximum-spent)
    for i,row in enumerate(charges):
        fixed=2*sum(t[i]==2 for t in colors.values())
        c.bound(row,3*maximum-fixed)
