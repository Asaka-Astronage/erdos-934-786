# independent checker: build line graph explicitly, BFS diameter; pure python, no shared code
import sys
from collections import deque
E=[tuple(map(int,l.split())) for l in open(sys.argv[1]) if l.strip() and l[0]!='#']
assert len(set(frozenset(e) for e in E))==len(E) and all(a!=b for a,b in E)
deg={}
for a,b in E: deg[a]=deg.get(a,0)+1; deg[b]=deg.get(b,0)+1
inc={}
for i,(a,b) in enumerate(E): inc.setdefault(a,[]).append(i); inc.setdefault(b,[]).append(i)
nb=[set(inc[E[i][0]]+inc[E[i][1]])-{i} for i in range(len(E))]
diam=0
for s in range(len(E)):
    d={s:0}; dq=deque([s])
    while dq:
        u=dq.popleft()
        for v in nb[u]:
            if v not in d: d[v]=d[u]+1; dq.append(v)
    if len(d)<len(E): print("disconnected"); sys.exit(1)
    diam=max(diam,max(d.values()))
print("edges",len(E),"maxdeg",max(deg.values()),"linegraph diameter",diam)
