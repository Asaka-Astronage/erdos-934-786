# 主任（Claude）作 2026-11-27 23:2x JST。
# 目的: 1<=m<=46 の各 m について、ちょうど m 辺・最大次数<=3・どの2辺の距離も<=3 の単純グラフを作り、検査する。
# 方法: 46辺の例から、条件を保つ辺の削除を深さ優先で探す（バックトラックつき）。最後に全部を一から検査し直す。
import json, sys
from collections import deque, defaultdict
def good(edges):
    adj = defaultdict(set)
    for a,b in edges:
        assert a!=b
        adj[a].add(b); adj[b].add(a)
    if any(len(s)>3 for s in adj.values()): return False
    if len(set(map(frozenset,edges)))!=len(edges): return False
    dist={}
    for s in adj:
        d={s:0}; q=deque([s])
        while q:
            x=q.popleft()
            for y in adj[x]:
                if y not in d: d[y]=d[x]+1; q.append(y)
        dist[s]=d
    INF=10**9
    for i in range(len(edges)):
        a,b=edges[i]
        for j in range(i+1,len(edges)):
            c,e=edges[j]
            if min(dist[x].get(y,INF) for x in (a,b) for y in (c,e))>3: return False
    return True
W=[tuple(e) for e in json.load(open(sys.argv[1]))]
assert len(W)==46 and good(W)
examples={}
sys.setrecursionlimit(10000)
def descend(E):
    examples.setdefault(len(E),E)
    if len(E)==1: return True
    for k in range(len(E)):
        F=E[:k]+E[k+1:]
        if good(F) and descend(F): return True
    return False
print("descend ok:",descend(W))
allok = all(m in examples and len(examples[m])==m and good(examples[m]) for m in range(1,47))
print("all m=1..46 present and good:", allok)
json.dump({m:examples[m] for m in sorted(examples)}, open(sys.argv[2],"w"))
