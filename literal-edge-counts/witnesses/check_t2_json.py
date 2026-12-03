# 主任の独立検査（Codex の check.py は使わない）: 単純・孤立点なし・最大次数<=D・全辺対が距離<=1（共有点か、端点間に辺）
import json,sys,itertools
def edges_of(o):
    if isinstance(o,dict):
        for k in ('edges','E','graph'):
            if k in o: return o[k]
    return o
for fn in sys.argv[2:]:
    D=int(sys.argv[1]); o=json.load(open(fn)); E=[tuple(e) for e in edges_of(o)]
    S=set(frozenset(e) for e in E); assert len(S)==len(E) and all(len(e)==2 for e in S)
    deg={}
    for a,b in E: deg[a]=deg.get(a,0)+1; deg[b]=deg.get(b,0)+1
    adj=lambda x,y: frozenset((x,y)) in S
    bad=0
    for (a,b),(c,d) in itertools.combinations(E,2):
        if {a,b}&{c,d}: continue
        if not (adj(a,c) or adj(a,d) or adj(b,c) or adj(b,d)): bad+=1
    print(fn.split('/')[-1], 'm=',len(E),'maxdeg=',max(deg.values()),'D=',D,'bad_pairs=',bad, 'OK' if bad==0 and max(deg.values())<=D else 'FAIL')
