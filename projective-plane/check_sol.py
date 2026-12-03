import sys,json
sys.path.insert(0,'.')
from cayley import good_full
m=json.load(open(sys.argv[1]+'.map.json')); tr=set()
for l in open(sys.argv[2]):
    if l.startswith('v '): tr|={int(x) for x in l.split()[1:] if int(x)>0}
E=[tuple(map(int,k.split(','))) for k,v in m['ev'].items() if v in tr]
adj={}
for a,b in E: adj.setdefault(a,set()).add(b); adj.setdefault(b,set()).add(a)
print('edges',len(E),'maxdeg',max(len(s) for s in adj.values()),'good',good_full(adj))
