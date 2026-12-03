"""Evaluate the DIMACS gates on graph assignments and check distances by adjacency."""
from itertools import combinations
from collections import Counter
from pathlib import Path
from random import Random
import json
import model
from profiles import REG

rng=Random(127512)
class Trace(model.CNF):
    def __init__(self):
        super().__init__();self.gates={}
    def AND(self,*xs):
        before=self.n
        v=super().AND(*xs)
        if self.n!=before:self.gates[v]=('and',xs,0)
        return v
    def thresholds(self,ls,k):
        out=super().thresholds(ls,k)
        if len(ls)>1:
            for i,v in enumerate(out,1):
                if v>1:self.gates[v]=('sum',tuple(ls),i)
        return out
    def evaluate(self,primary):
        val=[False]*(self.n+1);val[1]=True
        def lit(x):return val[abs(x)]==(x>0)
        for v in range(2,self.n+1):
            if v in primary:val[v]=primary[v];continue
            op,ws,k=self.gates[v]
            val[v]=all(lit(x) for x in ws) if op=='and' else sum(lit(x) for x in ws)>=k
        return lit

def run(row):
    I,sp,ns=row
    h=[tuple(v) for v in sp]+[v for v,n in zip(REG,ns) for _ in range(n)]
    info={};C=Trace()
    model.encode(row,builder=C,inspection=info)
    G,R=info['G'],info['R']
    types={}
    for j,z in enumerate(h,21):types.setdefault(z,[]).append(j)
    tested=0;tris=covered=0
    for tick in range(4):
        # Vary interior density independently of parent assignment.
        prob=(0.0,0.12,0.38,0.9)[tick]
        g=[set() for _ in range(51)]
        def edge(x,y):g[x].add(y);g[y].add(x)
        for x,y in combinations(range(51),2):
            if G[x][y]==1 or (x>=21 and G[x][y]>1 and rng.random()<prob):edge(x,y)
        for i in range(4):
            zs=list(range(5+4*i,9+4*i))
            rem={z:4-int(I==1 and z in (5,9)) for z in zs}
            for x in sorted(range(21,51),key=lambda x:-h[x-21][i]):
                rng.shuffle(zs)
                for z in sorted(zs,key=rem.get,reverse=True)[:h[x-21][i]]:
                    edge(x,z);rem[z]-=1
            assert all(q==0 for q in rem.values())
        prim={G[x][y]:y in g[x] for x,y in combinations(range(51),2) if G[x][y]>1}
        lit=C.evaluate(prim)
        def good(lo,hi):return all(any(lit(q) for q in cl) for cl in C.cs[lo:hi])
        assert good(0,info['degree_end'])==all(len(g[x])==5 for x in range(1,51))
        actuallex=True
        for i in range(4):
            zs=list(range(5+4*i+int(I==1 and i<2),9+4*i))
            for x,y in zip(zs,zs[1:]):
                actuallex &= [p in g[x] for p in range(21,51)] >= [p in g[y] for p in range(21,51)]
        for vs in types.values():
            for x,y in zip(vs,vs[1:]):
                ids=[v for v in range(5,51) if v not in (x,y)]
                actuallex &= [v in g[x] for v in ids]>=[v in g[y] for v in ids]
        assert good(info['degree_end'],info['lex_end'])==actuallex
        trianglefree=all(not(g[x]&g[y]) for x in range(51) for y in g[x])
        assert good(info['lex_end'],info['triangle_end'])==trianglefree
        tris+=trianglefree
        num=[0]*51
        budget=True
        for x,y in combinations(range(51),2):
            n=len(g[x]&g[y]);near=y in g[x] or n>0
            assert lit(R[x][y])==near
            if G[x][y]!=1:
                num[x]+=max(n-1,0);num[y]+=max(n-1,0)
                budget &= n<=3
            tested+=1;covered+=near
        for x,n in enumerate(num):
            budget &= n<=(0 if x==0 else 2 if x<=4 else 3)
        assert good(info['triangle_end'],info['budget_end'])==budget
        ed=[(x,y) for x in range(51) for y in g[x] if x<y]
        ok=all(any(x==y or y in g[x] or g[x]&g[y] for x in e for y in f) for e,f in combinations(ed,2))
        assert good(info['budget_end'],len(C.cs))==ok
    return tested,covered,tris

if __name__=='__main__':
    ans=Counter()
    for I in (0,1):
        rows=Path(f'I{I}.jsonl').read_text().splitlines()
        for idx in rng.sample(range(len(rows)),8):
            for j,n in enumerate(run(json.loads(rows[idx]))):ans[j]+=n
    print('Random frame assignments: 64; distance pairs:',ans[0],'; within two:',ans[1],'; triangle-free frames:',ans[2])
