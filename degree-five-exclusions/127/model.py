"""DIMACS encoding of the 51-vertex graphs for one outer-layer profile."""
from itertools import combinations
from collections import defaultdict
import sys, json

T, F = 1,-1  # variable 1 is forced true
class CNF:
    def __init__(self):
        self.n=1
        self.cs=[(1,)]
        self.cache={}
    def var(self):
        self.n+=1
        return self.n
    def add(self,*xs):
        if T in xs:return
        ls=tuple(dict.fromkeys(x for x in xs if x!=F))
        if any(-x in ls for x in ls):return
        self.cs.append(ls)
    def AND(self,*xs):
        if F in xs:return F
        vs=tuple(sorted(set(x for x in xs if x!=T)))
        if not vs:return T
        if len(vs)==1:return vs[0]
        if vs in self.cache:return self.cache[vs]
        v=self.var()
        for x in vs:self.cs.append((-v,x))
        self.add(v,*(-x for x in vs))
        self.cache[vs]=v
        return v
    def OR(self,*xs):
        return -self.AND(*[-x for x in xs])
    def card(self,ls,k,exact=False):
        # Forward (and for equality, reverse) implications for a truncated counter.
        vs=[v for v in ls if abs(v)!=1]
        n=len(vs)
        k-=sum(v==T for v in ls)
        if k<0 or (exact and k>n):
            self.add()
            return
        if k==0 or (exact and k==n):
            for v in vs:self.add(-v if k==0 else v)
            return
        if k>=n:return
        if n<=7 or (k==1 and n<=15):
            for block in combinations(vs,k+1):self.add(*(-v for v in block))
            if exact:
                for block in combinations(vs,n-k+1):self.add(*block)
        else:
            levels=self.thresholds(vs,k+1)
            self.add(-levels[k])
            if exact:self.add(levels[k-1])
    def thresholds(self,vs,cap):
        if not vs:return [F]*cap
        if len(vs)==1:return [vs[0]]+[F]*(cap-1)
        mid=len(vs)//2
        a=self.thresholds(vs[:mid],min(mid,cap))
        b=self.thresholds(vs[mid:],min(len(vs)-mid,cap))
        c=[self.var() for _ in range(min(len(vs),cap))]
        A=[T]+a+[F]
        B=[T]+b+[F]
        for i in range(len(A)-1):
            for j in range(len(B)-1):
                if 0<i+j<=len(c):self.add(-A[i],-B[j],c[i+j-1])
                if i+j<len(c):self.add(A[i+1],B[j+1],-c[i+j])
        return c+[F]*(cap-len(c))
    def lex(self,a,b,guard=T):
        # guard implies a >= b in lexicographic order.
        for x,y in zip(a,b):
            if x==y:continue
            self.add(-guard,x,-y)
            guard=self.AND(guard,self.OR(-x,y))
            if guard==F:return
    def write(self,path):
        with open(path,'w') as f:
            f.write(f'p cnf {self.n} {len(self.cs)}\n')
            f.writelines(' '.join(map(str,c))+' 0\n' for c in self.cs)

def encode(row,mode='base',*,builder=None,inspection=None):
    if mode!='base':raise ValueError('unknown encoding')
    from profiles import REG,mask
    I,sp,ns=row
    sp=[tuple(v) for v in sp]
    labels=sp+[v for v,n in zip(REG,ns) for _ in range(n)]
    assert len(labels)==30
    u=0
    V=range(51); Z=range(5,21); O=range(21,51)
    group=[[z for z in Z if (z-5)//4==i] for i in range(4)]
    masks=[0]*21+[mask(v) for v in labels]
    C=CNF() if builder is None else builder
    G=[[F]*51 for _ in V]
    def setg(x,y,v):G[x][y]=G[y][x]=v
    for i,zs in enumerate(group):
        setg(0,1+i,T)
        for z in zs:setg(1+i,z,T)
        for x in O:
            if labels[x-21][i]:
                for z in zs:setg(x,z,C.var())
                C.card([G[x][z] for z in zs],labels[x-21][i],True)
    if I:setg(5,9,T)
    for x,y in combinations(O,2):
        if (masks[x]|masks[y])==15 and max(sum(labels[x-21]),sum(labels[y-21]))<5:
            setg(x,y,C.var())
    for x in O:C.card([G[x][y] for y in O],5-sum(labels[x-21]),True)
    for z in Z:C.card([G[z][y] for y in O],4-int(I and z in (5,9)),True)
    if inspection is not None:inspection['degree_end']=len(C.cs)
    # Sort parent rows and the columns of vertices with equal vectors simultaneously.
    for i,zs in enumerate(group):
        rows=zs[1:] if I and i in (0,1) else zs
        for p,q in zip(rows,rows[1:]): C.lex([G[p][x] for x in O],[G[q][x] for x in O])
    equal=defaultdict(list)
    for x in O:equal[labels[x-21]].append(x)
    for xs in equal.values():
        for x,y in zip(xs,xs[1:]):
            cols=[z for z in O if z not in (x,y)]
            C.lex([G[x][z] for z in list(Z)+cols],[G[y][z] for z in list(Z)+cols])
    if inspection is not None:inspection['lex_end']=len(C.cs)
    E=[(x,y,G[x][y]) for x,y in combinations(V,2) if G[x][y]!=F]
    adj=[{y for y in V if G[x][y]!=F} for x in V]
    for x,y,e in E:
        for z in sorted(adj[x]&adj[y]):
            if z>y:C.add(-e,-G[x][z],-G[y][z])
    if inspection is not None:inspection['triangle_end']=len(C.cs)
    R=[row.copy() for row in G]
    for x in V:R[x][x]=T
    repeats=[[] for x in V]
    for x,y in combinations(V,2):
        ws=[C.AND(G[x][z],G[y][z]) for z in sorted(adj[x]&adj[y])]
        if G[x][y]==T:continue
        if len(ws)>1:
            fixed=ws.count(T)
            unk=[v for v in ws if v!=T]
            if fixed>3:C.add()
            elif unk:
                lev=C.thresholds(unk,min(len(unk),4-fixed))
                levels=([T]*fixed+lev+[F]*4)[:4]
                C.add(-levels[3])
                for v in levels[1:3]:
                    if v!=F:repeats[x].append(v);repeats[y].append(v)
            else:
                for _ in range(max(fixed-1,0)):
                    repeats[x].append(T);repeats[y].append(T)
        near=C.OR(G[x][y],*ws)
        # Forced graph distances given the projection to the parents' four directions.
        if (1<=x<=4 and y in O) and masks[y]&(1<<(x-1)):
            near=T
        R[x][y]=R[y][x]=near
    for x in V:C.card(repeats[x],0 if x==0 else (2 if x<=4 else 3))
    if inspection is not None:inspection.update(G=G,R=R,repeats=repeats,budget_end=len(C.cs))
    for j,(x,y,e) in enumerate(E):
        for s,t,f in E[j+1:]:
            if T not in (R[x][s],R[x][t],R[y][s],R[y][t]):
                C.add(-e,-f,R[x][s],R[x][t],R[y][s],R[y][t])
    return C

if __name__=='__main__':
    p,idx,out=sys.argv[1:4]
    row=json.loads(open(p).readlines()[int(idx)])
    encode(row,*sys.argv[4:]).write(out)
