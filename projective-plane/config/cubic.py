# 主任作 2026-11-28 13:4x JST。補題2（t=3）を 3次曲線 C: y = x^3 上の配置で使う。
# A = {(1,u,u^3) : u ∈ T}、S = 和が 0 の3元 {u,v,w} ⊂ T を通る直線（C と3点で交わるので A との接続はちょうど3本）。
# 各 u ∈ T が S の 3 本以上に載り、|T|+|S| ≤ q+1 なら、増分 3|T| の適格グラフ（最大次数 q+1）。
# T と S は SAT（kissat）で探す。得たグラフは subplane.check（と旧検査器）で検査する。
import sys, itertools, subprocess, os, json
import subplane as sp
def find(q,add,neg,m,timeout=600,tag='x'):
    F=list(range(q))
    trip=[]
    for a,b in itertools.combinations(F,2):
        c=neg[add(a,b)]
        if c>b: trip.append((a,b,c))
    nv=0; cl=[]
    def new():
        nonlocal nv; nv+=1; return nv
    X={u:new() for u in F}; Y={t:new() for t in trip}
    def atmost(lits,k):
        n=len(lits)
        if n<=k: return
        if k==0:
            for x in lits: cl.append([-x])
            return
        s=[[new() for j in range(k)] for i in range(n)]
        for i,x in enumerate(lits):
            cl.append([-x,s[i][0]])
            if i>0:
                for j in range(k): cl.append([-s[i-1][j],s[i][j]])
                for j in range(1,k): cl.append([-x,-s[i-1][j-1],s[i][j]])
                cl.append([-x,-s[i-1][k-1]])
    def atleast(lits,k): atmost([-x for x in lits],len(lits)-k)
    for t in trip:
        for u in t: cl.append([-Y[t],X[u]])
    inc={u:[Y[t] for t in trip if u in t] for u in F}
    for u in F:
        # x_u -> 少なくとも3本: 補助で x_u ∧ (高々2本) を禁止。x_u -> (y の和 >= 3) を「x_u を3回複製」で表す
        lits=inc[u]+[-X[u]]*0
        # x_u が偽なら制約なし: lits に (¬x_u) を3個重複して足す（重複は別変数で）
        dup=[]
        for _ in range(3):
            d=new(); cl.append([d,X[u]]); cl.append([-d,-X[u]]); dup.append(d)
        atleast(inc[u]+dup,3)
    atleast([X[u] for u in F],m)
    atmost([X[u] for u in F],m)
    atmost([Y[t] for t in trip],q+1-m)
    fn=f'cub_{tag}.cnf'
    with open(fn,'w') as f:
        f.write(f'p cnf {nv} {len(cl)}\n')
        for c in cl: f.write(' '.join(map(str,c))+' 0\n')
    r=subprocess.run(['kissat',f'--time={timeout}','-q',fn],capture_output=True,text=True)
    os.remove(fn)
    if 's SATISFIABLE' not in r.stdout: return None, r.stdout.split('\n')[0]
    val=set()
    for line in r.stdout.split('\n'):
        if line.startswith('v'):
            val|={int(x) for x in line[1:].split() if int(x)>0}
    T=[u for u in F if X[u] in val]; S=[t for t in trip if Y[t] in val]
    return (T,S),'SAT'
def graph(p,k,m,timeout=600):
    q,add,mul,M=sp.field(p,k)
    neg=[next(b for b in range(q) if add(a,b)==0) for a in range(q)]
    res,st=find(q,add,neg,m,timeout,tag=f'{p}_{k}_{m}')
    if res is None: return q,None,st
    T,S=res
    pts=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,a) for a in range(q)]+[(0,0,1)]
    idx={P:i for i,P in enumerate(pts)}; n=len(pts)
    def dot(P,L): return add(add(mul(P[0],L[0]),mul(P[1],L[1])),mul(P[2],L[2]))
    inc=[[i for i,P in enumerate(pts) if dot(P,L)==0] for L in pts]
    cube=lambda u: mul(u,mul(u,u))
    Apt={u:idx[(1,u,cube(u))] for u in T}
    Sl=[]
    for (a,b,c) in S:
        L=next(l for l in range(n) if Apt[a] in inc[l] and Apt[b] in inc[l])
        assert Apt[c] in inc[L], '和0の3点が共線でない'
        Sl.append(L)
    assert len(set(Sl))==len(Sl)
    Aset=set(Apt.values())
    E=set((P,n+l) for l in range(n) for P in inc[l])
    D={(P,n+l) for l in Sl for P in inc[l] if P in Aset}
    assert all(sum(1 for P in inc[l] if P in Aset)==3 for l in Sl)
    E-=D; t=3; N=2*n
    for i in range(t):
        w=N; N+=1; E|={(P,w) for P in Aset}|{(n+l,w) for l in Sl}
    return q,(N,sorted(E),T,S),st
if __name__=='__main__':
    out={}
    for spec in sys.argv[1:]:
        p,k=map(int,spec.split(','))
        q=p**k
        for m in range((q+1)//2,6,-1):
            if m+m>q+1: continue
            q,res,st=graph(p,k,m)
            if res is None: continue
            N,E,T,S=res
            mx,bad=sp.check(N,E); base=(q+1)*(q*q+q+1)
            print(f'q={q} m=|T|={len(T)} |S|={len(S)} edges={len(E)} gain={len(E)-base} thm2_gain={2*((q+1)//2)} maxdeg={mx} bad={bad} valid={bad==0 and mx<=q+1}',flush=True)
            out[q]={'T':T,'S':S,'edges':len(E),'gain':len(E)-base}
            break
    json.dump(out,open('cubic_found.json','a'))
