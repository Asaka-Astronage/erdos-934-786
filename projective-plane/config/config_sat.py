# 主任作 2026-11-28 13:5x JST。PG(2,q) 内で、m 点 A と m 直線 S で、A の各点が S のちょうど t 本に載り、S の各直線が A のちょうど t 点を含むもの
# （= 正確に埋め込まれた (m_t) 配置）を SAT で探す。見つかれば補題2（t 個の新頂点）で増分 t·m の適格グラフを作り検査する。
import sys, subprocess, os, json
import subplane as sp
def search(p,k,t,m,timeout):
    q,add,mul,M=sp.field(p,k)
    pts=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,a) for a in range(q)]+[(0,0,1)]
    n=len(pts)
    def dot(P,L): return add(add(mul(P[0],L[0]),mul(P[1],L[1])),mul(P[2],L[2]))
    inc=[[i for i,P in enumerate(pts) if dot(P,L)==0] for L in pts]
    thr=[[] for _ in range(n)]
    for l in range(n):
        for P in inc[l]: thr[P].append(l)
    nv=0; cl=[]
    def new():
        nonlocal nv; nv+=1; return nv
    X=[new() for _ in range(n)]; Y=[new() for _ in range(n)]
    def counter(lits,k):  # returns clauses for at most k
        nn=len(lits)
        if nn<=k: return
        if k==0:
            for x in lits: cl.append([-x]); 
            return
        s=[[new() for j in range(k)] for i in range(nn)]
        for i,x in enumerate(lits):
            cl.append([-x,s[i][0]])
            if i>0:
                for j in range(k): cl.append([-s[i-1][j],s[i][j]])
                for j in range(1,k): cl.append([-x,-s[i-1][j-1],s[i][j]])
                cl.append([-x,-s[i-1][k-1]])
    def cond_exact(g,lits,k):
        # g -> (sum lits == k)。g が偽なら lits 側は無制約: (¬g) の複製を k 個足して at least、at most は g が偽のとき緩めるため複製を使う
        dup=[]
        for _ in range(k):
            d=new(); cl.append([d,g]); cl.append([-d,-g]); dup.append(d)   # d = ¬g
        counter([-x for x in lits+dup], len(lits)+k-k)  # at least k of lits+dup
        # at most k: g -> at most k among lits
        aux=[]
        for x in lits:
            a=new(); cl.append([-a,x]); cl.append([-a,g]); cl.append([a,-x,-g]); aux.append(a)  # a = x ∧ g
        counter(aux,k)
    for P in range(n): cond_exact(X[P],[Y[l] for l in thr[P]],t)
    for l in range(n): cond_exact(Y[l],[X[P] for P in inc[l]],t)
    # |A| = m（|S| = m は二重計数から従う）
    counter(X,m); counter([-x for x in X],n-m)
    # 対称性の一部: 点 0 を A に入れる
    cl.append([X[0]])
    fn=f'cfg_{q}_{t}_{m}.cnf'
    with open(fn,'w') as f:
        f.write(f'p cnf {nv} {len(cl)}\n')
        for c in cl: f.write(' '.join(map(str,c))+' 0\n')
    r=subprocess.run(['kissat',f'--time={timeout}','-q',fn],capture_output=True,text=True); os.remove(fn)
    if 's SATISFIABLE' not in r.stdout: return q,None,(r.stdout.strip().split('\n') or ['?'])[0]
    val=set()
    for line in r.stdout.split('\n'):
        if line.startswith('v'): val|={int(x) for x in line[1:].split() if int(x)>0}
    A=[P for P in range(n) if X[P] in val]; S=[l for l in range(n) if Y[l] in val]
    return q,(n,inc,A,S),'SAT'
def build_check(q,n,inc,A,S,t):
    Aset=set(A)
    E=set((P,n+l) for l in range(n) for P in inc[l])
    D={(P,n+l) for l in S for P in inc[l] if P in Aset}
    E-=D; N=2*n
    for i in range(t):
        w=N; N+=1; E|={(P,w) for P in A}|{(n+l,w) for l in S}
    mx,bad=sp.check(N,sorted(E))
    return N,sorted(E),len(D),mx,bad
if __name__=='__main__':
    t=int(sys.argv[1]); timeout=int(sys.argv[2])
    for spec in sys.argv[3:]:
        p,k=map(int,spec.split(',')); q=p**k; m=(q+1)//2
        q,res,st=search(p,k,t,m,timeout)
        if res is None: print(f'q={q} t={t} m={m} {st}',flush=True); continue
        n,inc,A,S=res
        N,E,nd,mx,bad=build_check(q,n,inc,A,S,t)
        base=(q+1)*n
        print(f'q={q} t={t} m={len(A)} |S|={len(S)} |D|={nd} edges={len(E)} gain={len(E)-base} maxdeg={mx} bad={bad} valid={bad==0 and mx<=q+1}',flush=True)
        json.dump({'q':q,'t':t,'A':A,'S':S},open(f'cfg_q{q}_t{t}.json','w'))
