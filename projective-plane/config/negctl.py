# 陰性対照: (a) D を外すだけ、(b) 新頂点を A だけに結ぶ、(c) 新頂点を t-1 個にして A∪S に結ぶ（適格のはずだが辺数が減る、比較用）、(d) 1つの新頂点から1辺を外す
import subplane as sp
p,k,j=2,4,1
q,r,n,inc,A,S=sp.build(p,k,j); t=r+1
E0=set((P,n+l) for l in range(n) for P in inc[l]); Aset=set(A)
D={(P,n+l) for l in S for P in inc[l] if P in Aset}
def run(name,E,N):
    mx,bad=sp.check(N,sorted(E)); print(name,'edges',len(E),'maxdeg',mx,'bad',bad)
run('(a) D除去のみ',E0-D,2*n)
E=E0-D; W=[2*n+i for i in range(t)]
for w in W: E|={(P,w) for P in A}
run('(b) w を A のみに',E,2*n+t)
E=E0-D
for w in W[:t-1]: E|={(P,w) for P in A}|{(n+l,w) for l in S}
run('(c) w を t-1 個',E,2*n+t-1)
E=E0-D
for w in W: E|={(P,w) for P in A}|{(n+l,w) for l in S}
E-={(A[0],W[0])}
run('(d) w0-A0 を外す',E,2*n+t)
