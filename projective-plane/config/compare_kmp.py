# 主任作。Δ = q+1 について、こちらの最良の増分（定理2/3/4、計算で確認済みの値）と、KMP の積構成（種 O₄: Δ=4, 70 辺; 切頭 Witt: Δ=15, 3795 辺）
# の G[H,Q]（Δ(H)(Q+1) ≤ Δ、Q 素数べき、単調性込み）の最大を比べる。KMP の他の種は含めていない（比較の範囲の限界）。
def isPP(n):
    for p in range(2,n+1):
        if n%p==0:
            while n%p==0: n//=p
            return n==1
    return False
seeds=[('O4',4,70),('Witt',15,3795)]
def kmp(D):
    best=(0,None)
    for name,d,e in seeds:
        for Q in range(2,D):
            if isPP(Q) and d*(Q+1)<=D:
                v=e*(Q+1)*(Q*Q+Q+1)
                if v>best[0]: best=(v,f'{name},Q={Q}')
    return best
ours={16:21+3,23:36,25:39,27:52,29:45,31:48,32:48,37:57,41:63,64:105}  # q: 確認済みの増分（q=16 は config_sat の 24）
import sys
for q,g in sorted(ours.items()):
    D=q+1; base=D*(q*q+q+1)
    k,src=kmp(D)
    print(f'Δ={D} q={q} ours={base+g} (base {base}+{g}, thm2 +{2*((q+1)//2)})  KMP={k} [{src}]  ours>KMP: {base+g>k}')
