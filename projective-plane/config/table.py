# 主任作。Δ = q+1（23 ≤ q ≤ 200 の素数べき）で、補題2′ の最良の増分（Codex の results.tsv の検査済み配置、主任の SAT の値、定理2）
# と KMP の積構成（種 O₄, 切頭 Witt、単調性込み）を比べる。
import csv
from compare_kmp import kmp, isPP
best={}
for r in csv.DictReader(open('results.tsv'),delimiter='\t'):
    if r['check']!='PASS': continue
    q=int(r['q']); g=int(r['t'])*int(r['m'])
    if 2*int(r['m'])<=q+1 and g>best.get(q,(0,))[0]: best[q]=(g,f"t={r['t']},m={r['m']},{r['method']}")
mine={23:36,25:39,27:52,29:45,31:48,32:48,37:57,41:63,43:66,47:72}
for q,g in mine.items():
    if g>best.get(q,(0,))[0]: best[q]=(g,'主任 SAT（y=x^3）')
win=lose=0
for q in sorted(best):
    D=q+1; base=D*(q*q+q+1); g,src=best[q]; k,ks=kmp(D)
    w=base+g>k; win+=w; lose+=(not w)
    print(f'Δ={D:4d} 増分 {g:5d} (定理2 {2*((q+1)//2):4d}) [{src}]  ours-KMP={base+g-k:+d} [{ks}]')
print('ours>KMP:',win,'KMP>=ours:',lose)
