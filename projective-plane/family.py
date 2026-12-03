# 主任（Claude）作 2026-11-28。PG(2,q) の接続グラフの局所修正の族を、位数 q ごとに検査する。
# 構成: 点 P で交わる2直線 l1,l2。l1 上の P 以外の2点 a,b、l2 上の P 以外の1点 c。接続 a-l1, b-l1, c-l2 を外し、
# 新しい頂点 w を a,b,c,l1,l2 につなぐ。辺数 (q+1)(q^2+q+1)+2。
import sys, itertools
from cayley import good_full
DS={2:([0,1,3],7),3:([0,1,3,9],13),4:([0,1,4,14,16],21),5:([0,1,3,8,12,18],31),
    7:([0,1,3,13,32,36,43,52],57),8:([0,1,3,7,15,31,36,54,63],73),9:([0,1,3,9,27,49,56,61,77,81],91)}
def plane(q):
    D,n=DS[q]
    diffs=sorted((a-b)%n for a in D for b in D if a!=b)
    assert diffs==list(range(1,n)), ('not a perfect difference set',q)
    lines=[frozenset((l+x)%n for x in D) for l in range(n)]
    return n,lines
def build(q, choice=0):
    n,lines=plane(q)
    E={(p,n+i) for i,L in enumerate(lines) for p in L}
    # l1=0, l2=もう1本（choice で選ぶ）
    l1=0; others=[i for i in range(1,n)]
    l2=others[choice% len(others)]
    P=next(iter(lines[l1]&lines[l2]))
    A=sorted(lines[l1]-{P}); C=sorted(lines[l2]-{P})
    a,b=A[0],A[1]; c=C[0]
    E-= {(a,n+l1),(b,n+l1),(c,n+l2)}
    w=2*n
    E|= {(a,w),(b,w),(c,w),(n+l1,w),(n+l2,w)}
    return sorted(E)
def main():
  for q in map(int,sys.argv[1].split(",")):
      E=build(q)
      adj={}
      for x,y in E: adj.setdefault(x,set()).add(y); adj.setdefault(y,set()).add(x)
      D=q+1
      print('q',q,'Delta',max(len(s) for s in adj.values()),'m',len(E),'D^3-D^2+D+2=',D**3-D**2+D+2,'valid',good_full(adj),flush=True)

if __name__=='__main__': main()
