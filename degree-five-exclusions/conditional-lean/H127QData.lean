import H127AFineTable
import H127EdgeOrbit

namespace H127Q
open H127Circuit H127SAT H35Gadgets
abbrev Code := Fin 256
abbrev Axis := Fin 4
abbrev Group := Fin 6
def axes := List.finRange 4
def groups := List.finRange 6
def coord (v : Code) (i : Axis) := (v.val / 4^(3-i.val))%4
def pack (v : Axis→Nat) : Code := Fin.ofNat 256 (((v 0*4+v 1)*4+v 2)*4+v 3)
def pairAt (j : Group) : Dirs := pairs[j.val]?.getD ∅
def normal (j : Group) : Code := pack (fun i => (decide (i∈pairAt j)).toNat)
def opp (j : Group) : Group := ⟨5-j.val,by omega⟩
def total (v : Code) := (axes.map (coord v)).sum
def width (v : Code) := axes.countP fun i => 0<coord v i
def charge (v : Code) := 6-width v*(5-total v)
def vals (a : Nat) := (List.finRange 256).filter (fun v => decide (total v=a) && !(groups.any (fun j => normal j=v)))

structure Family where
  inn : Nat
  slots : List Nat
  deriving Inhabited,DecidableEq
def family (i f r d g p h : Nat) : Family :=
  ⟨i,List.replicate f 0 ++ List.replicate r 1 ++ List.replicate d 2 ++
     List.replicate g 3 ++ List.replicate p 4 ++ List.replicate h 5⟩
def catalogue :=
  (List.range 3).flatMap fun i => (List.range 2).flatMap fun f =>
  (List.range 5).flatMap fun r => (List.range 3).flatMap fun d =>
  (List.range 5).flatMap fun p => (List.range 2).filterMap fun h =>
    if 6*(f+h)+2*(r+p)+3*d≤8-4*i ∧ 2*i+2*p+3*h≤4+2*f+r then
      some (family i f r d (4+2*f+r-(2*i+2*p+3*h)) p h) else none

structure Configuration where
  vectors : List Code
  populations : List Nat
  deriving BEq,DecidableEq, Inhabited
def sortCodes (vs : List Code) := vs.mergeSort (fun v w => decide
  (total v<total w ∨ total v=total w ∧ v.val≤w.val))
def turnVec (g : Equiv.Perm Axis) (v : Axis→Nat) : Code := pack (fun i => v (g i))
def turnConfig (f : H127Fine.Spec) (g : Equiv.Perm Axis) : Configuration :=
  let sp := f.extra.map fun vec => turnVec g (fun i => vec[i.val]?.getD 0)
  let ns := groups.map fun j => ((groups.filter (fun k =>
    turnVec g (coord (normal k))==normal j)).map (fun k => f.counts[k.val]?.getD 0)).sum
  ⟨sortCodes sp,ns⟩
def inFamily (q : Family) (f : H127Fine.Spec) :=
  q.inn==f.param.innerEdges && ((f.extra.map List.sum).mergeSort (·≤·))==q.slots
def configs (q : Family) :=
  ((List.finRange H127AFine.table.size).filter (fun k => inFamily q (H127AFine.spec k))).flatMap fun k =>
    (H127Edge.permList axes).map (turnConfig (H127AFine.spec k))

def lit (op x y z : Nat) : Wire := .var (.atom (Nat.pair op (Nat.pair x (Nat.pair y z)))) true
def vecBit (x : Nat) (v : Code) := lit 0 x v.val 0
def nBit (j : Group) (n : Nat) := lit 1 j.val n 0
def edgeBit (x y : Nat) := lit 2 (min x y) (max x y) 0
def linkBit (x : Nat) (j : Group) (k : Nat) := lit 3 x j.val k
def pairBit (j : Group) (k : Nat) := lit 4 (min j.val (opp j).val) k 0
def sel (vs : List Code) (x : Nat) (pred : Code→Bool) := any ((vs.filter pred).map (vecBit x))
def weighted (vs : List Code) (x : Nat) (f : Code→Nat) (cap : Nat) :=
  (List.range cap).map (fun k => sel vs x (fun v => k<f v))
def units (j : Group) := (List.range 16).map fun q => any (((List.range 17).filter (fun k => q<k)).map (nBit j))
def picks (q : Family) := List.range q.slots.length
def deg (q : Family) (x : Nat) := q.slots[x]?.getD 5
def eligible (q : Family) (x : Nat) := vals (deg q x)
def flow (q : Family) (x : Nat) (j : Group) := (List.range (5-deg q x)).map (linkBit x j)
def external (q : Family) (x : Nat) := ((picks q).filter (· != x)).map (edgeBit x) ++ groups.flatMap (flow q x)
def incoming (q : Family) (j : Group) := (picks q).flatMap (flow q · j)
def mate (j : Group) := (List.range 48).map (pairBit j)
def thresholds (xs : List Wire) := (xs.zip (xs.drop 1)).map (fun (a,b) => [a,b.neg])
def one (xs : List Wire) := bounds 1 1 xs

def domainRows (q : Family) : List Row :=
  (picks q).flatMap (fun x => one ((eligible q x).map (vecBit x))) ++
  groups.flatMap (fun j => one ((List.range 17).map (nBit j))) ++
  (picks q).flatMap (fun x => if x=0 ∨ deg q (x-1)≠deg q x then [] else
    (eligible q x).flatMap fun v => ((eligible q (x-1)).filter (fun w => v.val<w.val)).map fun w =>
      [(vecBit (x-1) w).neg,(vecBit x v).neg])

def capacityRows (q : Family) : List Row :=
  [upper (8-4*q.inn) ((picks q).flatMap fun x => weighted (eligible q x) x charge 6)] ++
  bounds (30-q.slots.length) (30-q.slots.length) (groups.flatMap units) ++
  axes.flatMap fun i =>
    let special := (picks q).flatMap fun x => weighted (eligible q x) x (coord · i) 3
    let ordinary := (groups.filter (fun j => i∈pairAt j)).flatMap units
    let repeats := (picks q).flatMap fun x => weighted (eligible q x) x (fun v => coord v i-1) 2
    (upper 2 repeats)::bounds (16-q.inn) 16 (special++ordinary)

def edgeRows (q : Family) : List Row :=
  (picks q).flatMap fun x =>
    bounds (5-deg q x) (5-deg q x) (external q x) ++
    ((picks q).filter (fun y => x<y)).flatMap (fun y => axes.map (fun i =>
      [(edgeBit x y).neg,sel (eligible q x) x (fun v => 0<coord v i),sel (eligible q y) y (fun v => 0<coord v i)])) ++
    groups.flatMap (fun j => thresholds (flow q x j) ++ ((flow q x j).zipIdx).flatMap (fun (b,k) =>
      [[b.neg,(units j)[k]?.getD (.fixed false)]] ++ (axes.filter (fun i => i∉pairAt j)).map
        (fun i => [b.neg,sel (eligible q x) x (fun v => 0<coord v i)])))

def groupRows (q : Family) : List Row :=
  (groups.filter (fun j => j.val<3)).flatMap (fun j => thresholds (mate j) ++
    (List.range 17).flatMap (fun a => (List.range 17).filterMap fun b =>
      if h : a*b<48 then some [(nBit j a).neg,(nBit (opp j) b).neg,(pairBit j (a*b)).neg] else none)) ++
  groups.flatMap (fun j => (List.range 17).flatMap fun n =>
    (bounds (3*n) (3*n) (incoming q j++mate j)).map (fun c => (nBit j n).neg::c))
def avoid (p : Configuration) : Row :=
  p.vectors.zipIdx.map (fun (v,x) => (vecBit x v).neg) ++ groups.map (fun j => (nBit j (p.populations[j.val]?.getD 0)).neg)
def blocks (q : Family) := (configs q).filter (fun p => decide (p.vectors.length=q.slots.length ∧ p.populations.length=6))
def formulaFor (q : Family) :=
  formula (domainRows q ++ capacityRows q ++ edgeRows q ++ groupRows q ++ (blocks q).map avoid)
end H127Q
