import H35SquareSides
import H35Descriptors
import H35I3Transport

namespace H35SquareMap
open H35Chart H35Enum H35Label H35Recipe H35SquareGraph
def fwd (p : PermData) (o : List Nat) (t : Nat) :=
  if t<20 then H35I3Map.fwd p t else if t<23 then 20+o.idxOf (t-20) else t
def back (p : PermData) (o : List Nat) (t : Nat) :=
  if t<20 then H35I3Map.back p t else if t<23 then 20+o[t-20]! else t

def pop (s : H35Sq.Shape) (ks : List Nat) (t : Nat) :=
  if t<10 then ks[t]! else if t<20 then H35Sq.numberRight (H35Sq.group s (t-10)) ks[t-10]!
  else if t<23 then 1 else if t=23 then (s.ab != 0).toNat else 0
def used (s : H35Sq.Shape) (ks : List Nat) (v : Nat) :=
  (numbers.map (fun q => if hasDir q v then ks[q]! else pop s ks (10+q))).sum+H35Sq.extras s v

def zeros (s : H35Sq.Shape) := numbers.flatMap fun q => (H35Sq.side s q false).product (H35Sq.side s q true)

def test (r : H35Sq.Rep) (p : PermData) (o : List Nat) :=
  let d := H35Sq.mapped p o r.cfg
  let s := square r
  let ks := digits p r.counts
  let f := back p o
  let g := fwd p o
  (List.range 24).all (fun t => f t<24 && g t<24 && f (g t)==t && g (f t)==t &&
    pop d ks t==(bin s (f t)).size && (bin s (f t)).shared==H35Sq.special t) &&
  (List.finRange 5).all (fun v => let j := H35I3Map.dir p v
    decide (j.val<2)==decide (v.val<2) &&
    (if j.val<2 then 15 else 16)-used d ks j.val==s.incidence[v.val]! &&
    (List.range 24).all (fun t => pop d ks t==0 ||
      pathVec (H35Sq.description d t) j.val-(H35Sq.special t && j.val<2).toNat==listed s (f t) v)) &&
  (zeros d).all (fun e => outerMix s (f e.1) (f e.2)) &&
  d.es.all (fun e => outerMix s (f (e/24)) (f (e%24))) &&
  s.rules.all (fun z => match z.count with
    | none => true
    | some n => (zeros d).all (fun e => H35I3Map.ruleWeight f z e.1 e.2==0) &&
      (d.es.map (fun e => H35I3Map.ruleWeight f z (e/24) (e%24))).sum==n) &&
  s.bins.all (fun b => b.tag<24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem tables_checked : H35Sq.cert.reps.all (fun r => (List.range H35Enum.cert.perms.size).all fun d =>
    (List.range H35Sq.cert.orders.size).all fun o => !(H35Sq.validRename (d,o)) ||
      test r H35Enum.cert.perms[d]! H35Sq.cert.orders[o]!)=true := by decide +kernel

theorem table_for (r : Fin 5) (w : H35Sq.Rename) (hw : H35Sq.validRename w=true) :
    test H35Sq.cert.reps[r.val]! H35Enum.cert.perms[w.1]! H35Sq.cert.orders[w.2]! =true := by
  have hr : r.val<H35Sq.cert.reps.size := by rw [H35Sq.rep_count];exact r.isLt
  have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hw).1).1)
  have h := List.all_eq_true.mp (List.all_eq_true.mp (Array.all_eq_true_iff_forall_mem.mp tables_checked _
    (show H35Sq.cert.reps[r.val]!∈H35Sq.cert.reps by simp [getElem!_pos,hr])) _ (List.mem_range.mpr (of_decide_eq_true hh.1))) _ (List.mem_range.mpr (of_decide_eq_true hh.2))
  simpa [hw] using h
end H35SquareMap
