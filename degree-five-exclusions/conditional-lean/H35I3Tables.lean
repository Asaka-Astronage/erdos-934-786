import H35Four
import H35RootFacts

namespace H35I3Map
open H35Chart H35Enum H35Recipe H35Label

def dir (p : PermData) (v : Fin 5) : Fin 5 := ⟨p.1[v.val]!%5,Nat.mod_lt _ (by decide)⟩
def undoDir (p : PermData) (v : Fin 5) : Fin 5 := ⟨p.1.toList.idxOf v.val%5,Nat.mod_lt _ (by decide)⟩
def fwd (p : PermData) (t : Nat) :=
  if t<10 then p.2[t]! else if t<20 then 10+p.2[t-10]! else t
def back (p : PermData) (t : Nat) :=
  if t<10 then p.2.toList.idxOf t else if t<20 then 10+p.2.toList.idxOf (t-10) else t

def permCheck (p : PermData) :=
  (List.finRange 5).all (fun v => dir p (undoDir p v)==v && undoDir p (dir p v)==v) &&
  (List.range 21).all (fun t => fwd p t<21 && back p t<21 && fwd p (back p t)==t && back p (fwd p t)==t)

set_option maxHeartbeats 1000000000 in
theorem permutations : H35Enum.cert.perms.all permCheck=true := by decide +kernel

theorem inverse {p : PermData} (hp : p∈H35Enum.cert.perms) :
    (∀ v, dir p (undoDir p v)=v ∧ undoDir p (dir p v)=v) ∧
    (∀ t, fwd p (back p t)=t ∧ back p (fwd p t)=t) ∧
    (∀ t<21,fwd p t<21 ∧ back p t<21) := by
  have h := Array.all_eq_true_iff_forall_mem.mp permutations _ hp
  simp only [permCheck,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,List.mem_range,
    decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨h.1,?_,fun t ht => (h.2 t ht).1.1⟩
  intro t
  by_cases ht : t<21
  · have ht' := h.2 t ht
    exact ⟨ht'.1.2,ht'.2⟩
  · simp [back,fwd,show ¬t<10 by omega,show ¬t<20 by omega]

def equiv (p : PermData) (hp : p∈H35Enum.cert.perms) : Fin 5 ≃ Fin 5 :=
  ⟨dir p,undoDir p,fun v => ((inverse hp).1 v).2,fun v => ((inverse hp).1 v).1⟩

def pop (d : Shape) (ks : List Nat) (t : Nat) :=
  if t<10 then ks[t]! else if t<20 then ell d (t-10) ks[t-10]! else if t=20 ∧ d.kind≠0 then 1 else 0
def used (d : Shape) (ks : List Nat) (v : Nat) :=
  (numbers.map (fun q => if hasDir q v then ks[q]! else ell d q ks[q]!)).sum + extra d v

def ruleWeight (f : Nat → Nat) (r : Rule) (a b : Nat) :=
  (decide (f a ∈ r.left ∧ f b ∈ r.right)).toNat + (decide (f b ∈ r.left ∧ f a ∈ r.right)).toNat
theorem ruleWeight_comm (f : Nat → Nat) (r : Rule) (a b : Nat) :
    ruleWeight f r a b=ruleWeight f r b a := Nat.add_comm ..

def table (r : H35Enum.Rep) (p : PermData) :=
  let s := H35Recipe.i3 r
  let d := mapShape p r.cfg
  let ks := digits p r.counts
  let f := back p
  (List.range 21).all (fun t => pop d ks t == (bin s (f t)).size) &&
  (List.finRange 5).all (fun v => (16-used d ks (dir p v).val)==s.incidence[v.val]! &&
    (List.range 21).all (fun t => vec d t (dir p v).val == listed s (f t) v)) &&
  numbers.all (fun q => outerMix s (f q) (f (10+q))) &&
  (expected d).all (fun e => outerMix s (f e.1) (f e.2)) &&
  s.rules.all (fun r => match r.count with
    | none => true
    | some n => numbers.all (fun q => ruleWeight f r q (10+q)==0) &&
      ((expected d).map (fun e => ruleWeight f r e.1 e.2)).sum == n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem tables_checked : H35Enum.cert.reps.all (fun r => H35Enum.cert.perms.all (table r))=true := by decide +kernel

end H35I3Map
