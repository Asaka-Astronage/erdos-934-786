import H127Edge
import H127TwinModel
open Finset
namespace H127Edge
open H127Circuit H127SAT H127Fine H127Twin H35Gadgets

def mults (k : Nat) := [2,3,4,5].countP (fun j => decide (j≤k))
def early (a : Nat) := 4*(decide (a<1)).toNat+2*(decide (a<2)).toNat+
  2*(decide (4≤a)).toNat+4*(decide (5≤a)).toNat

lemma mults_eq {a : Nat} (h : a≤5) : mults a=a-1 := by interval_cases a <;> decide
lemma early_eq {a : Nat} (h : a≤5) : early a=6-a*(5-a) := by interval_cases a <;> decide

variable {p : Frame} {m : Matrix p.shape}
def rawCount (s : Bool) (x : Ix p) := (second p s).countP (m x)
def rawBranch (s : Bool) (x i : Ix p) := (branch p s i).countP (m x)
def rawDir (s : Bool) (x i : Ix p) := decide (0<rawBranch (m:=m) s x i)
def rawExtra (s : Bool) (x : Ix p) := ((second p s).map (fun z =>
  if m x z then parentCount p s z-1 else 0)).sum
def rawDup (s : Bool) (x : Ix p) := ((first p s).map (fun i => rawBranch (m:=m) s x i-1)).sum
def rawLoss (s : Bool) (x : Ix p) :=
  let a := rawCount (m:=m) s x
  6-a*(5-a)+rawExtra (m:=m) s x*(a-1)+rawDup (m:=m) s x*(5-a)
def innerN (s : Bool) := (pairs (second p s)).countP fun (x,y) => m x y
def overlapN (s : Bool) := ((pairs (outer p s)).map (fun (x,y) => if m x y then
  (first p s).countP (fun i => rawDir (m:=m) s x i && rawDir (m:=m) s y i) else 0)).sum
def allInner (x : Ix p) := (pairs (sites p.shape)).countP fun (y,z) => m y z && atTwo m x y && atTwo m x z

def BoolDegree (p : Frame) (m : Matrix p.shape) := ∀ x, let k := (sites p.shape).countP (m x)
  let b := degreeRange p.shape (tag p.shape x); b.1≤k ∧ k≤b.2

structure Fits (p : Frame) (m : Matrix p.shape) : Prop where
  symm : ∀ x y, m x y=m y x
  diag : ∀ x, m x x=false
  fixed : ∀ x y b, allowed p (label p x) (label p y)=some b → m x y=b
  degree : BoolDegree p m
  parent : ∀ s x, rawCount (m:=m) s x ≤ 5
  branchBound : ∀ s x i, rawBranch (m:=m) s x i≤5
  localInner : ∀ s, innerN (m:=m) s ≤ insideCap p s
  budget : ∀ s, (first p s).length*innerN (m:=m) s+
    ((outer p s).map (rawLoss (m:=m) s)).sum+overlapN (m:=m) s≤cap p s
  cover : ∀ s x, x∈outer p s → ∀ y, y∈outer p s → m x y=true →
    ∀ i∈first p s, rawDir (m:=m) s x i || rawDir (m:=m) s y i=true
  triangle : p.regular=true → ∀ x y z, m x y=true → m x z=true → m y z=false
  repetition : ∀ x, repN m x≤3 ∧ (p.free=true → repN m x=0) ∧
    2*repN m x+allInner (m:=m) x≤(if p.regular then 6 else 7) ∧
    (∀ u, p.regular=false → label p u=.root false → m x u=true →
      2*repN m x+allInner (m:=m) x≤4)
  maximal : ∀ x y, label p x=label p y →
    ranked p (fun i j => m (Equiv.swap x y i) (Equiv.swap x y j)) ≤ ranked p m
  close : ∀ x y v w, x≠v → x≠w → y≠v → y≠w → m x y=true → m v w=true →
    isNear m x v=true ∨ isNear m x w=true ∨ isNear m y v=true ∨ isNear m y w=true

structure Compatible (p : Frame) (m : Matrix p.shape) : Prop where
  symm : ∀ x y, m x y=m y x
  diag : ∀ x, m x x=false
  fixed : ∀ x y b, allowed p (label p x) (label p y)=some b → m x y=b
  degree : BoolDegree p m
  parent : ∀ s x, rawCount (m:=m) s x ≤ 5
  branchBound : ∀ s x i, rawBranch (m:=m) s x i≤5
  localInner : ∀ s, innerN (m:=m) s ≤ insideCap p s
  budget : ∀ s, (first p s).length*innerN (m:=m) s+
    ((outer p s).map (rawLoss (m:=m) s)).sum+overlapN (m:=m) s≤cap p s
  cover : ∀ s x, x∈outer p s → ∀ y, y∈outer p s → m x y=true →
    ∀ i∈first p s, rawDir (m:=m) s x i || rawDir (m:=m) s y i=true
  triangle : p.regular=true → ∀ x y z, m x y=true → m x z=true → m y z=false
  repetition : ∀ x, repN m x≤3 ∧ (p.free=true → repN m x=0) ∧
    2*repN m x+allInner (m:=m) x≤(if p.regular then 6 else 7) ∧
    (∀ u, p.regular=false → label p u=.root false → m x u=true →
      2*repN m x+allInner (m:=m) x≤4)
  close : ∀ x y v w, x≠v → x≠w → y≠v → y≠w → m x y=true → m v w=true →
    isNear m x v=true ∨ isNear m x w=true ∨ isNear m y v=true ∨ isNear m y w=true

def Fits.compatible (P : Fits p m) : Compatible p m :=
  ⟨P.symm,P.diag,P.fixed,P.degree,P.parent,P.branchBound,P.localInner,P.budget,P.cover,P.triangle,P.repetition,P.close⟩

open private H127SAT.edgeID_inj from H127Model
lemma scale_list {α : Type*} (L : List α) (f : α→Nat) (n : Nat) :
    (L.map (fun x => f x*n)).sum=(L.map f).sum*n := by induction L <;> simp_all [Nat.add_mul]

namespace Compatible
variable (P : Compatible p m)
include P
lemma eval_edge (x y) : val (assignment m) (arc p x y)=m x y := by
  unfold arc
  split
  · subst y; simp [P.diag]
  · cases h : allowed p (label p x) (label p y) with
    | some b => simp [P.fixed x y b h]
    | none =>
      simp only [val_atom,assignment]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨u,v,he,hv⟩
        rcases H127SAT.edgeID_inj p.shape u v x y he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hv
        · simpa only [P.symm u v] using hv
      · exact fun h => ⟨_,_,rfl,h⟩

lemma eval_near (x y) : val (assignment m) (nearBit p.shape (arc p) x y)=isNear m x y := by
  simp [nearBit,commonBits,Function.comp_def,eval_edge P,isNear,commonN,any_iff_count]
lemma eval_dir (s x i) : val (assignment m) (any ((branch p s i).map (arc p x)))=rawDir (m:=m) s x i := by
  simp [rawDir,rawBranch,eval_edge P,Function.comp_def,any_iff_count]

lemma path_value (s x) : (pathTerms p (arc p) s x).countP (val (assignment m))=rawLoss (m:=m) s x := by
  let a := rawCount (m:=m) s x
  let g := assignment m
  let ps := (second p s).map (arc p x)
  have hp : ps.countP (val g)=a := by simp only [ps,g,a,rawCount,countP_map_val,eval_edge P]
  have hb (i) : ((branch p s i).map (arc p x)).countP (val g)=rawBranch (m:=m) s x i := by
    simp only [g,rawBranch,countP_map_val,eval_edge P]
  have hmulti (z) : ([2,3,4,5].map fun j => conj (arc p x z) (atLeast j ps)).countP (val g) =
      if m x z then a-1 else 0 := by
    rw [List.countP_map]
    have hz := eval_edge P x z
    change val g (arc p x z)=_ at hz
    cases he : m x z <;> simp only [Function.comp_def,val_conj,hz,he,val_atLeast,hp,Bool.false_and,Bool.true_and,
      List.countP_false,Function.const_apply,Bool.false_eq_true,ite_false,ite_true]
    exact mults_eq (P.parent s x)
  have hcollision (i j) : ([1,2,3,4,5].map fun k =>
      conj (atLeast j ((branch p s i).map (arc p x))) (atLeast k ps).neg).countP (val g) =
      if j≤rawBranch (m:=m) s x i then 5-a else 0 := by
    rw [List.countP_map]
    simp only [Function.comp_def,val_conj,val_neg,val_atLeast,hb,hp]
    by_cases h : j≤rawBranch (m:=m) s x i <;> simp only [h,decide_true,decide_false,Bool.true_and,Bool.false_and,
      ite_true,ite_false,List.countP_false,Function.const_apply]
    have ha : a≤5 := P.parent s x
    interval_cases a <;> decide
  have hfour (i) : ([2,3,4,5].flatMap fun j => [1,2,3,4,5].map fun k =>
      conj (atLeast j ((branch p s i).map (arc p x))) (atLeast k ps).neg).countP (val g) =
      (rawBranch (m:=m) s x i-1)*(5-a) := by
    rw [countP_flat]
    simp only [hcollision]
    have h := P.branchBound s x i
    generalize hR : rawBranch (m:=m) s x i = r at *
    interval_cases r <;> simp <;> omega
  have htop : ((second p s).flatMap (fun z => (List.replicate (parentCount p s z-1) z).flatMap fun _ =>
    [2,3,4,5].map fun j => conj (arc p x z) (atLeast j ps))).countP (val g) =rawExtra (m:=m) s x*(a-1) := by
    rw [countP_flat]
    simp only [countP_flat,hmulti,List.map_replicate,List.sum_replicate]
    unfold rawExtra
    rw [←scale_list]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z hz
    cases he : m x z <;> simp [he]
  have hbottom := scale_list (first p s) (fun i => rawBranch (m:=m) s x i-1) (5-a)
  change List.countP (val g) (pathTerms p (arc p) s x) = _
  unfold pathTerms
  simp only [List.countP_append,List.countP_replicate,val_neg,val_atLeast]
  dsimp only [ps] at hp htop hfour
  rw [hp,htop,countP_flat]
  simp only [hfour]
  rw [hbottom]
  change _ = 6-a*(5-a)+rawExtra (m:=m) s x*(a-1)+rawDup (m:=m) s x*(5-a)
  congr 2
  have h := P.parent s x
  change a≤5 at h
  interval_cases a <;> decide

end Compatible

variable (P : Fits p m)
include P
lemma eval_edge (x y) : val (assignment m) (arc p x y)=m x y := Compatible.eval_edge P.compatible x y

lemma eval_near (x y) : val (assignment m) (nearBit p.shape (arc p) x y)=isNear m x y := Compatible.eval_near P.compatible x y

lemma eval_dir (s x i) : val (assignment m) (any ((branch p s i).map (arc p x)))=rawDir (m:=m) s x i := Compatible.eval_dir P.compatible s x i

lemma path_value (s x) : (pathTerms p (arc p) s x).countP (val (assignment m))=rawLoss (m:=m) s x := Compatible.path_value P.compatible s x

end H127Edge
