import H127BestEncoding
import H127EdgeModel
open Finset
namespace H127Edge
open H35Gadgets H127Circuit H127SAT H127Fine H127Twin
variable {p : Frame}
def admissibleMark (m : Matrix p.shape) (u v z : Ix p) := decide (z≠u ∧ z≠v ∧
  m u z=false ∧ m v z=false ∧ 2≤commonN m u z+commonN m v z)

def matrixCross (m : Matrix p.shape) (u v : Ix p) :=
  (((sites p.shape).filter (fun z => z != v && m u z)).map (fun z => commonN m v z-1)).sum

namespace Compatible
variable {p : Frame} {m : Matrix p.shape} (P : Compatible p m)
include P
lemma commonLevel (x y : Ix p) (k : Nat) :
    val (assignment m) (atLeast k (commonBits p.shape (arc p) x y))=decide (k≤commonN m x y) := by
  simp only [val_atLeast,commonBits,List.countP_map,Function.comp_def,val_conj,eval_edge P,commonN]
  rfl

lemma marks_le (u v : Ix p) :
    (bestMarks p (arc p) (nearBit p.shape (arc p)) (fun x y => atLeast 2 (commonBits p.shape (arc p) x y)) u v).countP
      (val (assignment m)) ≤ (sites p.shape).countP (admissibleMark m u v) := by
  unfold bestMarks
  rw [List.countP_map,List.countP_filter]
  apply countP_le
  intro z hz
  simp only [Function.comp_def,Bool.and_eq_true,Bool.not_eq_true',val_conj,val_disj,val_neg,eval_edge P,
    eval_near P,bne_iff_ne,true_and] at hz
  have h1 : z≠u := by tauto
  have h2 : z≠v := by tauto
  have hu : m u z=false := by cases he : m u z <;> simp_all
  have hv : m v z=false := by cases he : m v z <;> simp_all
  have ht : val (assignment m) (disj (conj (nearBit p.shape (arc p) u z) (nearBit p.shape (arc p) v z))
      (if p.free then Lit.fixed false else disj (atLeast 2 (commonBits p.shape (arc p) u z))
       (atLeast 2 (commonBits p.shape (arc p) v z))))=true := by
    simp only [val_disj,val_conj,eval_near P]
    tauto
  apply decide_eq_true
  refine ⟨h1,h2,hu,hv,?_⟩
  simp only [val_disj,val_conj,eval_near P] at ht
  by_cases hf : p.free=true
  · simp [hf,val_fixed,isNear,hu,hv] at ht; omega
  · simp only [hf,Bool.false_eq_true,ite_false,val_disj,commonLevel P,isNear,hu,hv,Bool.false_or,Bool.or_eq_true_iff,
      Bool.and_eq_true,decide_eq_true_eq] at ht
    omega

lemma cross_le (u v : Ix p) (hbd : ∀ x y,commonN m x y≤5) :
    (bestCross p (arc p) (fun x y j => atLeast j (commonBits p.shape (arc p) x y)) u v).countP
    (val (assignment m)) = matrixCross m u v := by
  unfold bestCross matrixCross
  rw [countP_flat,show (fun z : Ix p => z != v && m u z)=(fun z => m u z && z != v) by funext z; exact Bool.and_comm ..,
    ←List.filter_filter]
  generalize (sites p.shape).filter (· != v)=ys
  have hc (z : Ix p) : (([2,3,4,5] : List Nat).map (fun k =>
      conj (arc p u z) (atLeast k (commonBits p.shape (arc p) v z)))).countP (val (assignment m)) =
      if m u z then commonN m v z-1 else 0 := by
    simp only [List.countP_map,Function.comp_def,val_conj,eval_edge P,commonLevel P]
    cases h : m u z
    · simp
    · exact mults_eq (hbd v z)
  induction ys with
  | nil => rfl
  | cons z zs ih =>
    calc
      _ = (if m u z then commonN m v z-1 else 0) +
        (((zs.filter (m u)).map (fun w => commonN m v w-1)).sum) := congrArg₂ Nat.add (hc z) ih
      _ = _ := by cases he : m u z <;> simp [List.filter_cons,he]

end Compatible
variable {p : Frame} {m : Matrix p.shape} (P : Fits p m)
include P
lemma commonLevel (x y : Ix p) (k : Nat) :
    val (assignment m) (atLeast k (commonBits p.shape (arc p) x y))=decide (k≤commonN m x y) := Compatible.commonLevel P.compatible x y k

lemma marks_le (u v : Ix p) :
    (bestMarks p (arc p) (nearBit p.shape (arc p)) (fun x y => atLeast 2 (commonBits p.shape (arc p) x y)) u v).countP
      (val (assignment m)) ≤ (sites p.shape).countP (admissibleMark m u v) := Compatible.marks_le P.compatible u v

lemma cross_le (u v : Ix p) (hbd : ∀ x y,commonN m x y≤5) :
    (bestCross p (arc p) (fun x y j => atLeast j (commonBits p.shape (arc p) x y)) u v).countP
    (val (assignment m)) = matrixCross m u v := Compatible.cross_le P.compatible u v hbd

end H127Edge
