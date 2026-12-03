import H127QData
import H127AStatistics
open Finset SimpleGraph
open scoped BigOperators
namespace H127Q
set_option maxRecDepth 4096 in
lemma digits : ∀ a b c d : Fin 4, ∀ i : Axis,
    coord (pack (fun j => ![a.val,b.val,c.val,d.val] j)) i= ![a.val,b.val,c.val,d.val] i := by decide +kernel
lemma pack_coord (v : Axis→Nat) (h : ∀ i,v i<4) : coord (pack v)=v := by
  let a : Fin 4 := ⟨v 0,h 0⟩
  let b : Fin 4 := ⟨v 1,h 1⟩
  let c : Fin 4 := ⟨v 2,h 2⟩
  let d : Fin 4 := ⟨v 3,h 3⟩
  have hv : (fun j : Axis => ![a.val,b.val,c.val,d.val] j)=v := by funext j; fin_cases j <;> rfl
  funext i
  simpa only [hv] using digits a b c d i
lemma pack_inverse : ∀ v : Code, pack (coord v)=v := by decide +kernel
lemma normal_unique : Function.Injective normal := by
  exact (by decide +kernel : ∀ a b : Group,normal a=normal b → a=b)
lemma normal_coord : ∀ j i, coord (normal j) i=(decide (i∈pairAt j)).toNat := by decide +kernel

/-- Classes 0–5 have exceptional parent counts of that value. Class 6 holds ordinary pairs. -/
def kind (v : Code) : Fin 7 :=
  if groups.any (fun j => normal j=v) then 6 else Fin.ofNat 7 (total v)
def baseCost (i : Fin 7) : Nat := ![6,2,3,0,2,6,0] i
def classParents (i : Fin 7) : Nat := ![0,1,2,3,4,5,2] i
lemma class_facts : ∀ v : Code,total v≤5 → classParents (kind v)=total v ∧
    baseCost (kind v)≤charge v ∧ (∀ i : Fin 6,kind v=i.castSucc → v∈vals i.val) ∧
    (kind v=6 ↔ ∃ j,normal j=v) := by decide +kernel
lemma pair_complement : ∀ j k : Group,(∀ i : Axis,i∈pairAt j ∨ i∈pairAt k) ↔ k=opp j := by decide +kernel

lemma by_class {α β : Type*} [Fintype β] [DecidableEq β] (s : Finset α) (f : α→β) (g : β→Nat) :
    (∑ a∈s,g (f a))=∑ b : β, (s.filter fun a => f a=b).card*g b := by
  classical
  calc
    _ = ∑ b : β,∑ a∈s.filter (fun x => f x=b),g (f a) := by
      rw [sum_fiberwise_eq_sum_filter]; simp
    _ = _ := by
      apply sum_congr rfl
      intro b _
      calc
        _ = ∑ a∈s.filter (fun x => f x=b),g b := sum_congr rfl (fun a ha => congrArg g (mem_filter.mp ha).2)
        _ = _ := by simp

open H127 H127A H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (C : Context G u) (D : Naming G u)
noncomputable def pointCode (x : V) := pack (counts D x)
noncomputable def bucket (j : Fin 7) := (U G u).filter (fun x => kind (pointCode D x)=j)
noncomputable def freq (j : Fin 7) := (bucket D j).card
include C
lemma valid_point {x : V} (hx : x∈U G u) : coord (pointCode D x)=counts D x := by
  apply pack_coord
  intro i
  have h1 := single_le_sum (f:=fun z => counts D z i-1) (fun _ _ => Nat.zero_le _) hx
  have h2 := repeated_dir C D i
  omega
lemma point_total {x : V} (hx : x∈U G u) : total (pointCode D x)=parents G u x := by
  unfold total; rw [valid_point C D hx]; exact parent_sum C D x
lemma point_bound {x : V} (hx : x∈U G u) : total (pointCode D x)≤5 := by
  rw [point_total C D hx]; have := outer_degree C hx; omega
lemma point_charge {x : V} (hx : x∈U G u) : charge (pointCode D x)=loss G u x := by
  rw [loss_vector C D hx]; simp [charge,width,total,valid_point C D hx,axes]

lemma census_values {I : Nat} (hi : 2*I=arcs G (B G u) (B G u)) :
    (∑ j:Fin 7,freq D j)=30 ∧ (∑ j:Fin 7,freq D j*classParents j)+2*I=64 ∧
    (∑ j:Fin 7,freq D j*baseCost j)+4*I≤8 := by
  constructor
  · have h := by_class (U G u) (fun x => kind (pointCode D x)) (fun _ => 1)
    simpa [freq,bucket,outer_size C] using h.symm
  constructor
  · have h := by_class (U G u) (fun x => kind (pointCode D x)) classParents
    have he : (∑ x∈U G u,classParents (kind (pointCode D x)))=arcs G (U G u) (B G u) :=
      sum_congr rfl fun x hx => ((class_facts _ (point_bound C D hx)).1).trans (point_total C D hx)
    change (∑ x∈U G u,classParents (kind (pointCode D x)))=∑ j:Fin 7,freq D j*classParents j at h
    rw [←h,he,hi]; exact totals C
  · have h := by_class (U G u) (fun x => kind (pointCode D x)) baseCost
    have hh := sum_le_sum (s:=U G u) (fun x hx =>
      ((class_facts _ (point_bound C D hx)).2.1).trans_eq (point_charge C D hx))
    change _=∑ j:Fin 7,freq D j*baseCost j at h
    rw [←h]
    have := census_loss C
    omega

lemma exists_family {I : Nat} (hi : 2*I=arcs G (B G u) (B G u)) :
    family I (freq D 0) (freq D 1) (freq D 2) (freq D 3) (freq D 4) (freq D 5) ∈ catalogue := by
  have ⟨hp,ht,hl⟩ := census_values C D hi
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,baseCost,classParents] at hp ht hl
  dsimp at hp ht hl
  let a := freq D 0
  let b := freq D 1
  let d := freq D 2
  let e := freq D 3
  let f := freq D 4
  let h := freq D 5
  let n := freq D 6
  change a+(b+(d+(e+(f+(h+(n+0))))))=30 at hp
  change (a*0+(b*1+(d*2+(e*3+(f*4+(h*5+(n*2+0)))))))+2*I=64 at ht
  change (a*6+(b*2+(d*3+(e*0+(f*2+(h*6+(n*0+0)))))))+4*I≤8 at hl
  have he : e=4+2*a+b-(2*I+2*f+3*h) := by omega
  change family I a b d e f h∈catalogue
  unfold catalogue
  apply List.mem_flatMap.mpr; refine ⟨I,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr; refine ⟨a,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr; refine ⟨b,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr; refine ⟨d,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr; refine ⟨f,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_filterMap.mpr; refine ⟨h,List.mem_range.mpr (by omega),?_⟩
  rw [if_pos (by constructor <;> omega),he]

end H127Q
