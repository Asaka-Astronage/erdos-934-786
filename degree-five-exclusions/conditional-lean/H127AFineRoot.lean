import H127EdgeFits
open Finset SimpleGraph
open scoped BigOperators
open private H35c.mem_nbr H35c.second_parent H35c.second_card_le_cross H35c.first_of_full_cross
  H35c.outer_spec H35c.outer_degree H35c.nbr H35c.cross H35c.weighted_swap from H35_131c
namespace H127A
open H127 H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

structure Context (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Prop extends CleanRoot G u where
  candidate : EdgeCase G false
  high : ∀ x∈live G, x≠u → G.degree x=5

lemma of_boundary (R : EdgeRoot G false) (C : EdgeCase G false) (hr : repeatsAt G (R.pt false)=0) :
    Context G (R.pt false) := by
  let u := R.pt false
  have h4 : G.degree u=4 := R.degree false
  have h16 := R.cross_first false
  rw [R.halfcard,R.halfcard] at h16
  norm_num [tips,List.finRange_succ] at h16
  change arcs G (B G u) (A G u)=16 at h16
  have hl := H35c.second_card_le_cross G u
  change (B G u).card≤arcs G (B G u) (A G u) at hl
  change arcs G (B G u) (A G u)-(B G u).card=0 at hr
  have hb : (B G u).card=16 := by omega
  refine ⟨⟨h4,H35c.first_of_full_cross G C.deg ?_,hb,?_⟩,C,fun x hx hne => R.high x hx (.inr hne)⟩
  · change arcs G (B G u) (A G u)=(A G u).card*4
    rw [h16,show (A G u).card=4 from h4]
  · intro z hz
    exact (H35c.tight_at (S:=B G u) (f:=fun _ => 1) (g:=fun z => (common G u z).card)
      (fun w hw => H35c.second_parent G hw) (by change _ = arcs G (B G u) (A G u); simp [hb,h16]) z hz).symm

variable {u : V} (C : Context G u)
abbrev Naming (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) := Fin 4 ≃ ↥(A G u)
noncomputable def Context.naming : Naming G u := Fintype.equivOfCardEq <| by
  rw [Fintype.card_fin,Fintype.card_coe]
  exact C.deg.symm
variable (D : Naming G u)
abbrev kids (i : Fin 4) := nb G (B G u) (D i).val
abbrev Vector4 := Fin 4 → Nat
noncomputable def counts (x : V) : Vector4 := fun i => branchSize G u x (D i).val

include C in
lemma kids_size (i : Fin 4) : (kids D i).card=4 := (C.children _ (D i).property).1
include C in
lemma kids_near (i : Fin 4) : G.neighborFinset (D i).val=insert u (kids D i) :=
  (C.children _ (D i).property).2.2

lemma sum_dirs (f : V→Nat) :
    ((List.finRange 4).map (fun i => f (D i).val)).sum=∑ z∈A G u,f z := by
  rw [←List.sum_toFinset _ (List.nodup_finRange 4)]
  apply sum_bij (fun i _ => (D i).val)
  · exact fun i _ => (D i).property
  · exact fun i _ j _ h => D.injective (Subtype.ext h)
  · intro z hz
    exact ⟨D.symm ⟨z,hz⟩,List.mem_toFinset.mpr (List.mem_finRange _),congrArg Subtype.val (D.apply_symm_apply _)⟩
  · exact fun _ _ => rfl

include C in
lemma parent_sum (x : V) : ((List.finRange 4).map (counts D x)).sum = parents G u x := by
  have h0 : extraPaths G u x=0 := sum_eq_zero fun z hz => by
    simp [C.parent z ((H35c.mem_nbr G).mp hz).1]
  change ((List.finRange 4).map (fun i => branchSize G u x (D i).val)).sum=_
  rw [sum_dirs D (branchSize G u x),sum_branches,h0,Nat.add_zero]

lemma present_count (x : V) : (List.finRange 4).countP (fun i => decide (0<counts D x i))=directionCount G u x := by
  rw [count_to_sum]
  change ((List.finRange 4).map (fun i => (decide (0<branchSize G u x (D i).val)).toNat)).sum=_
  rw [sum_dirs D (fun v => (decide (0<branchSize G u x v)).toNat)]
  change _=(dirs G u x).card
  rw [card_eq_sum_ones]
  let ds := dirs G u x
  have he : ds=(A G u).filter (·∈ds) := by
    ext z; simp only [mem_filter]; exact ⟨fun h => ⟨H35c.dir_subset G u x h,h⟩,And.right⟩
  change _=∑ z∈ds,1
  conv_rhs => rw [he,sum_filter]
  apply sum_congr rfl
  intro i hi
  by_cases h : i∈ds
  · rw [if_pos h]; simp [(branch_presence hi).mpr h]
  · rw [if_neg h]; simp [mt (branch_presence hi).mp h]

end H127A
