import H127QCensus
import H127QState
open Finset SimpleGraph
open scoped BigOperators
open private H35c.mem_nbr H35c.nbr H35c.cross H35c.outer_degree H35c.directions_cover from H35_131c
namespace H127Q
open H127 H127A H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (C : Context G u) (D : Naming G u)
noncomputable def part (j : Fin 6) : List V := (bucket D j.castSucc).toList.mergeSort
    (fun x y => decide ((pointCode D x).val≤(pointCode D y).val))
noncomputable def specials := (List.finRange 6).flatMap (part D)
noncomputable def normalSet (j : Group) := (U G u).filter (fun x => pointCode D x=normal j)
noncomputable def key (I : Nat) := family I (freq D 0) (freq D 1) (freq D 2) (freq D 3) (freq D 4) (freq D 5)
noncomputable def atPoint (x : Nat) := (specials D)[x]?.getD u
noncomputable def real : State :=
  ⟨fun x => pointCode D (atPoint D x),fun j => (normalSet D j).card,
   fun x y => decide (G.Adj (atPoint D x) (atPoint D y)),
   fun x j => (nb G (normalSet D j) (atPoint D x)).card,
   fun j => arcs G (normalSet D j) (normalSet D (opp j))⟩
lemma part_mem (j : Fin 6) (x : V) : x∈part D j ↔ x∈U G u ∧ kind (pointCode D x)=j.castSucc := by
  simp [part,bucket]
lemma length_part (j : Fin 6) : (part D j).length=freq D j.castSucc := by simp [part,freq]
lemma heads (I : Nat) : (key D I).slots=(List.finRange 6).flatMap
    (fun i => List.replicate (freq D i.castSucc) i.val) := by simp [key,family,List.finRange_succ,List.append_assoc]
lemma size_key (I : Nat) : (key D I).slots.length=(specials D).length := by
  rw [heads]; simp [specials,List.length_flatMap,List.map_map,Function.comp_def,length_part]
lemma in_special (x : V) : x∈specials D ↔ ∃ j : Fin 6, x∈U G u ∧ kind (pointCode D x)=j.castSucc := by
  simp [specials,part_mem]
lemma in_special_out (x : V) (hx : x∈specials D) : x∈U G u := ((in_special D x).mp hx).choose_spec.1
lemma normal_out (j : Group) : normalSet D j⊆U G u := filter_subset _ _
lemma special_iff (x : V) : x∈specials D ↔ x∈U G u ∧ kind (pointCode D x)≠6 := by
  rw [in_special]
  constructor
  · rintro ⟨j,hx,hj⟩; exact ⟨hx,by rw [hj]; have := j.isLt; intro h; have := congrArg Fin.val h; simp at this; omega⟩
  · rintro ⟨hx,hj⟩
    let n := kind (pointCode D x)
    have hn : n.val<6 := by have := n.isLt; have : n.val≠6 := fun he => hj (Fin.ext he); omega
    exact ⟨⟨n.val,hn⟩,hx,Fin.ext rfl⟩
lemma special_nodup : (specials D).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro j _; exact (List.mergeSort_perm ..).nodup_iff.mpr (Finset.nodup_toList _)
  · apply (List.nodup_finRange 6).imp
    intro a b h
    intro x h1 h2
    exact h (Fin.ext (congrArg (fun v : Fin 7 => v.val) (((part_mem D a x).mp h1).2.symm.trans ((part_mem D b x).mp h2).2)))
lemma atPoint_mem {I x : Nat} (hx : x∈picks (key D I)) : atPoint D x∈specials D := by
  have hh : x<(specials D).length := by simpa [picks,size_key] using hx
  simp [atPoint,hh]
lemma map_atPoint (I : Nat) : (picks (key D I)).map (atPoint D)=specials D := by
  apply List.ext_getElem (by simp [picks,size_key])
  intro i hi hj
  simp [picks,atPoint,hj]
lemma indexed_sum (I : Nat) (f : V→Nat) :
    ((picks (key D I)).map (fun x => f (atPoint D x))).sum= ∑ x∈(specials D).toFinset,f x := by
  conv_rhs => rw [List.sum_toFinset f (special_nodup D)]
  rw [←map_atPoint D I,List.map_map]; rfl

include C
lemma parent_word (I : Nat) : (key D I).slots=(specials D).map (fun x => total (pointCode D x)) := by
  rw [heads,specials,List.map_flatMap]
  congr 1
  funext i
  rw [←length_part D i]
  apply Eq.symm
  apply List.eq_replicate_iff.mpr
  constructor
  · simp
  · intro n hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    obtain ⟨ho,hk⟩ := (part_mem D i x).mp hx
    have he := (class_facts _ (point_bound C D ho)).1
    rw [hk] at he
    exact he.symm.trans (by fin_cases i <;> rfl)

lemma degree_at (I x : Nat) (hx : x∈picks (key D I)) :
    deg (key D I) x=total ((real D).vec x) := by
  have hi : x<(specials D).length := by simpa [picks,size_key] using hx
  simp [deg,parent_word C D,real,atPoint,hi]

lemma split_sum (I : Nat) (f : V→Nat) :
    (∑ x∈U G u,f x)=((picks (key D I)).map (fun x => f (atPoint D x))).sum+
      ∑ j : Group,∑ x∈normalSet D j,f x := by
  rw [indexed_sum]
  have hsp : (specials D).toFinset=(U G u).filter (fun x => kind (pointCode D x)≠6) := by
    ext z; simp [special_iff]
  have hn : (∑ j:Group,∑ x∈normalSet D j,f x) =
      ∑ x∈U G u,if kind (pointCode D x)=6 then f x else 0 := by
    simp only [normalSet,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    by_cases hk : kind (pointCode D x)=6
    · obtain ⟨j,hj⟩ := (class_facts _ (point_bound C D hx)).2.2.2.mp hk
      rw [if_pos hk,←hj]
      simp [normal_unique.eq_iff]
    · have hnone := mt (class_facts _ (point_bound C D hx)).2.2.2.mpr hk
      have neq (j : Group) : pointCode D x≠normal j := fun h => hnone ⟨j,h.symm⟩
      simp [hk,neq]
  rw [hsp,sum_filter,hn,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hk : kind (pointCode D x)=6 <;> simp [hk]

end H127Q
