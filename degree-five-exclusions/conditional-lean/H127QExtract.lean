import H127QFlow
import H127QSound
import H127AFineMeta
open Finset SimpleGraph
open scoped BigOperators
namespace H127Q
open H127 H127A H127Edge H127AFine H35Gadgets
lemma count_map_weight {α : Type*} (xs : List α) (f : α → H127Q.Code) (v : Code) :
    (xs.map f).count v=(xs.map (fun x => (f x==v).toNat)).sum := by
  rw [List.count_eq_countP,List.countP_map,count_to_sum]
  rfl
lemma count_normals (js : List Group) (f : Group→Nat) (v : Code) :
    (js.flatMap (fun j => List.replicate (f j) (normal j))).count v=
      (js.map (fun j => f j*(normal j==v).toNat)).sum := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    by_cases he : normal j=v <;> simp [List.count_replicate,he,Ne.symm,ih]
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (C : Context G u) (D : Naming G u)
include C
lemma actual_vectors (I : Nat) : ((U G u).toList.map (pointCode D)).Perm (expandConfig (current (key D I) (real D))) := by
  apply List.perm_iff_count.mpr
  intro v
  have hh := weighted_sum C D I (fun c => (c==v).toNat)
  have hn (j : Group) : ((groups.map (real D).n)[j.val]?).getD 0=(real D).n j := by simp [groups]
  simp only [expandConfig,current,hn,List.count_append,count_normals,count_map_weight]
  rw [←List.sum_toFinset _ (U G u).nodup_toList,Finset.toList_toFinset]
  exact hh

include D in
theorem find_alignment (I : Nat) (hi : 2*I=arcs G (B G u) (B G u))
    (cert : ∀ j : Fin catalogue.length,¬∃ σ,Satisfies (formulaFor catalogue[j]) σ)
    (headers : ∀ j,¬∃ σ,Satisfies (H127AFine.headerCNF j) σ) :
    ∃ k : Fin H127AFine.table.size, ∃ E : Naming G u, ∃ e, Aligned (f:=spec k) E e := by
  have hk : key D I∈catalogue := exists_family C D hi
  obtain ⟨n,hn,he⟩ := List.mem_iff_getElem.mp hk
  have hq : ¬∃ σ,Satisfies (formulaFor (key D I)) σ := he ▸ cert ⟨n,hn⟩
  have cov := state_covered (real_witness C D I hi) hq
  obtain ⟨k,hk,hm⟩ := List.mem_flatMap.mp cov
  obtain ⟨g,hg,heq⟩ := List.mem_map.mp hm
  have hf := (Bool.and_eq_true_iff.mp ((List.mem_filter.mp hk).2)).1
  have hinner : (key D I).inn=(spec k).param.innerEdges := beq_iff_eq.mp hf
  obtain ⟨good,rot⟩ := H127AFine.header_checked headers k
  let E : Naming G u := g.symm.trans D
  have hs := (actual_vectors C D I).map (readVector g)
  rw [←heq] at hs
  have perm := hs.trans (rot g hg)
  have hv : ((U G u).toList.map (counts E)).Perm (outerVecs (spec k)) := by
    rw [List.map_map] at perm
    convert perm using 1
    apply List.map_congr_left
    intro x hx
    funext i
    have ho := Finset.mem_toList.mp hx
    change counts D x (g.symm i)=coord (pointCode D x) (g.symm i)
    rw [valid_point C D ho]
  have hints : (spec k).base.innerArcs=arcs G (B G u) (B G u) := by
    change 2*(spec k).param.innerEdges=_
    exact (congrArg (2*·) hinner.symm).trans hi
  obtain ⟨e,ha⟩ := aligned_of_vectors C E good hints hv
  exact ⟨k,E,e,ha⟩

include D in
theorem fine_of_context (I : Nat) (hi : 2*I=arcs G (B G u) (B G u))
    (cert : ∀ j : Fin catalogue.length,¬∃ σ,Satisfies (formulaFor catalogue[j]) σ)
    (headers : ∀ j,¬∃ σ,Satisfies (H127AFine.headerCNF j) σ) :
    ∃ k : Fin H127AFine.table.size,∃ σ,Satisfies (H127AFine.indexed k) σ := by
  obtain ⟨k,_,_,ha⟩ := find_alignment C D I hi cert headers
  exact ⟨k,fine_model C ha⟩
end H127Q
#print axioms H127Q.fine_of_context
