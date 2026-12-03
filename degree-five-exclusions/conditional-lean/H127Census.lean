import H127Shade
import H127TwinB

open Finset SimpleGraph
open scoped BigOperators
open private H35c.active_mem H35c.mem_nbr H35c.nbr H35c.adj_active from H35_131c
namespace H127Twin
open H127 H127SAT

def isCell (a b : Option Arm) (c : Color) := match c with
  | .rest x y _ => x==a && y==b
  | _ => false

def pop {α : Type*} [Fintype α] (f : α → Color) (q : Color → Bool) :=
  (univ.filter (fun a => q (f a)=true)).card

def qty {α : Type*} [Fintype α] (f : α → Color) (t : Color) := pop f (· == t)

lemma pop_fibers {α : Type*} [Fintype α] (f : α → Color) (q : Color → Bool) :
    pop f q = ∑ c, if q c then qty f c else 0 := by
  classical
  simp only [qty,pop,beq_iff_eq]
  calc
    _ = ∑ c ∈ univ.filter (fun t => q t=true), ∑ x ∈ univ.filter (fun a => f a=c), 1 := by
      rw [sum_fiberwise_eq_sum_filter]
      simp
    _ = _ := by rw [sum_filter]; simp [pop]

lemma pop_cancel {α β : Type*} [Fintype α] [Fintype β] {f : α → Color} {g : β → Color}
    (q : Color → Bool) (t : Color) (ht : q t=true) (he : pop f q=pop g q)
    (others : ∀ c, q c=true → c≠t → qty f c=qty g c) : qty f t=qty g t := by
  classical
  rw [pop_fibers,pop_fibers] at he
  let F := fun c => if q c then qty f c else 0
  let G := fun c => if q c then qty g c else 0
  have hF := sum_erase_add (univ : Finset Color) F (mem_univ t)
  have hG := sum_erase_add (univ : Finset Color) G (mem_univ t)
  have hs : ∑ c ∈ univ.erase t, F c = ∑ c ∈ univ.erase t, G c := by
    apply sum_congr rfl
    intro c hc
    by_cases h : q c=true
    · simp [F,G,h,others c h (mem_erase.mp hc).1]
    · simp [F,G,h]
  change ∑ c, F c = ∑ c, G c at he
  have hf : F t=qty f t := by simp [F,ht]
  have hg : G t=qty g t := by simp [G,ht]
  omega

lemma color_pop (p : Chart) (q : Color→Bool) : pop (color p) q=p.colors.toList.countP q := by
  have eq : (sites p.shape).map (color p) = p.colors.toList := by
    apply List.ext_getElem
    · calc
        _ = (sites p.shape).length := List.length_map (color p)
        _ = p.shape.labels.size := List.length_finRange
        _ = p.colors.size := Array.size_map
        _ = _ := Array.length_toList.symm
    · intro i hi hi'; simp [sites,color]
  rw [← eq,List.countP_map, List.countP_eq_length_filter]
  have hnod := (List.nodup_finRange p.shape.labels.size).filter (p:=q ∘ color p)
  unfold sites
  rw [← List.toFinset_card_of_nodup hnod]
  apply congrArg Finset.card
  ext x; simp [pop,sites,Function.comp_def]

def stats (p : Chart) (k r : Nat) : Prop :=
  p.colors.size=52 ∧ (∀ s, p.colors.toList.countP (· == Color.root s)=1) ∧
    (∀ s i, p.colors.toList.countP (· == Color.spoke s i)=1) ∧
    (∀ i j, p.colors.toList.countP (isCell (some i) (some j))=cells k r i j) ∧
    (∀ s i, p.colors.toList.countP (starEdge k s i)=5)
instance (p k r) : Decidable (stats p k r) := by unfold stats; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 80000000 in
theorem checked : ∀ k r : Fin 5, k.val+r.val≤4 → (k.val=0 → r.val=0) → ∀ l : Fin 3,
    stats (make k r l) k r ∧
    (∀ a b : Option Arm, (make k r l).colors.toList.countP (· == Color.rest a b true) =
      if a=none ∧ b=none then l.val else 0) := by decide +kernel

end H127Twin

namespace H127
open H127Twin
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {R : Roots G} (X : Arms R)

lemma Arms.noDoubleAtZero (hf : Admissible G) (hk : X.k=0) : X.r=0 := by
  let C := fun j : Fin 4 => common G (tip X false 0) (tip X true j)
  have sub : univ.biUnion C ⊆ nb G (B G (R.point false)) (tip X false 0) := by
    intro z hz
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hz
    exact (H35c.mem_nbr G).mpr ⟨R.cell_second (s:=false) (X.arm false 0).property (X.arm true j).property h,
      (mem_A G).mp ((H35c.mem_nbr G).mp h).1⟩
  have hc := card_le_card sub
  rw [((R.clean false).children _ (X.arm false 0).property).1,card_biUnion] at hc
  · have hC (j : Fin 4) : (C j).card=cells 0 X.r 0 j := hk ▸ X.cells_eq hf 0 j
    simp only [hC,Fin.sum_univ_four] at hc
    by_contra h; simp [cells,show 0<X.r by omega] at hc
  · intro i _ j _ hne
    refine disjoint_left.mpr fun z hi hj => hne ?_
    change z∈common G (tip X false 0) (tip X true i) at hi
    have hb := R.cell_second (s:=true) (X.arm true i).property (X.arm false 0).property ((common_symm (G:=G) _ _) ▸ hi)
    apply (X.arm true).injective
    apply Subtype.ext
    exact card_le_one.mp ((R.clean true).parent z hb).le _
      ((H35c.mem_nbr G).mpr ⟨(X.arm true i).property,((H35c.mem_nbr G).mp hi).2.symm⟩) _
      ((H35c.mem_nbr G).mpr ⟨(X.arm true j).property,((H35c.mem_nbr G).mp hj).2.symm⟩)

noncomputable abbrev real (x : ↥(live G)) := shade X x.val

lemma Arms.pop_real (q : Color→Bool) (S : Finset V) (hl : S⊆ live G)
    (he : ∀ x ∈ live G, q (shade X x)=true ↔ x∈S) : pop (real X) q=S.card := by
  classical
  apply card_bij (fun x _ => x.val)
  · intro x hx; exact (he x.val x.property).mp (mem_filter.mp hx).2
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro z hz
    exact ⟨⟨z,hl hz⟩,mem_filter.mpr ⟨mem_univ _,(he z (hl hz)).mpr hz⟩,rfl⟩

lemma root_qty (s : Bool) : qty (real X) (.root s)=1 := by
  apply Eq.trans (X.pop_real _ {R.point s} ?_ ?_) (card_singleton _)
  · apply singleton_subset_iff.mpr
    exact (H35c.active_mem G).mpr (by rw [(R.clean s).deg]; decide)
  · intro x _; simp [X.shade_root]

lemma spoke_qty (s : Bool) (i : Fin 4) : qty (real X) (.spoke s i)=1 := by
  apply Eq.trans (X.pop_real _ {tip X s i} ?_ ?_) (card_singleton _)
  · exact singleton_subset_iff.mpr (H35c.adj_active G ((mem_A G).mp (X.arm s i).property).symm)
  · intro x _; simp [X.shade_spoke]

lemma shared_pop (hf : Admissible G) (i j : Fin 4) :
    pop (real X) (isCell (some i) (some j))=cells X.k X.r i j := by
  apply Eq.trans (X.pop_real _ (common G (tip X false i) (tip X true j)) ?_ ?_) (X.cells_eq hf i j)
  · intro z hz; exact H35c.adj_active G ((H35c.mem_nbr G).mp hz).2.symm
  · intro x _
    rw [← X.shared_shade]
    cases he : shade X x <;> simp [isCell]

lemma star_pop (s : Bool) (i : Fin 4) : pop (real X) (starEdge X.k s i)=5 := by
  apply Eq.trans (X.pop_real _ (G.neighborFinset (tip X s i)) ?_ ?_) ?_
  · intro z hz; exact H35c.adj_active G (show G.Adj (tip X s i) z by simpa using hz).symm
  · intro x _; simpa using X.spoke_shade x s i
  · exact (G.card_neighborFinset_eq_degree _).trans ((R.clean s).children _ (X.arm s i).property).2.1

end H127
