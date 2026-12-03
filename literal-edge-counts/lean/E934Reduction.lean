import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

namespace Erdos934Reduction

open scoped ENat BigOperators

/-- Two edges whose four cross distances are all at least `t`.
This definition is copied from FormalConjectures, Erdős problem 934. -/
def HasFarEdges {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧
    ∀ a ∈ ({u, v} : Set V), ∀ b ∈ ({w, x} : Set V), (t : ℕ∞) ≤ G.edist a b

section Counting

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private noncomputable def rootDist (G : SimpleGraph (Fin n)) (u v w : Fin n) : ℕ∞ :=
  min (G.edist w u) (G.edist w v)

private theorem rootDist_zero {u v w : Fin n} :
    rootDist G u v w = 0 ↔ w = u ∨ w = v := by
  constructor
  · simp [rootDist, min_eq_iff]
    exact fun h => h.imp And.left And.left
  · rintro (rfl | rfl) <;> simp [rootDist]

private theorem rootDist_step {u v w z : Fin n} (h : G.Adj w z) :
    rootDist G u v w ≤ rootDist G u v z + 1 := by
  unfold rootDist
  have hu := G.edist_triangle (u := w) (v := z) (w := u)
  have hv := G.edist_triangle (u := w) (v := z) (w := v)
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr h, add_comm (1 : ℕ∞)] at hu hv
  rcases min_cases (G.edist z u) (G.edist z v) with ⟨he, _⟩ | ⟨he, _⟩
  · rw [he]
    exact (min_le_left _ _).trans hu
  · rw [he]
    exact (min_le_right _ _).trans hv

private theorem rootDist_predecessor {u v w : Fin n} {i : ℕ}
    (hw : rootDist G u v w = (↑(i + 1) : ℕ∞)) :
    ∃ z, G.Adj w z ∧ rootDist G u v z = (i : ℕ∞) := by
  have predecessor (r : Fin n) (hr : G.edist w r = (↑(i + 1) : ℕ∞))
      (hmin : ∀ z, rootDist G u v z ≤ G.edist z r) :
      ∃ z, G.Adj w z ∧ rootDist G u v z = (i : ℕ∞) := by
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hr
    cases p with
    | nil => simp at hp
    | cons h p =>
      have hl : p.length = i := by simpa using hp
      refine ⟨_, h, le_antisymm ((hmin _).trans (hl ▸ p.edist_le)) ?_⟩
      have hs := rootDist_step (u := u) (v := v) h
      rw [hw, Nat.cast_add, Nat.cast_one] at hs
      exact le_of_not_gt (fun hlt =>
        (not_lt_of_ge hs) ((ENat.add_lt_add_iff_right (by simp)).mpr hlt))
  rcases min_cases (G.edist w u) (G.edist w v) with ⟨he, _⟩ | ⟨he, _⟩
  · exact predecessor u (he.symm.trans hw) (fun _ => min_le_left _ _)
  · exact predecessor v (he.symm.trans hw) (fun _ => min_le_right _ _)

private theorem card_biUnion_bound {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (k : ℕ)
    (h : ∀ a ∈ s, (f a).card ≤ k) :
    (s.biUnion f).card ≤ s.card * k := by
  calc
    _ ≤ ∑ a ∈ s, (f a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ s, k := Finset.sum_le_sum h
    _ = _ := Finset.sum_const_nat (fun _ _ => rfl)

variable [DecidableRel G.Adj]

/-- Count outward neighbors at each layer and cover the edges by their nearer endpoints. -/
private theorem edge_bound_from_root {u v : Fin n}
    (huv : G.Adj u v) (hmax : ∀ w, G.degree w ≤ 3) (hfar : ¬ HasFarEdges G 4) :
    G.edgeFinset.card ≤ 1 + 15 * (G.degree u - 1 + (G.degree v - 1)) := by
  classical
  let δ := rootDist G u v
  let root : Sym2 (Fin n) := s(u, v)
  -- Omit the root edge and all neighbors in strictly earlier layers.
  let forward (w : Fin n) : Finset (Fin n) :=
    (G.neighborFinset w).filter (fun z => δ w ≤ δ z ∧ s(w, z) ≠ root)
  let layer (i : ℕ) : Finset (Fin n) := Finset.univ.filter (fun w => δ w = (i : ℕ∞))
  have mem_layer {i : ℕ} {w : Fin n} : w ∈ layer i ↔ δ w = (i : ℕ∞) := by
    simp [layer]
  have zero_layer : layer 0 = {u, v} := by
    ext w
    simp [mem_layer, δ, rootDist_zero]
  have forward_sub_erase {w z : Fin n} (h : G.Adj w z) (hz : z ∉ forward w) :
      (forward w).card ≤ G.degree w - 1 := by
    have hm : z ∈ G.neighborFinset w := (G.mem_neighborFinset _ z).mpr h
    have hs : forward w ⊆ (G.neighborFinset w).erase z := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun he => hz (he ▸ hx), (Finset.mem_filter.mp hx).1⟩
    have hc := Finset.card_le_card hs
    have he := Finset.card_erase_add_one hm
    rw [SimpleGraph.card_neighborFinset_eq_degree] at he
    omega
  have forward_u : (forward u).card ≤ G.degree u - 1 :=
    forward_sub_erase huv (by simp [forward, root])
  have forward_v : (forward v).card ≤ G.degree v - 1 :=
    forward_sub_erase huv.symm (by simp [forward, root])
  have forward_pos {i : ℕ} {w : Fin n} (hw : w ∈ layer (i + 1)) :
      (forward w).card ≤ 2 := by
    obtain ⟨z, hwz, hz⟩ := rootDist_predecessor (mem_layer.mp hw)
    change δ z = (i : ℕ∞) at hz
    have hlt : δ z < δ w := by
      rw [mem_layer.mp hw, hz]
      exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self i)
    have hc := forward_sub_erase hwz (fun hm => (not_le_of_gt hlt) (Finset.mem_filter.mp hm).2.1)
    have hd := hmax w
    omega
  have predecessor_forward (i : ℕ) :
      layer (i + 1) ⊆ (layer i).biUnion forward := by
    intro w hw
    obtain ⟨z, hwz, hz⟩ := rootDist_predecessor (mem_layer.mp hw)
    change δ z = (i : ℕ∞) at hz
    have hpos : 0 < δ w := by
      rw [mem_layer.mp hw]
      exact ENat.natCast_lt_natCast.mpr (Nat.zero_lt_succ i)
    have hne : s(z, w) ≠ root := by
      intro he
      have hm : w ∈ root := he ▸ (Sym2.mem_iff.mpr (Or.inr rfl) : w ∈ s(z, w))
      exact hpos.ne' (rootDist_zero.mpr (Sym2.mem_iff.mp hm))
    refine Finset.mem_biUnion.mpr ⟨z, mem_layer.mpr hz, Finset.mem_filter.mpr
      ⟨(G.mem_neighborFinset _ w).mpr hwz.symm, ?_, hne⟩⟩
    rw [hz, mem_layer.mp hw]
    exact ENat.natCast_le_natCast.mpr (Nat.le_succ i)
  let budget := G.degree u - 1 + (G.degree v - 1)
  have root_sum : (∑ w ∈ layer 0, (forward w).card) ≤ budget := by
    rw [zero_layer, Finset.sum_insert (by simpa using huv.ne), Finset.sum_singleton]
    exact Nat.add_le_add forward_u forward_v
  have layer_one : (layer 1).card ≤ budget :=
    (Finset.card_le_card (predecessor_forward 0)).trans (Finset.card_biUnion_le.trans root_sum)
  have layer_next (i : ℕ) : (layer (i + 2)).card ≤ (layer (i + 1)).card * 2 :=
    (Finset.card_le_card (predecessor_forward (i + 1))).trans
      (card_biUnion_bound _ _ _ (fun _ hw => forward_pos hw))
  let edges (i : ℕ) : Finset (Sym2 (Fin n)) :=
    (layer i).biUnion (fun w => (forward w).image (fun z => s(w, z)))
  have edge_zero : (edges 0).card ≤ budget :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun _ _ => Finset.card_image_le)).trans root_sum)
  have edge_pos (i : ℕ) : (edges (i + 1)).card ≤ (layer (i + 1)).card * 2 :=
    card_biUnion_bound _ _ _ (fun _ hw => Finset.card_image_le.trans (forward_pos hw))
  have near {w z : Fin n} (hwz : G.Adj w z) : δ w < 4 ∨ δ z < 4 := by
    by_contra! h
    apply hfar
    refine ⟨u, v, w, z, huv, hwz, ?_⟩
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rw [G.edist_comm]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact h.1.trans (min_le_left _ _)
    · exact h.2.trans (min_le_left _ _)
    · exact h.1.trans (min_le_right _ _)
    · exact h.2.trans (min_le_right _ _)
  have cover_near {w z : Fin n} (hwz : G.Adj w z) (hle : δ w ≤ δ z)
      (hnear : δ w < 4) (hne : s(w, z) ≠ root) :
      s(w, z) ∈ edges 0 ∪ edges 1 ∪ edges 2 ∪ edges 3 := by
    have htop : δ w ≠ ⊤ := ne_top_of_lt hnear
    let i := (δ w).toNat
    have hi : (i : ℕ∞) = δ w := ENat.natCast_toNat htop
    have hi4 : i < 4 := ENat.natCast_lt_natCast.mp (hi ▸ hnear)
    have hm : s(w, z) ∈ edges i := by
      refine Finset.mem_biUnion.mpr ⟨w, mem_layer.mpr hi.symm, Finset.mem_image.mpr ?_⟩
      exact ⟨z, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ z).mpr hwz, hle, hne⟩, rfl⟩
    interval_cases i <;> simp_all
  -- An edge with equally distant endpoints may be counted twice in the upper bound.
  have cover : G.edgeFinset ⊆ insert root (edges 0 ∪ edges 1 ∪ edges 2 ∪ edges 3) := by
    intro e
    induction e using Sym2.ind with
    | _ w z =>
      intro he
      have hwz : G.Adj w z := SimpleGraph.mem_edgeFinset.mp he
      by_cases hroot : s(w, z) = root
      · exact Finset.mem_insert.mpr (Or.inl hroot)
      apply Finset.mem_insert.mpr
      right
      rcases le_total (δ w) (δ z) with hle | hle
      · exact cover_near hwz hle ((near hwz).elim id (hle.trans_lt ·)) hroot
      · rw [Sym2.eq_swap]
        exact cover_near hwz.symm hle ((near hwz).elim (hle.trans_lt ·) id)
          (by simpa only [← Sym2.eq_swap (a := w) (b := z)] using hroot)
  have hcard := Finset.card_le_card cover
  have hinsert := Finset.card_insert_le root (edges 0 ∪ edges 1 ∪ edges 2 ∪ edges 3)
  have hunion₁ := Finset.card_union_le (edges 0) (edges 1)
  have hunion₂ := Finset.card_union_le (edges 0 ∪ edges 1) (edges 2)
  have hunion₃ := Finset.card_union_le (edges 0 ∪ edges 1 ∪ edges 2) (edges 3)
  have h₂ := layer_next 0
  have h₃ := layer_next 1
  have he₁ := edge_pos 0
  have he₂ := edge_pos 1
  have he₃ := edge_pos 2
  norm_num at h₂ h₃ he₁ he₂ he₃
  change G.edgeFinset.card ≤ 1 + 15 * budget
  omega

/-- An admissible subcubic graph with a degree-one vertex has at most 31 edges. -/
theorem card_edges_le_31_of_degree_one
    (hmax : ∀ w, G.degree w ≤ 3) (hfar : ¬ HasFarEdges G 4)
    (h : ∃ u, G.degree u = 1) : G.edgeFinset.card ≤ 31 := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, huv⟩ := (G.degree_pos_iff_exists_adj u).mp (by omega)
  have hb := edge_bound_from_root huv hmax hfar
  have hv := hmax v
  omega

/-- An admissible subcubic graph with a degree-two vertex has at most 46 edges. -/
theorem card_edges_le_46_of_degree_two
    (hmax : ∀ w, G.degree w ≤ 3) (hfar : ¬ HasFarEdges G 4)
    (h : ∃ u, G.degree u = 2) : G.edgeFinset.card ≤ 46 := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, huv⟩ := (G.degree_pos_iff_exists_adj u).mp (by omega)
  have hb := edge_bound_from_root huv hmax hfar
  have hv := hmax v
  omega

/-- At 47 or more edges every nonisolated vertex has degree three. -/
theorem degree_eq_three_of_card_edges_ge_47
    (hmax : ∀ w, G.degree w ≤ 3) (hfar : ¬ HasFarEdges G 4)
    (h : 47 ≤ G.edgeFinset.card) : ∀ u, 0 < G.degree u → G.degree u = 3 := by
  intro u hu
  have h₁ : G.degree u ≠ 1 := fun he =>
    (by omega : ¬ G.edgeFinset.card ≤ 31) (card_edges_le_31_of_degree_one hmax hfar ⟨u, he⟩)
  have h₂ : G.degree u ≠ 2 := fun he =>
    (by omega : ¬ G.edgeFinset.card ≤ 46) (card_edges_le_46_of_degree_two hmax hfar ⟨u, he⟩)
  have hd := hmax u
  omega

/-- At 43 or 44 edges a degree-two vertex exists and no vertex has degree one. -/
theorem degree_two_and_no_degree_one_of_card_edges_eq_43_or_44
    (hmax : ∀ w, G.degree w ≤ 3) (hfar : ¬ HasFarEdges G 4)
    (h : G.edgeFinset.card = 43 ∨ G.edgeFinset.card = 44) :
    (∃ u, G.degree u = 2) ∧ ¬ (∃ u, G.degree u = 1) := by
  classical
  have h₁ : ¬ (∃ u, G.degree u = 1) := fun he =>
    (by omega : ¬ G.edgeFinset.card ≤ 31) (card_edges_le_31_of_degree_one hmax hfar he)
  refine ⟨?_, h₁⟩
  by_contra h₂
  have h₃ (u : Fin n) (hu : u ∈ G.support) : G.degree u = 3 := by
    have hp := (G.degree_pos_iff_mem_support u).mpr hu
    have hn₁ : G.degree u ≠ 1 := fun he => h₁ ⟨u, he⟩
    have hn₂ : G.degree u ≠ 2 := fun he => h₂ ⟨u, he⟩
    have hd := hmax u
    omega
  have hsum : 2 * G.edgeFinset.card = G.support.toFinset.card * 3 := by
    rw [← G.sum_degrees_support_eq_twice_card_edges]
    exact Finset.sum_const_nat (fun u hu => h₃ u (Set.mem_toFinset.mp hu))
  have hdvd : 3 ∣ 2 * G.edgeFinset.card :=
    ⟨G.support.toFinset.card, hsum.trans (Nat.mul_comm _ _)⟩
  rcases h with h | h <;> rw [h] at hdvd <;> omega

end Counting
end Erdos934Reduction

#print axioms Erdos934Reduction.card_edges_le_31_of_degree_one
#print axioms Erdos934Reduction.card_edges_le_46_of_degree_two
#print axioms Erdos934Reduction.degree_eq_three_of_card_edges_ge_47
#print axioms Erdos934Reduction.degree_two_and_no_degree_one_of_card_edges_eq_43_or_44
