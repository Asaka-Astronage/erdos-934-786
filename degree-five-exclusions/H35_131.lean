/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib

/-!
# Excluding 131 and 132 edges for the (3,5) problem

The statements in namespace `Erdos934` use the definitions from problem 934 of
Formal Conjectures. Layer counting and the bounds for 133, 134 and at least
136 edges come from `H35_133.lean` and `H35_136.lean`.

For a degree-four root the budget is tight on 53 active vertices.
`missing_direction` and `hit_profile` force every other active vertex to have
degree five. In the remaining 132-edge case, `three_blocks` gives half-sizes
8, 4 and 4. Rerooting in a size-four side gives incompatible bounds on repeated
parents in its second layer. The final upper bound keeps the 135-edge case as
an explicit hypothesis.
-/

namespace Erdos934

/-- The graph `G` has two edges at distance at least `t`: there are edges `uv` and `wx` of `G`
such that every vertex of `{u, v}` is at graph distance at least `t` from every vertex of
`{w, x}`, i.e. the shortest path between the two edges has length at least `t`. We use the
extended distance `SimpleGraph.edist`, so vertices in different components are at distance `⊤`.
For `1 ≤ t` the two edges are automatically distinct (indeed vertex-disjoint): `t = 1` means
vertex-disjoint edges and `t = 2` means an induced `2K₂`. Only `1 ≤ t` is intended. -/
def HasFarEdges {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧
    ∀ a ∈ ({u, v} : Set V), ∀ b ∈ ({w, x} : Set V), (t : ℕ∞) ≤ G.edist a b

/-- `h t d` is $h_t(d)$: the least `m` such that every graph with at least `m` edges and maximum
degree at most `d` contains two edges at distance at least `t`. As in [CCJK22] and [KMP26],
"at least `m` edges" is used, so `h t d - 1` is the largest number of edges of a graph with
maximum degree at most `d` in which any two edges are at distance less than `t`, i.e. whose line
graph has diameter at most `t`. Graphs on `Fin n` for arbitrary `n` cover all finite graphs. The
set is nonempty (for example `3 * d ^ t / 2 + 1` belongs to it by [CCJK22, Theorem 6]), so
`sInf` is a genuine minimum. -/
noncomputable def h (t d : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t}

end Erdos934

namespace H35

open Finset SimpleGraph
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma near {a b : V} (h : G.edist a b < 3) :
    a = b ∨ G.Adj a b ∨ ∃ w, G.Adj a w ∧ G.Adj w b := by
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top (h.trans_le le_top).ne
  have hl : (p.length : ℕ∞) < (↑(3 : ℕ) : ℕ∞) := hp ▸ h
  have hn : p.length < 3 := by exact_mod_cast hl
  cases p with
  | nil => exact Or.inl rfl
  | cons ha p =>
    cases p with
    | nil => exact Or.inr (Or.inl ha)
    | cons hb p =>
      cases p with
      | nil => exact Or.inr (Or.inr ⟨_, ha, hb⟩)
      | cons hc p => simp [Walk.length_cons] at hn; omega

omit [Fintype V] [DecidableRel G.Adj] in
private lemma close_edges (hf : ¬ Erdos934.HasFarEdges G 3)
    {u v x y : V} (huv : G.Adj u v) (hxy : G.Adj x y) :
    ∃ a ∈ ({u,v} : Finset V), ∃ b ∈ ({x,y} : Finset V), G.edist a b < 3 := by
  classical
  by_contra! h
  apply hf
  exact ⟨u,v,x,y,huv,hxy, by simpa using h⟩

private def next (e : V × V) : Finset (V × V) :=
  ((G.neighborFinset e.2).erase e.1).image (fun z => (e.2,z))

private lemma mem_next {a b c d : V} :
    (c,d) ∈ next G (a,b) ↔ c = b ∧ G.Adj b d ∧ d ≠ a := by
  simp [next, and_comm, eq_comm]

private lemma next_card {a b : V} (h : G.Adj a b) :
    (next G (a,b)).card = G.degree b - 1 := by
  rw [next, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    card_erase_of_mem (by simpa using h.symm), card_neighborFinset_eq_degree]

private lemma cover_card {α β : Type*} [DecidableEq β] (S : Finset α)
    (F : α → Finset β) (k : ℕ) (h : ∀ x ∈ S, (F x).card ≤ k) :
    (S.biUnion F).card ≤ S.card * k := by
  calc
    _ ≤ ∑ x ∈ S, (F x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ S, k := sum_le_sum h
    _ = _ := by simp

private lemma root_bound (hf : ¬ Erdos934.HasFarEdges G 3) {u v : V}
    (huv : G.Adj u v) (q : ℕ) (hd : ∀ x, G.degree x ≤ q + 1) :
    G.edgeFinset.card ≤ 1 + (G.degree u - 1 + (G.degree v - 1)) * (1 + q + q^2) := by
  classical
  let T := next G (u,v) ∪ next G (v,u)
  let W := T.biUnion (next G)
  let Z := W.biUnion (next G)
  let s := G.degree u - 1 + (G.degree v - 1)
  have ht : T.card ≤ s := (card_union_le _ _).trans_eq (by simp [s, next_card G huv, next_card G huv.symm, Nat.add_comm])
  have ha (e : V × V) (f : V × V) (h : f ∈ next G e) : G.Adj f.1 f.2 := by
    rcases e with ⟨a,b⟩
    rcases f with ⟨c,d⟩
    obtain ⟨rfl, he, _⟩ := (mem_next G).mp h
    exact he
  have htAdj (e) (he : e ∈ T) : G.Adj e.1 e.2 :=
    (mem_union.mp he).elim (ha _ e) (ha _ e)
  have hwAdj (e) (he : e ∈ W) : G.Adj e.1 e.2 := by
    obtain ⟨f, _, hf⟩ := mem_biUnion.mp he
    exact ha f e hf
  have hn (e : V × V) (he : G.Adj e.1 e.2) : (next G e).card ≤ q := by
    rcases e with ⟨a,b⟩
    have := hd b
    change (next G (a,b)).card ≤ q
    rw [next_card G he]
    change G.degree b - 1 ≤ q
    omega
  have hw : W.card ≤ s*q := (cover_card T _ q (fun e he => hn e (htAdj e he))).trans
    (Nat.mul_le_mul_right q ht)
  have hz : Z.card ≤ s*q*q := (cover_card W _ q (fun e he => hn e (hwAdj e he))).trans
    (Nat.mul_le_mul_right q hw)
  let edge : V × V → Sym2 V := fun e => s(e.1,e.2)
  let S := insert s(u,v) ((T.image edge ∪ W.image edge) ∪ Z.image edge)
  have walkCover (a b c d : V) (hr : a = u ∧ b = v ∨ a = v ∧ b = u)
      (hab : G.Adj a b) (hcd : G.Adj c d)
      (hnear : b = c ∨ G.Adj b c ∨ ∃ w, G.Adj b w ∧ G.Adj w c) :
      s(c,d) ∈ S := by
    have root : s(a,b) = s(u,v) := by
      rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact Sym2.eq_swap
    have first (z) (hbz : G.Adj b z) (hne : z ≠ a) : (b,z) ∈ T := by
      have hstep : (b,z) ∈ next G (a,b) := (mem_next G).mpr ⟨rfl,hbz,hne⟩
      rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact mem_union_left _ hstep
      · exact mem_union_right _ hstep
    have putT (c d) (h : (c,d) ∈ T) : s(c,d) ∈ S :=
      mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image_of_mem edge h)))
    have putW (c d) (h : (c,d) ∈ W) : s(c,d) ∈ S :=
      mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_image_of_mem edge h)))
    have putZ (c d) (h : (c,d) ∈ Z) : s(c,d) ∈ S :=
      mem_insert_of_mem (mem_union_right _ (mem_image_of_mem edge h))
    have atEnd (d) (hbd : G.Adj b d) : s(b,d) ∈ S := by
      by_cases hd : d = a
      · subst d
        rw [Sym2.eq_swap, root]
        exact mem_insert_self _ _
      · exact putT _ _ (first _ hbd hd)
    have atOther (d) (had : G.Adj a d) : s(a,d) ∈ S := by
      by_cases hd : d = b
      · subst d
        rw [root]
        exact mem_insert_self _ _
      · apply putT
        have hstep : (a,d) ∈ next G (b,a) := (mem_next G).mpr ⟨rfl,had,hd⟩
        rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact mem_union_right _ hstep
        · exact mem_union_left _ hstep
    have oneStep (c d) (hbc : G.Adj b c) (hcd : G.Adj c d) : s(c,d) ∈ S := by
      by_cases hc : c = a
      · subst c
        exact atOther _ hcd
      by_cases hd : d = b
      · subst d
        rw [Sym2.eq_swap]
        exact atEnd _ hbc
      exact putW _ _ (mem_biUnion.mpr ⟨(b,c), first _ hbc hc,
        (mem_next G).mpr ⟨rfl,hcd,hd⟩⟩)
    rcases hnear with rfl | hbc | ⟨w,hbw,hwc⟩
    · exact atEnd _ hcd
    · exact oneStep _ _ hbc hcd
    by_cases hc : c = b
    · subst c
      exact atEnd _ hcd
    by_cases hw : w = a
    · subst w
      -- The first step follows the root edge, so start at its other endpoint.
      by_cases hc' : c = a
      · subst c
        exact atOther _ hcd
      by_cases hd : d = a
      · subst d
        rw [Sym2.eq_swap]
        exact atOther _ hwc
      have hstep : (a,c) ∈ next G (b,a) := (mem_next G).mpr ⟨rfl,hwc,hc⟩
      have ht' : (a,c) ∈ T := by
        rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact mem_union_right _ hstep
        · exact mem_union_left _ hstep
      exact putW _ _ (mem_biUnion.mpr ⟨(a,c), ht', (mem_next G).mpr ⟨rfl,hcd,hd⟩⟩)
    have hW : (w,c) ∈ W := mem_biUnion.mpr ⟨(b,w), first _ hbw hw,
      (mem_next G).mpr ⟨rfl,hwc,hc⟩⟩
    by_cases hd : d = w
    · subst d
      rw [Sym2.eq_swap]
      exact putW _ _ hW
    exact putZ _ _ (mem_biUnion.mpr ⟨(w,c), hW, (mem_next G).mpr ⟨rfl,hcd,hd⟩⟩)
  have hc : G.edgeFinset ⊆ S := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      have hxy : G.Adj x y := by simpa using he
      obtain ⟨a, ha, b, hb, hn⟩ := close_edges G hf huv hxy
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> subst a <;> subst b
      · exact walkCover v u x y (Or.inr ⟨rfl,rfl⟩) huv.symm hxy (near G hn)
      · rw [Sym2.eq_swap]
        exact walkCover v u y x (Or.inr ⟨rfl,rfl⟩) huv.symm hxy.symm (near G hn)
      · exact walkCover u v x y (Or.inl ⟨rfl,rfl⟩) huv hxy (near G hn)
      · rw [Sym2.eq_swap]
        exact walkCover u v y x (Or.inl ⟨rfl,rfl⟩) huv hxy.symm (near G hn)
  calc
    _ ≤ S.card := card_le_card hc
    _ ≤ 1 + ((T.image edge).card + (W.image edge).card + (Z.image edge).card) := by
      have h₁ := card_insert_le s(u,v) ((T.image edge ∪ W.image edge) ∪ Z.image edge)
      have h₂ := card_union_le (T.image edge ∪ W.image edge) (Z.image edge)
      have h₃ := card_union_le (T.image edge) (W.image edge)
      change (insert s(u,v) ((T.image edge ∪ W.image edge) ∪ Z.image edge)).card ≤ _
      omega
    _ ≤ _ := by
      have h₁ := (card_image_le (f := edge) (s := T)).trans ht
      have h₂ := (card_image_le (f := edge) (s := W)).trans hw
      have h₃ := (card_image_le (f := edge) (s := Z)).trans hz
      change _ ≤ 1 + s * (1 + q + q^2)
      rw [Nat.mul_add, Nat.mul_add, pow_two, ← Nat.mul_assoc]
      omega


private def nbr (S : Finset V) (x : V) : Finset V :=
  S.filter (G.Adj x)

omit [Fintype V] [DecidableEq V] in
private lemma mem_nbr {S : Finset V} {x y : V} :
    y ∈ nbr G S x ↔ y ∈ S ∧ G.Adj x y := mem_filter

omit [DecidableEq V] in
private lemma nbr_subset {S : Finset V} {x : V} :
    nbr G S x ⊆ G.neighborFinset x := by
  intro y hy
  simpa using ((mem_nbr G).mp hy).2

omit [Fintype V] [DecidableEq V] in
private lemma nbr_sum_swap (S T : Finset V) (f g : V → ℕ) :
    (∑ x ∈ S, ∑ y ∈ nbr G T x, f x * g y) =
    ∑ y ∈ T, ∑ x ∈ nbr G S y, f x * g y := by
  simp only [nbr, sum_filter]
  rw [sum_comm]
  simp only [G.adj_comm]

omit [Fintype V] [DecidableEq V] in
private lemma weighted_swap (S T : Finset V) (g : V → ℕ) :
    (∑ x ∈ S, ∑ y ∈ nbr G T x, g y) =
    ∑ y ∈ T, (nbr G S y).card * g y := by
  simpa using nbr_sum_swap G S T (fun _ => 1) g

omit [Fintype V] [DecidableEq V] in
private lemma cross_swap (S T : Finset V) :
    (∑ x ∈ S, (nbr G T x).card) = ∑ y ∈ T, (nbr G S y).card := by
  simpa using weighted_swap G S T (fun _ => 1)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma adj_of_near {x y : V} (h : G.Adj x y) : G.edist x y < 3 := by
  rw [edist_eq_one_iff_adj.mpr h]
  decide

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma two_of_near {x w y : V} (h : G.Adj x w) (h' : G.Adj w y) :
    G.edist x y < 3 := by
  have hh : G.edist x y ≤ G.edist x w + G.edist w y := SimpleGraph.edist_triangle
  rw [edist_eq_one_iff_adj.mpr h, edist_eq_one_iff_adj.mpr h'] at hh
  exact hh.trans_lt (by decide)

-- All vertex counts and deficits use the positive-degree support.
private def active : Finset V := univ.filter (fun v => 0 < G.degree v)

omit [DecidableEq V] in
private lemma active_mem {v : V} : v ∈ active G ↔ 0 < G.degree v := by
  simp [active]

omit [DecidableEq V] in
private lemma adj_active {x y : V} (h : G.Adj x y) : x ∈ active G := by
  apply (active_mem G).mpr
  exact card_pos.mpr ⟨y, by simpa using h⟩

omit [DecidableEq V] in
private lemma active_sum :
    (∑ x ∈ active G, G.degree x) = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  exact sum_subset (subset_univ _) (by simp [active])

private def firstLayer (u : V) : Finset V := G.neighborFinset u

private def secondLayer (u : V) : Finset V :=
  (active G).filter (fun x => x ≠ u ∧ ¬ G.Adj u x ∧ ∃ w, G.Adj u w ∧ G.Adj w x)

private def outer (u : V) : Finset V :=
  (active G).filter (fun x => 3 ≤ G.edist u x)

omit [DecidableEq V] in
private lemma outer_spec {u x : V} (hx : x ∈ outer G u) :
    x ≠ u ∧ ¬ G.Adj u x ∧ ∀ w, G.Adj u w → ¬ G.Adj w x := by
  have hh := (mem_filter.mp hx).2
  refine ⟨?_, fun h => (not_lt_of_ge hh) (adj_of_near G h),
    fun w h h' => (not_lt_of_ge hh) (two_of_near G h h')⟩
  intro h
  subst x
  simp at hh

private lemma layers_cover {u : V} (hu : u ∈ active G) :
    active G = insert u ((firstLayer G u ∪ secondLayer G u) ∪ outer G u) := by
  ext x
  simp only [mem_insert, mem_union, firstLayer, mem_neighborFinset, secondLayer, outer, mem_filter]
  constructor
  · intro hx
    by_cases h : G.edist u x < 3
    · rcases near G h with rfl | ha | hw
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl ha))
      · by_cases he : x = u
        · exact Or.inl he
        by_cases ha : G.Adj u x
        · exact Or.inr (Or.inl (Or.inl ha))
        exact Or.inr (Or.inl (Or.inr ⟨hx,he,ha,hw⟩))
    · exact Or.inr (Or.inr ⟨hx,le_of_not_gt h⟩)
  · rintro (rfl | (ha | hb) | hc)
    · exact hu
    · exact adj_active G ha.symm
    · exact hb.1
    · exact hc.1

private lemma second_count {u : V} (hd : ∀ v, G.degree v ≤ 5) :
    (∑ w ∈ secondLayer G u, (nbr G (firstLayer G u) w).card) ≤
      (firstLayer G u).card * 4 := by
  rw [cross_swap G]
  calc
    _ ≤ ∑ _v ∈ firstLayer G u, 4 := by
      apply sum_le_sum
      intro v hv
      have huv : G.Adj u v := by simpa [firstLayer] using hv
      have hsub : nbr G (secondLayer G u) v ⊆ (G.neighborFinset v).erase u := by
        intro x hx
        obtain ⟨hx, hvx⟩ := (mem_nbr G).mp hx
        exact mem_erase.mpr ⟨(mem_filter.mp hx).2.1, by simpa using hvx⟩
      have hcard := card_le_card hsub
      rw [card_erase_of_mem (by simpa using huv.symm), card_neighborFinset_eq_degree] at hcard
      have := hd v
      omega
    _ = _ := by simp

private lemma second_parent {u w : V} (hw : w ∈ secondLayer G u) :
    1 ≤ (nbr G (firstLayer G u) w).card := by
  obtain ⟨v, huv, hvw⟩ := (mem_filter.mp hw).2.2.2
  exact card_pos.mpr ⟨v, (mem_nbr G).mpr ⟨by simpa [firstLayer] using huv, hvw.symm⟩⟩

private lemma outer_neighbor {u x y : V} (hx : x ∈ outer G u) (hxy : G.Adj x y) :
    y ∈ secondLayer G u ∨ y ∈ outer G u := by
  by_cases hh : G.edist u y < 3
  · left
    apply mem_filter.mpr
    refine ⟨adj_active G hxy.symm, ?_, ?_, ?_⟩
    · intro he
      subst y
      exact (outer_spec G hx).2.1 hxy.symm
    · intro h
      exact (outer_spec G hx).2.2 y h hxy.symm
    · rcases near G hh with rfl | ha | hw
      · exact ((outer_spec G hx).2.1 hxy.symm).elim
      · exact ((outer_spec G hx).2.2 _ ha hxy.symm).elim
      · exact hw
  · exact Or.inr (mem_filter.mpr ⟨adj_active G hxy.symm, le_of_not_gt hh⟩)

private lemma outer_second_disjoint (u : V) : Disjoint (secondLayer G u) (outer G u) := by
  apply Finset.disjoint_left.mpr
  intro x hb hx
  obtain ⟨v,huv,hvx⟩ := (mem_filter.mp hb).2.2.2
  exact (outer_spec G hx).2.2 v huv hvx

private lemma outer_degree {u x : V} (hx : x ∈ outer G u) :
    (nbr G (secondLayer G u) x).card + (nbr G (outer G u) x).card = G.degree x := by
  have hdis : Disjoint (nbr G (secondLayer G u) x) (nbr G (outer G u) x) :=
    (outer_second_disjoint G u).mono (filter_subset _ _) (filter_subset _ _)
  rw [← card_union_of_disjoint hdis, ← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp only [mem_union, mem_nbr, mem_neighborFinset]
  constructor
  · rintro (⟨_,h⟩ | ⟨_,h⟩) <;> exact h
  · intro hy
    exact (outer_neighbor G hx hy).elim (fun hb => Or.inl ⟨hb,hy⟩) (fun hc => Or.inr ⟨hc,hy⟩)

private lemma second_degree_full {u x : V} :
    (nbr G (firstLayer G u) x).card + (nbr G (outer G u) x).card +
      (nbr G (secondLayer G u) x).card ≤ G.degree x := by
  have hdis : Disjoint (nbr G (firstLayer G u) x) (nbr G (outer G u) x) := by
    apply Finset.disjoint_left.mpr
    intro y ha hu
    exact (outer_spec G ((mem_nbr G).mp hu).1).2.1
      (by simpa [firstLayer] using ((mem_nbr G).mp ha).1)
  have hdis' : Disjoint (nbr G (firstLayer G u) x ∪ nbr G (outer G u) x)
      (nbr G (secondLayer G u) x) := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    rcases mem_union.mp hy with hy | hy
    · exact (mem_filter.mp ((mem_nbr G).mp hz).1).2.2.1
        (by simpa [firstLayer] using ((mem_nbr G).mp hy).1)
    · exact (Finset.disjoint_left.mp (outer_second_disjoint G u)) ((mem_nbr G).mp hz).1
        ((mem_nbr G).mp hy).1
  rw [← card_union_of_disjoint hdis, ← card_union_of_disjoint hdis',
    ← card_neighborFinset_eq_degree]
  exact card_le_card (union_subset (union_subset (nbr_subset G) (nbr_subset G)) (nbr_subset G))

private lemma second_degree {u x : V} :
    (nbr G (firstLayer G u) x).card + (nbr G (outer G u) x).card ≤ G.degree x :=
  (Nat.le_add_right _ _).trans (second_degree_full G)

private def directions (u z : V) : Finset V :=
  (nbr G (secondLayer G u) z).biUnion (nbr G (firstLayer G u))

private lemma directions_cover (hf : ¬ Erdos934.HasFarEdges G 3) {u x y : V}
    (hx : x ∈ outer G u) (hy : y ∈ outer G u) (hxy : G.Adj x y) :
    directions G u x ∪ directions G u y = firstLayer G u := by
  let A := firstLayer G u
  let B := secondLayer G u
  let F := directions G u
  have path {v z : V} (huv : G.Adj u v) (hz : z ∈ outer G u)
      (hn : G.edist v z < 3) : v ∈ F z := by
    rcases near G hn with he | ha | ⟨w,hvw,hwz⟩
    · subst z
      exact ((outer_spec G hz).2.1 huv).elim
    · exact ((outer_spec G hz).2.2 v huv ha).elim
    · have hw : w ∈ B := by
        apply mem_filter.mpr
        refine ⟨adj_active G hwz, ?_, ?_, ⟨v,huv,hvw⟩⟩
        · intro he
          subst w
          exact (outer_spec G hz).2.1 hwz
        · intro huw
          exact (outer_spec G hz).2.2 w huw hwz
      exact mem_biUnion.mpr ⟨w, (mem_nbr G).mpr ⟨hw,hwz.symm⟩,
        (mem_nbr G).mpr ⟨by simpa [A, firstLayer] using huv, hvw.symm⟩⟩
  have hsub : A ⊆ F x ∪ F y := by
    intro v hv
    have huv : G.Adj u v := by simpa [A, firstLayer] using hv
    obtain ⟨a,ha,b,hb,hn⟩ := close_edges G hf huv hxy
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> subst a <;> subst b
    · exact ((not_lt_of_ge (mem_filter.mp hx).2) hn).elim
    · exact ((not_lt_of_ge (mem_filter.mp hy).2) hn).elim
    · exact mem_union_left _ (path huv hx hn)
    · exact mem_union_right _ (path huv hy hn)
  have hs (z : V) : F z ⊆ A := fun v hv =>
    ((mem_nbr G).mp (mem_biUnion.mp hv).choose_spec.2).1
  exact Subset.antisymm (union_subset (hs x) (hs y)) hsub

private lemma outer_edge_paths (hf : ¬ Erdos934.HasFarEdges G 3) {u x y : V}
    (hx : x ∈ outer G u) (hy : y ∈ outer G u) (hxy : G.Adj x y) :
    (firstLayer G u).card ≤
      (∑ w ∈ nbr G (secondLayer G u) x, (nbr G (firstLayer G u) w).card) +
      (∑ w ∈ nbr G (secondLayer G u) y, (nbr G (firstLayer G u) w).card) := by
  calc
    _ = (directions G u x ∪ directions G u y).card := congrArg Finset.card
      (directions_cover G hf hx hy hxy).symm
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le)

private def deficit (S : Finset V) : ℕ := ∑ x ∈ S, (5 - G.degree x)

omit [DecidableEq V] in
private lemma degree_deficit_sum (hd : ∀ v, G.degree v ≤ 5) (S : Finset V) :
    (∑ x ∈ S, G.degree x) + deficit G S = 5 * S.card := by
  rw [deficit, ← sum_add_distrib]
  calc
    _ = ∑ _x ∈ S, 5 := sum_congr rfl (fun x _ => by have := hd x; omega)
    _ = _ := by simp [Nat.mul_comm]

private lemma degree_product {d a b : ℕ} (hd₁ : 3 ≤ d) (hd₂ : d ≤ 5)
    (hab : a + b = d) : a * b + 2 * (5 - d) ≤ 6 := by
  have ha : a ≤ 5 := by omega
  interval_cases d <;> interval_cases a <;> simp_all <;> omega

-- The number of ordered adjacent pairs from S to T.
private def cross (S T : Finset V) : ℕ :=
  ∑ x ∈ S, (nbr G T x).card

private lemma second_card_le_cross (u : V) :
    (secondLayer G u).card ≤ cross G (secondLayer G u) (firstLayer G u) := by
  unfold cross
  rw [card_eq_sum_ones]
  exact sum_le_sum (fun _ hw => second_parent G hw)

-- A multiple parent costs at most three per outer incidence when r = 2.
-- For r ≥ 3 there are at most two such incidences, so the coarser cost suffices.
def parentCost (r : ℕ) := if r ≤ 2 then 3 * (r - 1) else 4 * (r - 1)

-- Retain one unit of strictness when a degree-four or degree-five outer vertex
-- has fewer than two second-layer neighbors and no repeated-parent contribution.
def shortfall (u x : V) : ℕ :=
  if 4 ≤ G.degree x ∧ (nbr G (secondLayer G u) x).card < 2 ∧
      (∑ w ∈ nbr G (secondLayer G u) x, ((nbr G (firstLayer G u) w).card - 1)) = 0
    then 1 else 0

lemma refined_budget (hf : ¬ Erdos934.HasFarEdges G 3) {u : V} {k : ℕ}
    (hu : G.degree u = k) (hd : ∀ v, G.degree v ≤ 5)
    (hmin : ∀ v ∈ active G, 3 ≤ G.degree v) :
    let B := secondLayer G u
    let U := outer G u
    let C := cross G B (firstLayer G u)
    k * (5 * U.card) + k * (C + cross G B B + deficit G B) +
        4 * deficit G U + 18 * B.card + 2 * (∑ x ∈ U, shortfall G u x) ≤
      12 * U.card + 18 * C + k * (5 * B.card) + k * deficit G U := by
  let A := firstLayer G u
  let B := secondLayer G u
  let U := outer G u
  let r := fun w => (nbr G A w).card
  -- a counts the second-layer neighbors, and P counts edges between B and U.
  let a := fun x => (nbr G B x).card
  let b := fun x => (nbr G U x).card
  let C := cross G B A
  let excess := ∑ w ∈ B, (r w - 1)
  let P := ∑ x ∈ U, a x
  let Qx := fun x => ∑ w ∈ nbr G B x, (r w - 1)
  let cost := fun x => ∑ w ∈ nbr G B x, parentCost (r w)
  let Q := ∑ x ∈ U, cost x
  -- L counts the oriented edges internal to U.
  let L := ∑ x ∈ U, b x
  let D := deficit G U
  have hA : A.card = k := hu
  have hCB : excess + B.card = C := by
    dsimp only [excess, C, cross]
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl (fun w hw => Nat.sub_add_cancel (second_parent G hw))
  have hP : P + C + cross G B B + deficit G B ≤ 5 * B.card := by
    dsimp only [P, C, a, cross]
    rw [cross_swap G U B, ← sum_add_distrib, ← sum_add_distrib]
    calc
      _ ≤ (∑ w ∈ B, G.degree w) + deficit G B := by
        apply Nat.add_le_add_right
        apply sum_le_sum
        intro w _
        have hw := second_degree_full G (u := u) (x := w)
        change (nbr G A w).card + (nbr G U w).card + (nbr G B w).card ≤ G.degree w at hw
        omega
      _ = _ := degree_deficit_sum G hd B
  have hQ : Q ≤ 9 * excess := by
    dsimp only [Q, cost, excess]
    rw [weighted_swap G, mul_sum]
    apply sum_le_sum
    intro w hw
    have hh : r w + (nbr G U w).card ≤ 5 :=
      (second_degree G (u := u) (x := w)).trans (hd w)
    have hr := second_parent G hw
    change 1 ≤ r w at hr
    have hr5 : r w ≤ 5 := by omega
    interval_cases he : r w <;> simp_all [parentCost] <;> omega
  have hL : P + L + D = 5 * U.card := by
    dsimp only [P, L]
    rw [← sum_add_distrib]
    have he : (∑ x ∈ U, (a x + b x)) = ∑ x ∈ U, G.degree x :=
      sum_congr rfl (fun x hx => outer_degree G hx)
    rw [he]
    exact degree_deficit_sum G hd U
  let paths := fun x => ∑ w ∈ nbr G B x, r w
  have hp (x : V) : paths x = a x + Qx x := by
    dsimp only [paths, a, Qx]
    rw [card_eq_sum_ones, ← sum_add_distrib]
    apply sum_congr rfl
    intro w hw
    have : 1 ≤ r w := second_parent G ((mem_nbr G).mp hw).1
    omega
  have hcover : k * L ≤ 2 * (∑ x ∈ U, paths x * b x) := by
    calc
      k * L = ∑ x ∈ U, ∑ _y ∈ nbr G U x, k := by
        dsimp only [L]
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        simp [b, Nat.mul_comm k]
      _ ≤ ∑ x ∈ U, ∑ y ∈ nbr G U x, (paths x + paths y) := by
        apply sum_le_sum
        intro x hx
        apply sum_le_sum
        intro y hy
        have hh : A.card ≤ paths x + paths y :=
          outer_edge_paths G hf hx ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy).2
        simpa only [hA] using hh
      _ = 2 * (∑ x ∈ U, paths x * b x) := by
        simp only [sum_add_distrib]
        rw [weighted_swap G U U]
        simp only [sum_const, Nat.nsmul_eq_mul]
        change (∑ x ∈ U, b x * paths x) + (∑ x ∈ U, b x * paths x) = _
        simp_rw [Nat.mul_comm (b _) (paths _)]
        rw [two_mul]
  have hterm (x : V) (hx : x ∈ U) :
      paths x * b x + 2 * (5 - G.degree x) + shortfall G u x ≤ 6 + cost x := by
    have hab : a x + b x = G.degree x := outer_degree G hx
    have h3 := hmin x (mem_filter.mp hx).1
    have h5 := hd x
    have hprod := degree_product h3 h5 hab
    change _ + (if 4 ≤ G.degree x ∧ a x < 2 ∧ Qx x = 0 then 1 else 0) ≤ _
    rw [hp, Nat.add_mul]
    by_cases ha : a x < 2
    · by_cases he : a x = 0
      · have hn : nbr G B x = ∅ := card_eq_zero.mp he
        simp [he, Qx, cost, hn]
        split <;> omega
      · have h1 : a x = 1 := by omega
        obtain ⟨w, hw⟩ := card_eq_one.mp h1
        have heq : Qx x = r w - 1 := by simp [Qx, hw]
        have hcost : cost x = parentCost (r w) := by simp [cost, hw]
        have hwB : w ∈ B := ((mem_nbr G).mp (hw ▸ mem_singleton_self w)).1
        have hr : 1 ≤ r w := second_parent G hwB
        have hr5 : r w ≤ 5 := (Nat.le_add_right _ _).trans ((second_degree G).trans (hd w))
        rw [heq, hcost, h1]
        have hdich : (G.degree x = 3 ∧ b x = 2) ∨ (G.degree x = 4 ∧ b x = 3) ∨
            (G.degree x = 5 ∧ b x = 4) := by omega
        rcases hdich with ⟨hx3,hb2⟩ | ⟨hx4,hb3⟩ | ⟨hx5,hb4⟩ <;>
          interval_cases he' : r w <;> simp_all only [parentCost] <;> decide
    · have hcost : 3 * Qx x ≤ cost x := by
        dsimp only [Qx, cost]
        rw [mul_sum]
        apply sum_le_sum
        intro w _
        unfold parentCost
        split <;> omega
      have hmul := Nat.mul_le_mul_left (Qx x) (show b x ≤ 3 by omega)
      simp only [ha, false_and, and_false, ite_false, Nat.add_zero]
      omega
  have hsum : (∑ x ∈ U, paths x * b x) + 2 * D + (∑ x ∈ U, shortfall G u x)
      ≤ 6 * U.card + Q := by
    dsimp only [D, deficit, Q]
    rw [mul_sum U _ 2, ← sum_add_distrib, ← sum_add_distrib]
    calc
      _ ≤ ∑ x ∈ U, (6 + cost x) := sum_le_sum hterm
      _ = _ := by simp [sum_add_distrib, Nat.mul_comm 6]
  -- The internal incidences cancel using the degree sum on U.
  have htotal := congrArg (fun m : ℕ => k * m) hL
  have hcapacity := Nat.mul_le_mul_left k hP
  change k * (5 * U.card) + k * (C + cross G B B + deficit G B) +
      4 * D + 18 * B.card + 2 * (∑ x ∈ U, shortfall G u x) ≤ 12 * U.card + 18 * C + k * (5 * B.card) + k * D
  simp only [Nat.mul_add] at htotal hcapacity ⊢
  omega


private lemma outer_budget (hf : ¬ Erdos934.HasFarEdges G 3) {u : V} {k : ℕ}
    (hu : G.degree u = k) (hd : ∀ v, G.degree v ≤ 5)
    (hmin : ∀ v ∈ active G, 3 ≤ G.degree v) :
    let B := secondLayer G u
    let U := outer G u
    let C := cross G B (firstLayer G u)
    k * (5 * U.card) + k * (C + cross G B B + deficit G B) +
        4 * deficit G U + 24 * B.card ≤
      12 * U.card + 24 * C + k * (5 * B.card) + k * deficit G U := by
  have h := refined_budget G hf hu hd hmin
  have hB := second_card_le_cross G u
  dsimp only at h ⊢
  omega

private lemma outer_bound (hf : ¬ Erdos934.HasFarEdges G 3) {u : V}
    (hu : G.degree u = 5) (hd : ∀ v, G.degree v ≤ 5)
    (hmin : ∀ v ∈ active G, 3 ≤ G.degree v) :
    let A := firstLayer G u
    let B := secondLayer G u
    let C := cross G B A
    13 * (outer G u).card + C + 5 * cross G B B ≤
      20 * C + B.card + deficit G (outer G u) := by
  have hb := outer_budget G hf hu hd hmin
  dsimp only at hb ⊢
  omega

private lemma min_degree_of_large (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) {k : ℕ}
    (hm : 1 + (k + 4) * 21 < G.edgeFinset.card) :
    ∀ x ∈ active G, k + 1 < G.degree x := by
  intro x hx
  have hx' := (active_mem G).mp hx
  obtain ⟨y,hy⟩ := card_pos.mp hx'
  have hxy : G.Adj x y := by simpa using hy
  have hb := root_bound G hf hxy 4 hd
  have hy' := hd y
  norm_num at hb
  omega

private lemma exists_degree_five (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : 79 < G.edgeFinset.card) :
    ∃ u, G.degree u = 5 := by
  by_contra! he
  have hd' (v : V) : G.degree v ≤ 4 := by have := hd v; have := he v; omega
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < G.edgeFinset.card by omega)
  induction e using Sym2.ind with
  | h u v =>
    have huv : G.Adj u v := by simpa using he
    have hb := root_bound G hf huv 3 hd'
    have hu' := hd' u
    have hv' := hd' v
    norm_num at hb
    omega

private lemma count_active {u : V} (hu : u ∈ active G) :
    (active G).card = 1 + (firstLayer G u).card + (secondLayer G u).card + (outer G u).card := by
  let A := firstLayer G u
  let B := secondLayer G u
  let U := outer G u
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun x hx hy =>
    (mem_filter.mp hy).2.2.1 (by simpa [A, firstLayer] using hx)
  have hAU : Disjoint A U := Finset.disjoint_left.mpr fun x hx hy =>
    (outer_spec G hy).2.1 (by simpa [A, firstLayer] using hx)
  have hroot : u ∉ (A ∪ B) ∪ U := by
    simp only [mem_union, not_or]
    exact ⟨⟨by simp [A, firstLayer], fun h => (mem_filter.mp h).2.1 rfl⟩,
      fun h => (outer_spec G h).1 rfl⟩
  rw [layers_cover G hu]
  change (insert u ((A ∪ B) ∪ U)).card = _
  rw [card_insert_of_notMem hroot, card_union_of_disjoint (disjoint_union_left.mpr
    ⟨hAU, outer_second_disjoint G u⟩), card_union_of_disjoint hAB]
  change A.card + B.card + U.card + 1 = 1 + A.card + B.card + U.card
  omega

-- The terms besides 4N are twice the repeated-parent count, four times the
-- number of internal second-layer edges, and twice the second-layer deficit.
private lemma degree_four_loss_budget (hf : ¬ Erdos934.HasFarEdges G 3) {u : V}
    (hu : G.degree u = 4) (hd : ∀ v, G.degree v ≤ 5)
    (hmin : ∀ v ∈ active G, 4 ≤ G.degree v) :
    let B := secondLayer G u
    let C := cross G B (firstLayer G u)
    4 * (active G).card + 2 * (C - B.card) + 2 * cross G B B +
      2 * deficit G B ≤ 212 := by
  have hA : (firstLayer G u).card = 4 := hu
  have hN := count_active G ((active_mem G).mpr (by omega : 0 < G.degree u))
  have hB := second_card_le_cross G u
  have hC : cross G (secondLayer G u) (firstLayer G u) ≤ 16 := by
    exact (second_count G hd).trans_eq (by rw [hA])
  have hb := outer_budget G hf hu hd (fun v hv => (by decide : 3 ≤ 4).trans (hmin v hv))
  dsimp only at hb ⊢
  omega

omit [DecidableEq V] in
private lemma exists_degree_four (hd : ∀ v, G.degree v ≤ 5)
    (hmin : ∀ v ∈ active G, 4 ≤ G.degree v) (hm : G.edgeFinset.card % 5 ≠ 0) :
    ∃ u, G.degree u = 4 := by
  by_contra! h
  have hregular (v : V) (hv : v ∈ active G) : G.degree v = 5 := by
    have := hmin v hv
    have := hd v
    have := h v
    omega
  have hsum : (∑ v ∈ active G, G.degree v) = 5 * (active G).card := by
    calc
      _ = ∑ _v ∈ active G, 5 := sum_congr rfl hregular
      _ = _ := by simp [Nat.mul_comm]
  rw [active_sum G] at hsum
  omega

private lemma edge_count_133_134_impossible (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 133 ∨ G.edgeFinset.card = 134) :
    False := by
  have hmin := min_degree_of_large G hf hd (k := 2) (by rcases hm with h | h <;> omega)
  obtain ⟨u, hu⟩ := exists_degree_four G hd hmin (by rcases hm with h | h <;> omega)
  have hb := degree_four_loss_budget G hf hu hd hmin
  have hsum := degree_deficit_sum G hd (active G)
  rw [active_sum G] at hsum
  dsimp only at hb
  rcases hm with h | h <;> omega

omit [DecidableEq V] in
private lemma deficit_mono {S T : Finset V} (h : S ⊆ T) :
    deficit G S ≤ deficit G T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

lemma tight_at {α : Type*} {S : Finset α} {f g : α → ℕ}
    (hle : ∀ x ∈ S, f x ≤ g x) (he : ∑ x ∈ S, f x = ∑ x ∈ S, g x) :
    ∀ x ∈ S, f x = g x := by
  intro x hx
  by_contra hn
  exact (sum_lt_sum hle ⟨x, hx, lt_of_le_of_ne (hle x hx) hn⟩).ne he

private lemma first_of_full_cross {u : V} (hd : ∀ v, G.degree v ≤ 5)
    (hc : cross G (secondLayer G u) (firstLayer G u) = (firstLayer G u).card * 4) :
    ∀ v ∈ firstLayer G u, (nbr G (secondLayer G u) v).card = 4 ∧
      G.degree v = 5 ∧ G.neighborFinset v = insert u (nbr G (secondLayer G u) v) := by
  let A := firstLayer G u
  let B := secondLayer G u
  change cross G B A = A.card * 4 at hc
  have hcap (v : V) (hv : v ∈ A) :
      insert u (nbr G B v) ⊆ G.neighborFinset v ∧
      (insert u (nbr G B v)).card = (nbr G B v).card + 1 := by
    have huv : G.Adj u v := by simpa [A, firstLayer] using hv
    have hn' : u ∉ nbr G B v := fun h => (mem_filter.mp ((mem_nbr G).mp h).1).2.1 rfl
    exact ⟨insert_subset (by simpa using huv.symm) (nbr_subset G), card_insert_of_notMem hn'⟩
  have hle (v : V) (hv : v ∈ A) : (nbr G B v).card ≤ 4 := by
    have h := card_le_card (hcap v hv).1
    rw [(hcap v hv).2, card_neighborFinset_eq_degree] at h
    have := hd v
    omega
  intro v hv
  have he := tight_at hle (by rw [cross_swap G, ← cross, hc]; simp) v hv
  have h := card_le_card (hcap v hv).1
  rw [(hcap v hv).2, he, card_neighborFinset_eq_degree] at h
  have h5 := le_antisymm (hd v) h
  exact ⟨he, h5, (eq_of_subset_of_card_le (hcap v hv).1
    (by rw [(hcap v hv).2, he, card_neighborFinset_eq_degree, h5])).symm⟩

private lemma first_saturated (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : 136 ≤ G.edgeFinset.card)
    {u : V} (hu : G.degree u = 5) :
    ∀ v ∈ firstLayer G u, (nbr G (secondLayer G u) v).card = 4 ∧
      G.degree v = 5 ∧ G.neighborFinset v = insert u (nbr G (secondLayer G u) v) := by
  let A := firstLayer G u
  let B := secondLayer G u
  let U := outer G u
  have hA : A.card = 5 := hu
  have hN := count_active G ((active_mem G).mpr (by omega : 0 < G.degree u))
  have hmin : ∀ v ∈ active G, 3 ≤ G.degree v :=
    fun x hx => (show 4 ≤ G.degree x from
      min_degree_of_large G hf hd (k := 2) (by omega) x hx).trans' (by decide)
  have hO := outer_bound G hf hu hd hmin
  change 13 * U.card + cross G B A + 5 * cross G B B ≤
    20 * cross G B A + B.card + deficit G U at hO
  change (active G).card = 1 + A.card + B.card + U.card at hN
  have hC : cross G B A ≤ 20 := by
    have h := second_count G (u := u) hd
    change cross G B A ≤ A.card * 4 at h
    simpa [hA] using h
  have hBC : B.card ≤ cross G B A := second_card_le_cross G u
  have hD := deficit_mono G (show U ⊆ active G from filter_subset _ _)
  have hsum := degree_deficit_sum G hd (active G)
  rw [active_sum G] at hsum
  have hCe : cross G B A = 20 := by omega
  exact first_of_full_cross G hd (by change cross G B A = A.card * 4; rw [hCe,hA])

private lemma saturated_regular (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : 136 ≤ G.edgeFinset.card) :
    ∀ x ∈ active G, G.degree x = 5 := by
  obtain ⟨u, hu⟩ := exists_degree_five G hf hd (by omega)
  have step {a b : V} (ha : G.degree a = 5) (hab : G.Adj a b) : G.degree b = 5 :=
    (first_saturated G hf hd hm ha b (by simpa [firstLayer] using hab)).2.1
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (G.neighborFinset u).card by simp [card_neighborFinset_eq_degree, hu])
  have huv : G.Adj u v := by simpa using hv
  intro x hx
  obtain ⟨y, hy⟩ := card_pos.mp ((active_mem G).mp hx)
  have hxy : G.Adj x y := by simpa using hy
  obtain ⟨a, ha, b, hb, hn⟩ := close_edges G hf huv hxy
  simp only [mem_insert, mem_singleton] at ha hb
  have hda : G.degree a = 5 := ha.elim (fun h => h.symm ▸ hu) (fun h => h.symm ▸ step hu huv)
  have hdb : G.degree b = 5 := by
    rcases near G hn with rfl | hab | ⟨w, haw, hwb⟩
    · exact hda
    · exact step hda hab
    · exact step (step hda haw) hwb
  rcases hb with rfl | rfl
  · exact hdb
  · exact step hdb hxy.symm

-- The size and degree constraints at every active root.
private lemma root_parameters (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : 136 ≤ G.edgeFinset.card)
    {u : V} (hu : G.degree u = 5) :
    let A := firstLayer G u
    let B := secondLayer G u
    let U := outer G u
    B.card = 20 ∧ U.card = 30 ∧ cross G B B ≤ 2 ∧
      (∀ w ∈ B, (nbr G A w).card = 1) := by
  let A := firstLayer G u
  let B := secondLayer G u
  let U := outer G u
  change B.card = 20 ∧ U.card = 30 ∧ cross G B B ≤ 2 ∧
    (∀ w ∈ B, (nbr G A w).card = 1)
  have hr := saturated_regular G hf hd hm
  have hmin : ∀ v ∈ active G, 3 ≤ G.degree v := fun v hv => by rw [hr v hv]; decide
  have hA : A.card = 5 := hu
  have hC : cross G B A = 20 := by
    unfold cross
    rw [cross_swap G]
    calc
      _ = ∑ _v ∈ A, 4 := sum_congr rfl (fun v hv => (first_saturated G hf hd hm hu v hv).1)
      _ = _ := by simp [hA]
  have hB := second_card_le_cross G u
  change B.card ≤ cross G B A at hB
  have hN := count_active G ((active_mem G).mpr (by omega : 0 < G.degree u))
  change (active G).card = 1 + A.card + B.card + U.card at hN
  have hsum : 2 * G.edgeFinset.card = 5 * (active G).card := by
    rw [← active_sum G]
    calc
      _ = ∑ _v ∈ active G, 5 := sum_congr rfl hr
      _ = _ := by simp [Nat.mul_comm]
  have hD : deficit G U = 0 := by
    apply sum_eq_zero
    intro x hx
    rw [hr x (mem_filter.mp hx).1]
    decide
  have hO := outer_bound G hf hu hd hmin
  change 13 * U.card + cross G B A + 5 * cross G B B ≤
    20 * cross G B A + B.card + deficit G U at hO
  have hBe : B.card = 20 := by omega
  refine ⟨hBe, by omega, by omega, ?_⟩
  have he : (∑ _w ∈ B, 1) = ∑ w ∈ B, (nbr G A w).card := by
    change _ = cross G B A
    simp [hC, hBe]
  intro w hw
  by_contra hne
  have hlt : (∑ _w ∈ B, 1) < ∑ w ∈ B, (nbr G A w).card :=
    sum_lt_sum (fun w hw => second_parent G hw)
      ⟨w, hw, lt_of_le_of_ne (second_parent G hw) (Ne.symm hne)⟩
  exact (not_lt_of_ge he.ge) hlt

private lemma no_triangle (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : 136 ≤ G.edgeFinset.card)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c := by
  have ha := saturated_regular G hf hd hm a (adj_active G hab)
  intro hbc
  have hc : c ∈ G.neighborFinset b := by simpa using hbc
  rw [(first_saturated G hf hd hm ha b (by simpa [firstLayer] using hab)).2.2] at hc
  rcases mem_insert.mp hc with rfl | hc
  · exact G.loopless.irrefl _ hac
  · exact (mem_filter.mp ((mem_nbr G).mp hc).1).2.2.1 hac

private lemma common_unique (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : 136 ≤ G.edgeFinset.card)
    {a b x y : V} (hab : a ≠ b) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hby : G.Adj b y) : x = y := by
  have ha := saturated_regular G hf hd hm a (adj_active G hax)
  have hb : b ∈ secondLayer G a :=
    mem_filter.mpr ⟨adj_active G hbx, Ne.symm hab,
      fun h => no_triangle G hf hd hm hax h hbx.symm, ⟨x, hax, hbx.symm⟩⟩
  have hn (z : V) (haz : G.Adj a z) (hbz : G.Adj b z) :
      z ∈ nbr G (firstLayer G a) b :=
    (mem_nbr G).mpr ⟨by simpa [firstLayer] using haz, hbz⟩
  have h := (root_parameters G hf hd hm ha).2.2.2 b hb
  obtain ⟨z, hz⟩ := card_eq_one.mp h
  have hx := hn x hax hbx
  have hy := hn y hay hby
  rw [hz, mem_singleton] at hx hy
  exact hx.trans hy.symm

private lemma directions_card (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : 136 ≤ G.edgeFinset.card)
    {u z : V} (hu : G.degree u = 5) (hz : z ∈ outer G u) :
    (directions G u z).card = (nbr G (secondLayer G u) z).card := by
  unfold directions
  rw [card_biUnion]
  · rw [card_eq_sum_ones]
    exact sum_congr rfl (fun w hw => (root_parameters G hf hd hm hu).2.2.2 w
      ((mem_nbr G).mp hw).1)
  · intro w hw w' hw' hne
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    have hvz : v ≠ z := by
      intro h
      subst v
      exact (outer_spec G hz).2.1 (by simpa [firstLayer] using ((mem_nbr G).mp hv).1)
    exact hne (common_unique G hf hd hm hvz ((mem_nbr G).mp hv).2.symm
      ((mem_nbr G).mp hw).2 ((mem_nbr G).mp hv').2.symm ((mem_nbr G).mp hw').2)

omit [Fintype V] [DecidableEq V] in
private lemma cross_const {S T : Finset V} {k : ℕ}
    (h : ∀ x ∈ S, (nbr G T x).card = k) : cross G S T = S.card * k := by
  rw [cross, sum_congr rfl h]
  simp

private lemma second_degree_eq {u w : V} (hw : w ∈ secondLayer G u) :
    (nbr G (firstLayer G u) w).card + (nbr G (outer G u) w).card +
      (nbr G (secondLayer G u) w).card = G.degree w := by
  have hdis : Disjoint (nbr G (firstLayer G u) w) (nbr G (outer G u) w) :=
    Finset.disjoint_left.mpr fun x hx hy => (outer_spec G ((mem_nbr G).mp hy).1).2.1
      (by simpa [firstLayer] using ((mem_nbr G).mp hx).1)
  have hdis' : Disjoint (nbr G (firstLayer G u) w ∪ nbr G (outer G u) w)
      (nbr G (secondLayer G u) w) := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    rcases mem_union.mp hy with hy | hy
    · exact (mem_filter.mp ((mem_nbr G).mp hz).1).2.2.1
        (by simpa [firstLayer] using ((mem_nbr G).mp hy).1)
    · exact (Finset.disjoint_left.mp (outer_second_disjoint G u)) ((mem_nbr G).mp hz).1
        ((mem_nbr G).mp hy).1
  obtain ⟨v, huv, _⟩ := (mem_filter.mp hw).2.2.2
  rw [← card_union_of_disjoint hdis, ← card_union_of_disjoint hdis',
    ← card_neighborFinset_eq_degree]
  congr 1
  ext x
  simp only [mem_union, mem_nbr, mem_neighborFinset]
  constructor
  · rintro ((⟨_,h⟩ | ⟨_,h⟩) | ⟨_,h⟩) <;> exact h
  · intro h
    have hx := adj_active G h.symm
    rw [layers_cover G (adj_active G huv)] at hx
    rcases mem_insert.mp hx with rfl | hx
    · exact False.elim ((mem_filter.mp hw).2.2.1 h.symm)
    · rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact Or.inl (Or.inl ⟨hx,h⟩)
        · exact Or.inr ⟨hx,h⟩
      · exact Or.inl (Or.inr ⟨hx,h⟩)

private lemma outer_totals (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : 136 ≤ G.edgeFinset.card)
    {u : V} (hu : G.degree u = 5) :
    let B := secondLayer G u
    let U := outer G u
    cross G U B + cross G B B = 80 ∧ cross G U U = 70 + cross G B B := by
  let A := firstLayer G u
  let B := secondLayer G u
  let U := outer G u
  have hr := saturated_regular G hf hd hm
  obtain ⟨hB, hU, _, hp⟩ := root_parameters G hf hd hm hu
  change B.card = 20 at hB
  change U.card = 30 at hU
  have he : cross G B A = 20 := by rw [cross_const G hp, hB]
  have hP : cross G B A + cross G B U + cross G B B = 5 * B.card := by
    simp only [cross, ← sum_add_distrib]
    calc
      _ = ∑ _w ∈ B, 5 := sum_congr rfl (fun w hw =>
        (second_degree_eq G hw).trans (hr w (mem_filter.mp hw).1))
      _ = _ := by simp [Nat.mul_comm]
  have hL : cross G U B + cross G U U = 5 * U.card := by
    simp only [cross, ← sum_add_distrib]
    calc
      _ = ∑ _x ∈ U, 5 := sum_congr rfl (fun x hx =>
        (outer_degree G hx).trans (hr x (mem_filter.mp hx).1))
      _ = _ := by simp [Nat.mul_comm]
  have hs : cross G U B = cross G B U := cross_swap G U B
  change cross G U B + cross G B B = 80 ∧ cross G U U = 70 + cross G B B
  exact ⟨by omega, by omega⟩

omit [Fintype V] [DecidableEq V] in
private lemma internal_two {S : Finset V} {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y) : 2 ≤ cross G S S := by
  classical
  have hx' : 1 ≤ (nbr G S x).card := card_pos.mpr ⟨y, (mem_nbr G).mpr ⟨hy,hxy⟩⟩
  have hy' : 1 ≤ (nbr G S y).card := card_pos.mpr ⟨x, (mem_nbr G).mpr ⟨hx,hxy.symm⟩⟩
  have hne := hxy.ne
  have h := sum_le_sum_of_subset_of_nonneg
    (show {x, y} ⊆ S from insert_subset hx (singleton_subset_iff.mpr hy))
    (f := fun z => (nbr G S z).card) (fun _ _ _ => Nat.zero_le _)
  simp [hne] at h
  change _ ≤ cross G S S at h
  omega

private lemma outer_complement_of_no_internal (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : 136 ≤ G.edgeFinset.card)
    (hzero : ∀ v, cross G (secondLayer G v) (secondLayer G v) ≠ 2)
    {u x y : V} (hx : x ∈ outer G u) (hy : y ∈ outer G u) (hxy : G.Adj x y) :
    Disjoint (directions G u x) (directions G u y) := by
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨w, hw, hvw⟩ := mem_biUnion.mp hv
  obtain ⟨w', hw', hvw'⟩ := mem_biUnion.mp hv'
  have huv : G.Adj u v := by simpa [firstLayer] using ((mem_nbr G).mp hvw).1
  have hs (z q : V) (hz : z ∈ outer G u) (hq : q ∈ nbr G (secondLayer G u) z)
      (hvq : v ∈ nbr G (firstLayer G u) q) : z ∈ secondLayer G v := by
    have hqz := ((mem_nbr G).mp hq).2.symm
    have hvq' := ((mem_nbr G).mp hvq).2.symm
    exact mem_filter.mpr ⟨adj_active G hqz.symm,
      fun h => (outer_spec G hz).2.1 (h.symm ▸ huv),
      fun h => no_triangle G hf hd hm hvq' h hqz, ⟨q, hvq', hqz⟩⟩
  have hvd := saturated_regular G hf hd hm v (adj_active G huv.symm)
  have hle := (root_parameters G hf hd hm hvd).2.2.1
  have hge := internal_two G (hs x w hx hw hvw) (hs y w' hy hw' hvw') hxy
  exact hzero v (le_antisymm hle hge)

private lemma outer_complement_of_tight (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : 136 ≤ G.edgeFinset.card)
    {u : V} (hu : G.degree u = 5)
    (hI : cross G (secondLayer G u) (secondLayer G u) = 2) :
    let U := outer G u
    let a := fun x => (directions G u x).card
    (∀ x ∈ U, a x = 2 ∨ a x = 3) ∧
      (∀ x ∈ U, ∀ y ∈ nbr G U x, Disjoint (directions G u x) (directions G u y)) := by
  let U := outer G u
  let a := fun x => (directions G u x).card
  let b := fun x => (nbr G U x).card
  change (∀ x ∈ U, a x = 2 ∨ a x = 3) ∧
    (∀ x ∈ U, ∀ y ∈ nbr G U x, Disjoint (directions G u x) (directions G u y))
  have hU : U.card = 30 := (root_parameters G hf hd hm hu).2.1
  have hL : cross G U U = 72 := by
    have h := (outer_totals G hf hd hm hu).2
    rw [hI] at h
    exact h
  have hab (x : V) (hx : x ∈ U) : a x + b x = 5 := by
    rw [show a x = _ from directions_card G hf hd hm hu hx]
    exact (outer_degree G hx).trans (saturated_regular G hf hd hm x (mem_filter.mp hx).1)
  have hcov (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ nbr G U x) : 5 ≤ a x + a y := by
    have h := card_union_le (directions G u x) (directions G u y)
    rw [directions_cover G hf hx ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy).2] at h
    exact h.trans' hu.ge
  have hs : (∑ x ∈ U, ∑ y ∈ nbr G U x, (a x + a y)) =
      2 * ∑ x ∈ U, a x * b x := by
    simp only [sum_add_distrib]
    rw [weighted_swap G U U]
    simp only [sum_const, Nat.nsmul_eq_mul]
    change (∑ x ∈ U, b x * a x) + (∑ x ∈ U, b x * a x) = _
    simp_rw [Nat.mul_comm (b _) (a _)]
    rw [two_mul]
  have h5 : (∑ x ∈ U, ∑ _y ∈ nbr G U x, 5) = 360 := by
    simp only [sum_const, Nat.nsmul_eq_mul]
    simp_rw [Nat.mul_comm _ 5]
    rw [← mul_sum]
    change 5 * cross G U U = 360
    rw [hL]
  have h6 : (∑ _x ∈ U, 6) = 180 := by simp [hU]
  have hprod (x : V) (hx : x ∈ U) : a x * b x ≤ 6 := by
    have h := hab x hx
    have : a x ≤ 5 := by omega
    interval_cases he : a x <;> omega
  have hl := sum_le_sum (fun x hx => sum_le_sum (hcov x hx))
  rw [h5, hs] at hl
  have hh := sum_le_sum hprod
  rw [h6] at hh
  have hprod' (x : V) (hx : x ∈ U) : a x * b x = 6 := by
    by_contra hne
    have hlt := sum_lt_sum hprod ⟨x, hx, lt_of_le_of_ne (hprod x hx) hne⟩
    rw [h6] at hlt
    omega
  have he (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ nbr G U x) : a x + a y = 5 := by
    by_contra hne
    have hlt := sum_lt_sum (hcov x hx) ⟨y, hy, lt_of_le_of_ne (hcov x hx y hy) (Ne.symm hne)⟩
    have hlt' := sum_lt_sum (fun z hz => sum_le_sum (hcov z hz)) ⟨x, hx, hlt⟩
    rw [h5, hs] at hlt'
    omega
  constructor
  · intro x hx
    have h := hab x hx
    have hp := hprod' x hx
    have : a x ≤ 5 := by omega
    interval_cases he' : a x <;> omega
  · intro x hx y hy
    have hc := card_union_add_card_inter (directions G u x) (directions G u y)
    rw [directions_cover G hf hx ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy).2] at hc
    rw [show (firstLayer G u).card = 5 from hu] at hc
    change 5 + (directions G u x ∩ directions G u y).card = a x + a y at hc
    rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
    have := he x hx y hy
    omega

omit [Fintype V] [DecidableEq V] in
private lemma nbr_eq_of_subset {S T : Finset V} {x : V} (hTU : T ⊆ S)
    (h : ∀ y ∈ nbr G S x, y ∈ T) : nbr G T x = nbr G S x :=
  Subset.antisymm (fun _ hy => (mem_nbr G).mpr ⟨hTU ((mem_nbr G).mp hy).1,
    ((mem_nbr G).mp hy).2⟩)
    (fun y hy => (mem_nbr G).mpr ⟨h y hy, ((mem_nbr G).mp hy).2⟩)

private lemma outer_degree_directions (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : 136 ≤ G.edgeFinset.card)
    {u x : V} (hu : G.degree u = 5) (hx : x ∈ outer G u) :
    (directions G u x).card + (nbr G (outer G u) x).card = 5 := by
  rw [directions_card G hf hd hm hu hx, outer_degree G hx]
  exact saturated_regular G hf hd hm x (mem_filter.mp hx).1

private lemma outer_direction_sum (hf : ¬ Erdos934.HasFarEdges G 3)
    {u x y : V} (hu : G.degree u = 5)
    (hx : x ∈ outer G u) (hy : y ∈ outer G u) (hxy : G.Adj x y)
    (hdis : Disjoint (directions G u x) (directions G u y)) :
    (directions G u x).card + (directions G u y).card = 5 := by
  rw [← card_union_of_disjoint hdis, directions_cover G hf hx hy hxy]
  exact hu

-- With no second-layer internal edges, the outer edges are counted by their odd-side endpoint.
private lemma no_internal_impossible (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : 136 ≤ G.edgeFinset.card)
    (hzero : ∀ v, cross G (secondLayer G v) (secondLayer G v) ≠ 2) : False := by
  obtain ⟨u, hu⟩ := exists_degree_five G hf hd (by omega)
  let U := outer G u
  let B := secondLayer G u
  let a := fun x => (directions G u x).card
  let b := fun x => (nbr G U x).card
  let S := U.filter (fun x => a x % 2 = 1)
  let T := U.filter (fun x => a x % 2 ≠ 1)
  have hz : cross G B B = 0 := by
    apply sum_eq_zero
    intro x hx
    by_contra hn
    obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    have hge := internal_two G hx ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy).2
    have hle := (root_parameters G hf hd hm hu).2.2.1
    exact hzero u (le_antisymm hle hge)
  have hL := (outer_totals G hf hd hm hu).2
  change cross G U U = 70 + cross G B B at hL
  rw [hz, Nat.add_zero] at hL
  have hs (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ nbr G U x) : a x + a y = 5 :=
    outer_direction_sum G hf hu hx ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy).2
      (outer_complement_of_no_internal G hf hd hm hzero hx ((mem_nbr G).mp hy).1
        ((mem_nbr G).mp hy).2)
  have hST : cross G S T = ∑ x ∈ S, b x := by
    apply sum_congr rfl
    intro x hx
    rw [nbr_eq_of_subset G (filter_subset _ _)]
    intro y hy
    have h := hs x (mem_filter.mp hx).1 y hy
    have hx' := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨((mem_nbr G).mp hy).1, by omega⟩
  have hTS : cross G T S = ∑ x ∈ T, b x := by
    apply sum_congr rfl
    intro x hx
    rw [nbr_eq_of_subset G (filter_subset _ _)]
    intro y hy
    have h := hs x (mem_filter.mp hx).1 y hy
    have hx' := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨((mem_nbr G).mp hy).1, by omega⟩
  have hsplit : (∑ x ∈ S, b x) + (∑ x ∈ T, b x) = cross G U U :=
    sum_filter_add_sum_filter_not _ _ _
  have hswap : cross G S T = cross G T S := cross_swap G S T
  have heven : Even (∑ x ∈ S, b x) := by
    apply Finset.even_sum
    intro x hx
    have hd' : a x + b x = 5 := outer_degree_directions G hf hd hm hu (mem_filter.mp hx).1
    have hx' := (mem_filter.mp hx).2
    rw [Nat.even_iff]
    omega
  rw [Nat.even_iff] at heven
  omega

private lemma tight_direction_count (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : 136 ≤ G.edgeFinset.card)
    {u v : V} (hu : G.degree u = 5) (hv : v ∈ firstLayer G u)
    (hI : cross G (secondLayer G u) (secondLayer G u) = 2) :
    let W := (outer G u).filter (fun x => v ∈ directions G u x)
    15 ≤ W.card ∧ W.card ≤ 16 := by
  let B := secondLayer G u
  let U := outer G u
  let T := nbr G B v
  let W := U.filter (fun x => v ∈ directions G u x)
  let f := fun w => (nbr G B w).card
  have hT : T.card = 4 := (first_saturated G hf hd hm hu v hv).1
  have hsub : T ⊆ B := filter_subset _ _
  change (∑ w ∈ B, f w) = 2 at hI
  have hedge : ∃ w ∈ B, ∃ z ∈ B, G.Adj w z := by
    by_contra! hn
    have hz : ∑ w ∈ B, f w = 0 := by
      apply sum_eq_zero
      intro w hw
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hn w hw z ((mem_nbr G).mp hz).1 ((mem_nbr G).mp hz).2
    omega
  obtain ⟨w, hw, z, hz, hwz⟩ := hedge
  have hout : ∃ q ∈ B, q ∉ T ∧ 1 ≤ f q := by
    by_cases hwt : w ∈ T
    · refine ⟨z, hz, ?_, card_pos.mpr ⟨w, (mem_nbr G).mpr ⟨hw, hwz.symm⟩⟩⟩
      intro hzt
      exact no_triangle G hf hd hm ((mem_nbr G).mp hwt).2 ((mem_nbr G).mp hzt).2 hwz
    · exact ⟨w, hw, hwt, card_pos.mpr ⟨z, (mem_nbr G).mpr ⟨hz,hwz⟩⟩⟩
  obtain ⟨q, hq, hnq, hfq⟩ := hout
  have hs : (∑ w ∈ T, f w) ≤ 1 := by
    have hh := sum_le_sum_of_subset_of_nonneg
      (show T ⊆ B.erase q from fun x hx => mem_erase.mpr
        ⟨fun he => hnq (he ▸ hx), hsub hx⟩) (f := f) (fun _ _ _ => Nat.zero_le _)
    have he := sum_erase_add B f hq
    omega
  have hP : cross G T U + (∑ w ∈ T, f w) = 16 := by
    simp only [cross, ← sum_add_distrib]
    calc
      _ = ∑ _w ∈ T, 4 := by
        apply sum_congr rfl
        intro x hx
        have he := second_degree_eq G (hsub hx)
        have hp := (root_parameters G hf hd hm hu).2.2.2 x (hsub hx)
        have hr := saturated_regular G hf hd hm x (mem_filter.mp (hsub hx)).1
        rw [hp, hr] at he
        change (nbr G U x).card + f x = 4
        change 1 + (nbr G U x).card + f x = 5 at he
        omega
      _ = _ := by simp [hT]
  have hW : W.card = cross G U T := by
    rw [card_eq_sum_ones, sum_filter]
    apply sum_congr rfl
    intro x hx
    have hvx : v ≠ x := by
      intro h
      subst x
      exact (outer_spec G hx).2.1 (by simpa [firstLayer] using hv)
    have hmem : v ∈ directions G u x ↔ (nbr G T x).Nonempty := by
      constructor
      · intro hv'
        obtain ⟨y, hy, hvy⟩ := mem_biUnion.mp hv'
        exact ⟨y, (mem_nbr G).mpr ⟨(mem_nbr G).mpr
          ⟨((mem_nbr G).mp hy).1, ((mem_nbr G).mp hvy).2.symm⟩, ((mem_nbr G).mp hy).2⟩⟩
      · rintro ⟨y, hy⟩
        obtain ⟨hy', hxy⟩ := (mem_nbr G).mp hy
        obtain ⟨hyB, hvy⟩ := (mem_nbr G).mp hy'
        exact mem_biUnion.mpr ⟨y, (mem_nbr G).mpr ⟨hyB,hxy⟩, (mem_nbr G).mpr ⟨hv,hvy.symm⟩⟩
    by_cases hv' : v ∈ directions G u x
    · obtain ⟨y, hy⟩ := hmem.mp hv'
      rw [ite_eq_left hv', eq_comm, card_eq_one]
      refine ⟨y, eq_singleton_iff_unique_mem.mpr ⟨hy, ?_⟩⟩
      intro z hz'
      exact common_unique G hf hd hm hvx ((mem_nbr G).mp ((mem_nbr G).mp hz').1).2
        ((mem_nbr G).mp hz').2 ((mem_nbr G).mp ((mem_nbr G).mp hy).1).2 ((mem_nbr G).mp hy).2
    · rw [ite_eq_right hv', eq_comm, card_eq_zero]
      exact eq_empty_iff_forall_notMem.mpr fun y hy => hv' (hmem.mpr ⟨y,hy⟩)
  have hswap : cross G U T = cross G T U := cross_swap G U T
  change 15 ≤ W.card ∧ W.card ≤ 16
  omega

omit [Fintype V] [DecidableEq V] in
private lemma cross_of_full {U S T : Finset V} {k : ℕ} (hT : T ⊆ U)
    (hdeg : ∀ x ∈ S, (nbr G U x).card = k)
    (hadj : ∀ x ∈ S, ∀ y ∈ nbr G U x, y ∈ T) :
    cross G S T = S.card * k :=
  cross_const G (fun x hx => (congrArg Finset.card
    (nbr_eq_of_subset G hT (hadj x hx))).trans (hdeg x hx))

private lemma tight_impossible (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : 136 ≤ G.edgeFinset.card)
    {u : V} (hu : G.degree u = 5)
    (hI : cross G (secondLayer G u) (secondLayer G u) = 2) : False := by
  classical
  let A := firstLayer G u
  let U := outer G u
  let D := directions G u
  let X := U.filter (fun x => (D x).card = 2)
  let Y := U.filter (fun x => (D x).card = 3)
  have hA : A.card = 5 := hu
  have hU : U.card = 30 := (root_parameters G hf hd hm hu).2.1
  obtain ⟨htype, hdis⟩ := outer_complement_of_tight G hf hd hm hu hI
  change (∀ x ∈ U, (D x).card = 2 ∨ (D x).card = 3) at htype
  change (∀ x ∈ U, ∀ y ∈ nbr G U x, Disjoint (D x) (D y)) at hdis
  have hXY : X ⊆ U := filter_subset _ _
  have hYU : Y ⊆ U := filter_subset _ _
  have hdx (x : V) (hx : x ∈ X) : (nbr G U x).card = 3 := by
    have h := outer_degree_directions G hf hd hm hu (hXY hx)
    have h' := (mem_filter.mp hx).2
    change (D x).card + (nbr G U x).card = 5 at h
    omega
  have hdy (y : V) (hy : y ∈ Y) : (nbr G U y).card = 2 := by
    have h := outer_degree_directions G hf hd hm hu (hYU hy)
    have h' := (mem_filter.mp hy).2
    change (D y).card + (nbr G U y).card = 5 at h
    omega
  have hcomp (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ nbr G U x) :
      ∀ v, v ∈ D y ↔ v ∈ A ∧ v ∉ D x := by
    intro v
    have hc := directions_cover G hf hx ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy).2
    change D x ∪ D y = A at hc
    constructor
    · intro hv
      exact ⟨hc ▸ mem_union_right _ hv,
        fun hv' => Finset.disjoint_left.mp (hdis x hx y hy) hv' hv⟩
    · rintro ⟨hv, hn⟩
      rw [← hc, mem_union] at hv
      exact hv.resolve_left hn
  have hsum (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ nbr G U x) :
      (D x).card + (D y).card = 5 :=
    outer_direction_sum G hf hu hx ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy).2
      (hdis x hx y hy)
  have hstepX (x : V) (hx : x ∈ X) (y : V) (hy : y ∈ nbr G U x) : y ∈ Y := by
    have h := hsum x (hXY hx) y hy
    have h' := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨((mem_nbr G).mp hy).1, by omega⟩
  have hstepY (y : V) (hy : y ∈ Y) (x : V) (hx : x ∈ nbr G U y) : x ∈ X := by
    have h := hsum y (hYU hy) x hx
    have h' := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨((mem_nbr G).mp hx).1, by omega⟩
  have hbalance {S T : Finset V} (hS : S ⊆ X) (hT : T ⊆ Y)
      (hST : ∀ x ∈ S, ∀ y ∈ nbr G U x, y ∈ T)
      (hTS : ∀ y ∈ T, ∀ x ∈ nbr G U y, x ∈ S) : 3 * S.card = 2 * T.card := by
    have h₁ := cross_of_full G (hT.trans hYU) (fun x hx => hdx x (hS hx)) hST
    have h₂ := cross_of_full G (hS.trans hXY) (fun y hy => hdy y (hT hy)) hTS
    have h₃ : cross G S T = cross G T S := cross_swap G S T
    omega
  have h18 : Y.card = 18 := by
    have hb := hbalance (Subset.rfl : X ⊆ X) (Subset.rfl : Y ⊆ Y) hstepX hstepY
    have hcov : X ∪ Y = U := by
      apply Subset.antisymm (union_subset hXY hYU)
      intro x hx
      exact (htype x hx).elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
        (fun h => mem_union_right _ (mem_filter.mpr ⟨hx,h⟩))
    have hxy : Disjoint X Y := Finset.disjoint_left.mpr fun x hx hy => by
      have h₁ := (mem_filter.mp hx).2
      have h₂ := (mem_filter.mp hy).2
      omega
    have hcard := card_union_of_disjoint hxy
    rw [hcov,hU] at hcard
    omega
  have hsubset (x : V) : D x ⊆ A := fun v hv =>
    ((mem_nbr G).mp (mem_biUnion.mp hv).choose_spec.2).1
  -- A nonempty class with a fixed two-element direction set has at least four vertices.
  have hlarge (x : V) (hx : x ∈ X) : 4 ≤ (X.filter (fun z => D z = D x)).card := by
    let S := X.filter (fun z => D z = D x)
    let T := Y.filter (fun z => D z = A \ D x)
    have hS : S ⊆ X := filter_subset _ _
    have hT : T ⊆ Y := filter_subset _ _
    have hST (z : V) (hz : z ∈ S) (y : V) (hy : y ∈ nbr G U z) : y ∈ T := by
      refine mem_filter.mpr ⟨hstepX z (hS hz) y hy, ?_⟩
      ext v
      rw [hcomp z (hXY (hS hz)) y hy v, mem_sdiff, (mem_filter.mp hz).2]
    have hTS (y : V) (hy : y ∈ T) (z : V) (hz : z ∈ nbr G U y) : z ∈ S := by
      refine mem_filter.mpr ⟨hstepY y (hT hy) z hz, ?_⟩
      ext v
      rw [hcomp y (hYU (hT hy)) z hz v, (mem_filter.mp hy).2, mem_sdiff]
      have hv := @hsubset x v
      tauto
    have hb := hbalance hS hT hST hTS
    have hxs : x ∈ S := mem_filter.mpr ⟨hx,rfl⟩
    have hpos := card_pos.mpr ⟨x,hxs⟩
    change 4 ≤ S.card
    by_contra hn
    have hk : S.card = 2 := by omega
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (show 1 < S.card by omega)
    obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp
      (show 1 < (nbr G U x).card by rw [hdx x hx]; decide)
    have hfull (w : V) (hw : w ∈ T) : nbr G U w = S := by
      rw [← nbr_eq_of_subset G (hS.trans hXY) (hTS w hw)]
      exact eq_of_subset_of_card_le (filter_subset _ _) (by
        rw [nbr_eq_of_subset G (hS.trans hXY) (hTS w hw), hdy w (hT hw), hk])
    have hny : nbr G U y = S := hfull y (hST x hxs y hy)
    have hnz : nbr G U z = S := hfull z (hST x hxs z hz)
    have ha (w r : V) (he : nbr G U w = S) (hr : r ∈ S) : G.Adj r w :=
      ((mem_nbr G).mp (he.symm ▸ hr)).2.symm
    exact hyz (common_unique G hf hd hm hpq (ha y p hny hp) (ha y q hny hq)
      (ha z p hnz hp) (ha z q hnz hq))
  have hsmall (v : V) (hv : v ∈ A) :
      4 ≤ (X.filter (fun x => v ∈ D x)).card ∧ (X.filter (fun x => v ∈ D x)).card ≤ 6 := by
    let S := X.filter (fun x => v ∈ D x)
    let T := Y.filter (fun y => v ∉ D y)
    let R := Y.filter (fun y => v ∈ D y)
    let W := U.filter (fun x => v ∈ D x)
    have hS : S ⊆ X := filter_subset _ _
    have hT : T ⊆ Y := filter_subset _ _
    have hST (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ nbr G U x) : y ∈ T :=
      mem_filter.mpr ⟨hstepX x (hS hx) y hy, fun h =>
        ((hcomp x (hXY (hS hx)) y hy v).mp h).2 (mem_filter.mp hx).2⟩
    have hTS (y : V) (hy : y ∈ T) (x : V) (hx : x ∈ nbr G U y) : x ∈ S :=
      mem_filter.mpr ⟨hstepY y (hT hy) x hx,
        (hcomp y (hYU (hT hy)) x hx v).mpr ⟨hv,(mem_filter.mp hy).2⟩⟩
    have hb := hbalance hS hT hST hTS
    have hY : R.card + T.card = Y.card := by
      simpa only [card_eq_sum_ones] using
        (sum_filter_add_sum_filter_not Y (fun y => v ∈ D y) (fun _ => (1 : ℕ)))
    have hW : S.card + R.card = W.card := by
      have he : S ∪ R = W := by
        ext z
        simp only [S, R, W, X, Y, mem_union, mem_filter]
        exact ⟨by tauto, fun ⟨hz,hv'⟩ => (htype z hz).elim
          (fun h => Or.inl ⟨⟨hz,h⟩,hv'⟩) (fun h => Or.inr ⟨⟨hz,h⟩,hv'⟩)⟩
      have hsr : Disjoint S R := Finset.disjoint_left.mpr fun z hz hz' => by
        have h₁ := (mem_filter.mp (hS hz)).2
        have hzY : z ∈ Y := (mem_filter.mp hz').1
        have h₂ : (D z).card = 3 := (mem_filter.mp hzY).2
        omega
      rw [← card_union_of_disjoint hsr, he]
    obtain ⟨hl, hh⟩ := tight_direction_count G hf hd hm hu hv hI
    change 15 ≤ W.card at hl
    change W.card ≤ 16 at hh
    change 4 ≤ S.card ∧ S.card ≤ 6
    omega
  -- The two-element direction sets now give a disjoint cover of the five directions.
  let F := X.image D
  have hF : F.biUnion id = A := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨S,hS,hvS⟩ := mem_biUnion.mp hv
      obtain ⟨x,_,rfl⟩ := mem_image.mp hS
      exact hsubset x hvS
    · intro v hv
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (X.filter (fun x => v ∈ D x)).card from
        lt_of_lt_of_le (by decide : 0 < 4) (hsmall v hv).1)
      obtain ⟨hx',hv'⟩ := mem_filter.mp hx
      exact mem_biUnion.mpr ⟨D x,mem_image.mpr ⟨x,hx',rfl⟩,hv'⟩
  have hpair : (F : Set (Finset V)).PairwiseDisjoint id := by
    intro S hS T hT hne
    apply Finset.disjoint_left.mpr
    intro v hvS hvT
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hT
    have hv := hsubset x hvS
    let P := X.filter (fun z => D z = D x)
    let Q := X.filter (fun z => D z = D y)
    have hp : 4 ≤ P.card := hlarge x hx
    have hq : 4 ≤ Q.card := hlarge y hy
    have hpq : Disjoint P Q := Finset.disjoint_left.mpr fun z hz hz' =>
      hne ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hz').2)
    have hsub : P ∪ Q ⊆ X.filter (fun x => v ∈ D x) := by
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · obtain ⟨hz',he⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hz',he.symm ▸ hvS⟩
      · obtain ⟨hz',he⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hz',he.symm ▸ hvT⟩
    have hle := (card_le_card hsub).trans (hsmall v hv).2
    rw [card_union_of_disjoint hpq] at hle
    omega
  have hcard : A.card = F.card * 2 := by
    rw [← hF, card_biUnion hpair]
    calc
      _ = ∑ _S ∈ F, 2 := by
        apply sum_congr rfl
        intro S hS
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
        exact (mem_filter.mp hx).2
      _ = _ := by simp
  omega

private lemma edge_bound (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) : G.edgeFinset.card ≤ 135 := by
  by_contra! hm
  have hm' : 136 ≤ G.edgeFinset.card := hm
  by_cases he : ∃ u, cross G (secondLayer G u) (secondLayer G u) = 2
  · obtain ⟨u,hu⟩ := he
    have hau : u ∈ active G := by
      by_contra hn
      have hz : secondLayer G u = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨v, huv, _⟩ := (mem_filter.mp hx).2.2.2
        exact hn (adj_active G huv)
      simp [hz,cross] at hu
    exact tight_impossible G hf hd hm' (saturated_regular G hf hd hm' u hau) hu
  · exact no_internal_impossible G hf hd hm' (fun u hu => he ⟨u,hu⟩)

end
end H35

namespace Erdos934

private lemma edgeSet_ncard_eq_edgeFinset_card {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]

private lemma edgeSet_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (hd : ∀ v, (G.neighborSet v).ncard ≤ 5) (hf : ¬ HasFarEdges G 3) :
    G.edgeSet.ncard ≤ 135 := by
  classical
  rw [edgeSet_ncard_eq_edgeFinset_card]
  exact H35.edge_bound G hf (fun v => by simpa only [SimpleGraph.ncard_neighborSet] using hd v)

private lemma far_of_at_least_136 (n : ℕ) (G : SimpleGraph (Fin n))
    (hd : ∀ v, (G.neighborSet v).ncard ≤ 5) (hm : 136 ≤ G.edgeSet.ncard) :
    HasFarEdges G 3 := by
  by_contra hf
  have hb := edgeSet_bound G hd hf
  omega

theorem h_three_five_le_136 : h 3 5 ≤ 136 := Nat.sInf_le far_of_at_least_136

theorem no_133_134 {n : ℕ} (G : SimpleGraph (Fin n)) (hd : ∀ v, (G.neighborSet v).ncard ≤ 5)
    (hm : G.edgeSet.ncard = 133 ∨ G.edgeSet.ncard = 134) : HasFarEdges G 3 := by
  classical
  by_contra hf
  have hdeg (v : Fin n) : G.degree v ≤ 5 := by
    simpa only [SimpleGraph.ncard_neighborSet] using hd v
  rw [edgeSet_ncard_eq_edgeFinset_card] at hm
  exact H35.edge_count_133_134_impossible G hf hdeg hm

end Erdos934

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## Equality at a degree-four root -/

structure FourRoot (u : V) : Prop where
  deg : G.degree u = 4
  first : ∀ i ∈ firstLayer G u, (nbr G (secondLayer G u) i).card = 4 ∧
    G.degree i = 5 ∧ G.neighborFinset i = insert u (nbr G (secondLayer G u) i)
  secondCard : (secondLayer G u).card = 16
  outerCard : (outer G u).card = 32
  second : ∀ z ∈ secondLayer G u, (nbr G (firstLayer G u) z).card = 1 ∧
    (nbr G (secondLayer G u) z).card = 0 ∧ G.degree z = 5 ∧ (nbr G (outer G u) z).card = 4
  two : ∀ x ∈ outer G u, (nbr G (secondLayer G u) x).card = 2

lemma four_structure (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hmin : ∀ v ∈ active G, 4 ≤ G.degree v) {u : V} (hu : G.degree u = 4)
    (hN : 53 ≤ (active G).card) : FourRoot G u := by
  let A := firstLayer G u
  let B := secondLayer G u
  let U := outer G u
  have hA : A.card = 4 := hu
  have hn := count_active G ((active_mem G).mpr (by omega : 0 < G.degree u))
  change (active G).card = 1 + A.card + B.card + U.card at hn
  have hC : cross G B A ≤ 16 := (second_count G hd).trans_eq (by change A.card * 4 = 16; rw [hA])
  have hBC : B.card ≤ cross G B A := second_card_le_cross G u
  have hb := refined_budget G hf hu hd (fun v hv => (by decide : 3 ≤ 4).trans (hmin v hv))
  change 4 * (5 * U.card) + 4 * (cross G B A + cross G B B + deficit G B) +
    4 * deficit G U + 18 * B.card + 2 * (∑ x ∈ U, shortfall G u x) ≤
    12 * U.card + 18 * cross G B A + 4 * (5 * B.card) + 4 * deficit G U at hb
  have hc : cross G B A = 16 := by omega
  have hB : B.card = 16 := by omega
  have hU : U.card = 32 := by omega
  have hp : ∀ z ∈ B, (nbr G A z).card = 1 := by
    intro z hz
    exact (tight_at (f := fun _ => 1) (g := fun z => (nbr G A z).card)
      (S := B) (fun w hw => second_parent G hw) (by change _ = cross G B A; simp [hB, hc]) z hz).symm
  have hs (z : V) (hz : z ∈ B) : (nbr G A z).card = 1 ∧
      (nbr G B z).card = 0 ∧ G.degree z = 5 ∧ (nbr G U z).card = 4 := by
    have hI := single_le_sum (f := fun z => (nbr G B z).card) (fun _ _ => Nat.zero_le _) hz
    have hD := single_le_sum (f := fun z => 5 - G.degree z) (fun _ _ => Nat.zero_le _) hz
    change _ ≤ cross G B B at hI
    change _ ≤ deficit G B at hD
    have h := second_degree_eq G hz
    change (nbr G A z).card + (nbr G U z).card + (nbr G B z).card = G.degree z at h
    have := hp z hz
    have := hd z
    exact ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨hu, ?_, hB, hU, hs, ?_⟩
  · exact first_of_full_cross G hd (by change cross G B A = A.card * 4; rw [hc,hA])
  · have hge (x : V) (hx : x ∈ U) : 2 ≤ (nbr G B x).card := by
      by_contra! h
      have hq : (∑ z ∈ nbr G B x, ((nbr G A z).card - 1)) = 0 :=
        sum_eq_zero (fun z hz => by simp [hp z ((mem_nbr G).mp hz).1])
      have h1 : shortfall G u x = 1 := ite_eq_left ⟨hmin x (mem_filter.mp hx).1, h, hq⟩
      have ht := single_le_sum (f := shortfall G u) (fun _ _ => Nat.zero_le _) hx
      omega
    intro x hx
    apply Eq.symm
    apply tight_at hge _ x hx
    rw [cross_swap G, ← cross, cross_const G (fun z hz => (hs z hz).2.2.2)]
    simp [hU, hB]

lemma dir_subset (u x : V) : directions G u x ⊆ firstLayer G u := by
  intro i hi
  obtain ⟨z, _, hz⟩ := mem_biUnion.mp hi
  exact ((mem_nbr G).mp hz).1

lemma in_dir {u i z x : V} (hi : i ∈ firstLayer G u) (hz : z ∈ secondLayer G u)
    (hiz : G.Adj i z) (hxz : G.Adj x z) : i ∈ directions G u x :=
  mem_biUnion.mpr ⟨z, (mem_nbr G).mpr ⟨hz,hxz⟩, (mem_nbr G).mpr ⟨hi,hiz.symm⟩⟩

lemma dir_two (hf : ¬ Erdos934.HasFarEdges G 3) {u : V} (R : FourRoot G u)
    (hmin : ∀ v ∈ active G, 4 ≤ G.degree v) {x : V} (hx : x ∈ outer G u) :
    (directions G u x).card = 2 := by
  have le2 (y : V) (hy : y ∈ outer G u) : (directions G u y).card ≤ 2 := by
    calc
      _ ≤ (nbr G (secondLayer G u) y).card * 1 := cover_card _ _ 1
        (fun z hz => ((R.second z ((mem_nbr G).mp hz).1).1).le)
      _ = _ := by rw [R.two y hy]
  have hb := outer_degree G hx
  have ha := R.two x hx
  have h4 := hmin x (mem_filter.mp hx).1
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (nbr G (outer G u) x).card)
  obtain ⟨hy',hxy⟩ := (mem_nbr G).mp hy
  have hs := card_union_le (directions G u x) (directions G u y)
  rw [directions_cover G hf hx hy' hxy, show (firstLayer G u).card = 4 from R.deg] at hs
  have := le2 x hx
  have := le2 y hy'
  omega

lemma dir_compl (hf : ¬ Erdos934.HasFarEdges G 3) {u : V} (R : FourRoot G u)
    (hmin : ∀ v ∈ active G, 4 ≤ G.degree v) {x y : V} (hx : x ∈ outer G u)
    (hy : y ∈ outer G u) (hxy : G.Adj x y) :
    directions G u y = firstLayer G u \ directions G u x := by
  have hc := directions_cover G hf hx hy hxy
  have ht := card_union_add_card_inter (directions G u x) (directions G u y)
  rw [hc, show (firstLayer G u).card = 4 from R.deg,
    dir_two G hf R hmin hx, dir_two G hf R hmin hy] at ht
  have hdis : Disjoint (directions G u x) (directions G u y) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  ext i
  rw [← hc, mem_sdiff, mem_union]
  exact ⟨fun h => ⟨Or.inr h, fun h' => disjoint_left.mp hdis h' h⟩,
    fun ⟨h,hn⟩ => h.resolve_left hn⟩

def branch (u i : V) := nbr G (secondLayer G u) i

def hits (u z i : V) := (nbr G (outer G u) z).filter (fun x => i ∈ directions G u x)

lemma branch_unique (hf : ¬ Erdos934.HasFarEdges G 3) {u : V} (R : FourRoot G u)
    (hmin : ∀ v ∈ active G, 4 ≤ G.degree v) {x i : V} (hx : x ∈ outer G u)
    (hi : i ∈ firstLayer G u) : (nbr G (branch G u i) x).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  by_contra hpq
  obtain ⟨⟨hpB,hip⟩,hxp⟩ := (mem_nbr G).mp hp |>.imp_left (mem_nbr G).mp
  obtain ⟨⟨hqB,hiq⟩,hxq⟩ := (mem_nbr G).mp hq |>.imp_left (mem_nbr G).mp
  have hparents : nbr G (secondLayer G u) x = {p,q} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ((mem_nbr G).mpr ⟨hpB,hxp⟩)
      (singleton_subset_iff.mpr ((mem_nbr G).mpr ⟨hqB,hxq⟩)))
    simp [R.two x hx, hpq]
  have lone {w : V} (hw : w ∈ secondLayer G u) (hiw : G.Adj i w) :
      nbr G (firstLayer G u) w = {i} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr ((mem_nbr G).mpr ⟨hi,hiw.symm⟩))
    simp [(R.second w hw).1]
  have h2 := dir_two G hf R hmin hx
  simp [directions, hparents, lone hpB hip, lone hqB hiq] at h2

lemma second_indep {u : V} (R : FourRoot G u) {p z : V}
    (hp : p ∈ secondLayer G u) (hz : z ∈ secondLayer G u) : ¬ G.Adj p z := by
  intro h
  have hpos : 0 < (nbr G (secondLayer G u) p).card := card_pos.mpr ⟨z,(mem_nbr G).mpr ⟨hz,h⟩⟩
  rw [(R.second p hp).2.1] at hpos
  omega

-- Equation (9). Cover the four children by outer vertices witnessing distance ≤ 2.
lemma missing_direction (hf : ¬ Erdos934.HasFarEdges G 3) {u : V} (R : FourRoot G u)
    (hmin : ∀ v ∈ active G, 4 ≤ G.degree v) {i z x : V} (hi : i ∈ firstLayer G u)
    (hz : z ∈ secondLayer G u) (hx : x ∈ outer G u) (hzx : G.Adj z x)
    (hmiss : i ∉ directions G u x) :
    4 ≤ (hits G u z i).card + (nbr G (outer G u) x).card := by
  let W := hits G u z i ∪ nbr G (outer G u) x
  let F := fun y => nbr G (branch G u i) y
  have hni : ¬ G.Adj i z := fun h => hmiss (in_dir G hi hz h hzx.symm)
  have hUi : G.Adj u i := by simpa [firstLayer] using hi
  have first_n {w : V} (hiw : G.Adj i w) : w = u ∨ w ∈ branch G u i := by
    have hh : w ∈ G.neighborFinset i := by simpa using hiw
    rw [(R.first i hi).2.2] at hh
    exact mem_insert.mp hh
  have hfarz (hn : G.edist i z < 3) : False := by
    rcases near G hn with e | h | ⟨w,hiw,hwz⟩
    · exact (mem_filter.mp hz).2.2.1 (e ▸ hUi)
    · exact hni h
    · rcases first_n hiw with rfl | hw
      · exact (mem_filter.mp hz).2.2.1 hwz
      · exact second_indep G R ((mem_nbr G).mp hw).1 hz hwz
  have hfarx (hn : G.edist i x < 3) : False := by
    rcases near G hn with e | h | ⟨w,hiw,hwx⟩
    · exact (outer_spec G hx).2.1 (e ▸ hUi)
    · exact (outer_spec G hx).2.2 i hUi h
    · rcases first_n hiw with rfl | hw
      · exact (outer_spec G hx).2.1 hwx
      · exact hmiss (in_dir G hi ((mem_nbr G).mp hw).1 hiw hwx.symm)
  have hsub : branch G u i ⊆ W.biUnion F := by
    intro p hp
    obtain ⟨hpB,hip⟩ := (mem_nbr G).mp hp
    have via {w : V} (hw : w ∈ W) (hwp : G.Adj w p) : p ∈ W.biUnion F :=
      mem_biUnion.mpr ⟨w,hw,(mem_nbr G).mpr ⟨hp,hwp⟩⟩
    obtain ⟨a,ha,b,hb,hn⟩ := close_edges G hf hip hzx
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> subst a <;> subst b
    · exact (hfarz hn).elim
    · exact (hfarx hn).elim
    · rcases near G hn with e | h | ⟨w,hpw,hwz⟩
      · exact (hni (e ▸ hip)).elim
      · exact (second_indep G R hpB hz h).elim
      · have hw := adj_active G hwz
        rw [layers_cover G (adj_active G hUi)] at hw
        rcases mem_insert.mp hw with rfl | hw
        · exact ((mem_filter.mp hz).2.2.1 hwz).elim
        rcases mem_union.mp hw with hw | hw
        · rcases mem_union.mp hw with hw | hw
          · have e := card_le_one.mp (R.second p hpB).1.le i ((mem_nbr G).mpr ⟨hi,hip.symm⟩)
              w ((mem_nbr G).mpr ⟨hw,hpw⟩)
            exact (hni (e ▸ hwz)).elim
          · exact (second_indep G R hw hz hwz).elim
        · exact via (mem_union_left _ (mem_filter.mpr ⟨(mem_nbr G).mpr ⟨hw,hwz.symm⟩,
            in_dir G hi hpB hip hpw.symm⟩)) hpw.symm
    · rcases near G hn with e | h | ⟨w,hpw,hwx⟩
      · exact (disjoint_left.mp (outer_second_disjoint G u) hpB (e ▸ hx)).elim
      · exact (hmiss (in_dir G hi hpB hip h.symm)).elim
      · rcases outer_neighbor G hx hwx.symm with hw | hw
        · exact (second_indep G R hpB hw hpw).elim
        · exact via (mem_union_right _ ((mem_nbr G).mpr ⟨hw,hwx.symm⟩)) hpw.symm
  have hbound := cover_card W F 1 (fun y hy => branch_unique G hf R hmin
    (i := i) (x := y) (by
      rcases mem_union.mp hy with hy | hy
      · exact ((mem_nbr G).mp (mem_filter.mp hy).1).1
      · exact ((mem_nbr G).mp hy).1) hi)
  have h4 : (branch G u i).card = 4 := (R.first i hi).1
  have hW : W.card ≤ _ := card_union_le (hits G u z i) (nbr G (outer G u) x)
  have := card_le_card hsub
  omega

lemma hits_pos (hf : ¬ Erdos934.HasFarEdges G 3) {u : V} (R : FourRoot G u)
    (hd : ∀ v, G.degree v ≤ 5) (hmin : ∀ v ∈ active G, 4 ≤ G.degree v)
    {i z : V} (hi : i ∈ firstLayer G u) (hz : z ∈ secondLayer G u) :
    0 < (hits G u z i).card := by
  obtain ⟨x,hx⟩ := card_pos.mp ((R.second z hz).2.2.2 ▸ (by decide : 0 < 4))
  obtain ⟨hxU,hzx⟩ := (mem_nbr G).mp hx
  by_contra! hn
  have hm : i ∉ directions G u x := fun h =>
    (not_lt_of_ge hn) (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,h⟩⟩)
  have h9 := missing_direction G hf R hmin hi hz hxU hzx hm
  have hdeg := outer_degree G hxU
  have := R.two x hxU
  have := hd x
  omega

lemma sum_filter_card_swap {α β : Type*} (S : Finset α) (T : Finset β)
    (P : α → β → Prop) [DecidableRel P] :
    (∑ i ∈ S, (T.filter (P i)).card) = ∑ x ∈ T, (S.filter (fun i => P i x)).card := by
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]

lemma hit_profile (hf : ¬ Erdos934.HasFarEdges G 3) {u : V} (R : FourRoot G u)
    (hd : ∀ v, G.degree v ≤ 5) (hmin : ∀ v ∈ active G, 4 ≤ G.degree v)
    {j z : V} (hj : j ∈ firstLayer G u) (hz : z ∈ branch G u j) :
    ∃ i ∈ (firstLayer G u).erase j, (hits G u z i).card = 2 ∧
      ∀ k ∈ (firstLayer G u).erase j, k ≠ i → (hits G u z k).card = 1 := by
  let A := firstLayer G u
  let S := A.erase j
  let t := fun i => (hits G u z i).card
  obtain ⟨hzB,hjz⟩ := (mem_nbr G).mp hz
  have h3 : S.card = 3 := by
    change (A.erase j).card = 3
    rw [card_erase_of_mem hj, show A.card = 4 from R.deg]
  have hsum : ∑ i ∈ S, t i = 4 := by
    dsimp only [t, hits]
    rw [sum_filter_card_swap S (nbr G (outer G u) z) (fun i x => i ∈ directions G u x)]
    calc
      _ = ∑ _x ∈ nbr G (outer G u) z, 1 := by
        apply sum_congr rfl
        intro x hx
        obtain ⟨hx,hzx⟩ := (mem_nbr G).mp hx
        have hm := in_dir G hj hzB hjz hzx.symm
        have he : S.filter (fun i => i ∈ directions G u x) = (directions G u x).erase j := by
          ext i
          simp only [S, mem_filter, mem_erase]
          exact ⟨fun ⟨⟨h,_⟩,hi⟩ => ⟨h,hi⟩, fun ⟨h,hi⟩ => ⟨⟨h,dir_subset G u x hi⟩,hi⟩⟩
        rw [he, card_erase_of_mem hm, dir_two G hf R hmin hx]
      _ = _ := by simp [(R.second z hzB).2.2.2]
  obtain ⟨a,b,c,hab,hac,hbc,hS⟩ := card_eq_three.mp h3
  have hp (i : V) (hi : i ∈ S) : 0 < t i := hits_pos G hf R hd hmin (mem_erase.mp hi).2 hzB
  have ha := hp a (by simp [hS])
  have hb := hp b (by simp [hS])
  have hc := hp c (by simp [hS])
  simp [hS, hab, hac, hbc] at hsum
  have alts : (t a = 2 ∧ t b = 1 ∧ t c = 1) ∨
      (t b = 2 ∧ t a = 1 ∧ t c = 1) ∨ (t c = 2 ∧ t a = 1 ∧ t b = 1) := by omega
  change ∃ i ∈ S, t i = 2 ∧ ∀ k ∈ S, k ≠ i → t k = 1
  rw [hS]
  simp only [mem_insert, mem_singleton]
  rcases alts with h | h | h
  · exact ⟨a, by tauto, h.1, by rintro k (rfl | rfl | rfl) hn <;> tauto⟩
  · exact ⟨b, by tauto, h.1, by rintro k (rfl | rfl | rfl) hn <;> tauto⟩
  · exact ⟨c, by tauto, h.1, by rintro k (rfl | rfl | rfl) hn <;> tauto⟩

lemma outer_five (hf : ¬ Erdos934.HasFarEdges G 3) {u : V} (R : FourRoot G u)
    (hd : ∀ v, G.degree v ≤ 5) (hmin : ∀ v ∈ active G, 4 ≤ G.degree v)
    {x : V} (hx : x ∈ outer G u) : G.degree x = 5 := by
  obtain ⟨z,hxz⟩ := card_pos.mp (show 0 < (nbr G (secondLayer G u) x).card by rw [R.two x hx]; decide)
  obtain ⟨hz,hxz⟩ := (mem_nbr G).mp hxz
  obtain ⟨j,hzj⟩ := card_pos.mp (second_parent G hz)
  obtain ⟨hj,hzj⟩ := (mem_nbr G).mp hzj
  obtain ⟨k,_,_,hk⟩ := hit_profile G hf R hd hmin hj ((mem_nbr G).mpr ⟨hz,hzj.symm⟩)
  have h2 : 1 < (firstLayer G u \ directions G u x).card := by
    rw [card_sdiff_of_subset (dir_subset G u x), dir_two G hf R hmin hx,
      show (firstLayer G u).card = 4 from R.deg]
    decide
  obtain ⟨i, hi, hik⟩ := exists_mem_ne h2 k
  obtain ⟨hi, hmiss⟩ := mem_sdiff.mp hi
  have hij : i ≠ j := fun he => hmiss (he ▸ in_dir G hj hz hzj.symm hxz)
  have ht := hk i (mem_erase.mpr ⟨hij,hi⟩) hik
  have h9 := missing_direction G hf R hmin hi hz hx hxz.symm hmiss
  have := R.two x hx
  have := outer_degree G hx
  have := hd x
  omega

lemma only_root_deficit (hf : ¬ Erdos934.HasFarEdges G 3) {u : V} (R : FourRoot G u)
    (hd : ∀ v, G.degree v ≤ 5) (hmin : ∀ v ∈ active G, 4 ≤ G.degree v) :
    deficit G (active G) = 1 := by
  have hu := (active_mem G).mpr (R.deg ▸ (by decide : 0 < 4))
  have hv (x : V) (hx : x ∈ (active G).erase u) : G.degree x = 5 := by
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    rw [layers_cover G hu] at hx
    have h := (mem_insert.mp hx).resolve_left hne
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · exact (R.first x h).2.1
      · exact (R.second x h).2.2.1
    · exact outer_five G hf R hd hmin h
  unfold deficit
  rw [← add_sum_erase _ _ hu, R.deg, sum_eq_zero (fun x hx => by simp [hv x hx])]
  decide

lemma root_of_counts (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : 130 ≤ G.edgeFinset.card) {u : V} (hu : G.degree u = 4) :
    FourRoot G u ∧ (active G).card = 53 ∧ G.edgeFinset.card = 132 := by
  have hmin := min_degree_of_large G hf hd (k := 2) (by omega)
  have hs := degree_deficit_sum G hd (active G)
  rw [active_sum G] at hs
  have hpos := single_le_sum (f := fun v => 5 - G.degree v) (fun _ _ => Nat.zero_le _)
    ((active_mem G).mpr (by omega : 0 < G.degree u))
  change _ ≤ deficit G (active G) at hpos
  rw [hu] at hpos
  have hN : 53 ≤ (active G).card := by omega
  have R := four_structure G hf hd hmin hu hN
  have hn := count_active G ((active_mem G).mpr (by omega : 0 < G.degree u))
  rw [show (firstLayer G u).card = 4 from hu, R.secondCard, R.outerCard] at hn
  rw [only_root_deficit G hf R hd hmin] at hs
  exact ⟨R, by omega, by omega⟩

/-! ## The three cubic bipartite blocks -/

-- Each edge between two prescribed sides is recorded once, oriented left to right.
def between (S T : Finset V) := (S ×ˢ T).filter (fun e => G.Adj e.1 e.2)

omit [Fintype V] [DecidableEq V] in
lemma mem_between {S T : Finset V} {e : V × V} :
    e ∈ between G S T ↔ e.1 ∈ S ∧ e.2 ∈ T ∧ G.Adj e.1 e.2 := by
  simp [between, and_assoc]

omit [Fintype V] [DecidableEq V] in
lemma card_between (S T : Finset V) : (between G S T).card = cross G S T := by
  simp only [between, cross, nbr, card_eq_sum_ones, sum_filter, sum_product]

structure Block (u : V) where
  left : Finset V
  right : Finset V
  lsub : left ⊆ outer G u
  rsub : right ⊆ outer G u
  disj : Disjoint left right
  lr : ∀ x ∈ left, nbr G (outer G u) x ⊆ right
  rl : ∀ x ∈ right, nbr G (outer G u) x ⊆ left

section
variable {G} {u : V}

def Block.verts (K : Block G u) := K.left ∪ K.right

lemma Block.sub (K : Block G u) : K.verts ⊆ outer G u := union_subset K.lsub K.rsub

lemma Block.closed (K : Block G u) {x y : V} (hx : x ∈ K.verts)
    (hy : y ∈ outer G u) (hxy : G.Adj x y) : y ∈ K.verts := by
  rcases mem_union.mp hx with h | h
  · exact mem_union_right _ (K.lr x h ((mem_nbr G).mpr ⟨hy,hxy⟩))
  · exact mem_union_left _ (K.rl x h ((mem_nbr G).mpr ⟨hy,hxy⟩))

def Block.edges (K : Block G u) := between G K.left K.right

def Block.touch (K : Block G u) (z : V) :=
  (K.edges).filter (fun e => G.Adj z e.1 ∨ G.Adj z e.2)

def Block.t (K : Block G u) (z : V) := (nbr G K.verts z).card

omit [DecidableEq V] in
lemma Block.edge_card (K : Block G u) (h3 : ∀ x ∈ outer G u, (nbr G (outer G u) x).card = 3) :
    K.edges.card = K.left.card * 3 ∧ K.right.card = K.left.card := by
  have hL := cross_of_full G K.rsub (fun x hx => h3 x (K.lsub hx)) K.lr
  have hR := cross_of_full G K.lsub (fun x hx => h3 x (K.rsub hx)) K.rl
  have hswap : cross G K.left K.right = cross G K.right K.left := cross_swap G _ _
  exact ⟨(card_between G _ _).trans hL, by omega⟩

lemma Block.t_sum (K : Block G u) (R : FourRoot G u)
    (h3 : ∀ x ∈ outer G u, (nbr G (outer G u) x).card = 3) :
    ∑ z ∈ secondLayer G u, K.t z = 4 * K.left.card := by
  change cross G (secondLayer G u) K.verts = _
  rw [show cross G (secondLayer G u) K.verts = cross G K.verts (secondLayer G u)
    from cross_swap G _ _, cross_const G (fun x hx => R.two x (K.sub hx)),
    Block.verts, card_union_of_disjoint K.disj, (K.edge_card h3).2]
  omega

lemma Block.touch_card (K : Block G u) (h3 : ∀ x ∈ outer G u, (nbr G (outer G u) x).card = 3)
    (z : V) : (K.touch z).card ≤ 3 * K.t z := by
  let L := nbr G K.left z
  let T := nbr G K.right z
  have hsub : K.touch z ⊆ between G L K.right ∪ between G K.left T := by
    intro e he
    obtain ⟨he,ha⟩ := mem_filter.mp he
    obtain ⟨hL,hR,he⟩ := (mem_between G).mp he
    rcases ha with h | h
    · exact mem_union_left _ ((mem_between G).mpr ⟨(mem_nbr G).mpr ⟨hL,h⟩,hR,he⟩)
    · exact mem_union_right _ ((mem_between G).mpr ⟨hL,(mem_nbr G).mpr ⟨hR,h⟩,he⟩)
  have hL : cross G L K.right = L.card * 3 := cross_of_full G K.rsub
    (fun x hx => h3 x (K.lsub ((mem_nbr G).mp hx).1)) (fun x hx => K.lr x ((mem_nbr G).mp hx).1)
  have hR : cross G K.left T = T.card * 3 := (cross_swap G _ _).trans
    (cross_of_full G K.lsub (fun x hx => h3 x (K.rsub ((mem_nbr G).mp hx).1))
      (fun x hx => K.rl x ((mem_nbr G).mp hx).1))
  have hN : nbr G K.verts z = L ∪ T := by ext y; simp [nbr, Block.verts, L, T, or_and_right]
  have hdis : Disjoint L T := K.disj.mono (filter_subset _ _) (filter_subset _ _)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_between, card_between, hL, hR] at h
  rw [Block.t, hN, card_union_of_disjoint hdis]
  omega

-- Distinct blocks have no path of length at most two inside U. A close pair
-- of edges therefore has a witness in the second layer.
lemma blocks_cover (hf : ¬ Erdos934.HasFarEdges G 3) (K H : Block G u)
    (hdis : Disjoint K.verts H.verts) :
    K.edges ×ˢ H.edges ⊆ (secondLayer G u).biUnion (fun z => K.touch z ×ˢ H.touch z) := by
  rintro ⟨e,f⟩ hef
  obtain ⟨he,hf'⟩ := mem_product.mp hef
  obtain ⟨hel,her,heA⟩ := (mem_between G).mp he
  obtain ⟨hfl,hfr,hfA⟩ := (mem_between G).mp hf'
  obtain ⟨x,hx,y,hy,hn⟩ := close_edges G hf heA hfA
  simp only [mem_insert, mem_singleton] at hx hy
  have hxK : x ∈ K.verts := hx.elim (fun h => h ▸ mem_union_left _ hel)
    (fun h => h ▸ mem_union_right _ her)
  have hyH : y ∈ H.verts := hy.elim (fun h => h ▸ mem_union_left _ hfl)
    (fun h => h ▸ mem_union_right _ hfr)
  rcases near G hn with e' | h | ⟨z,hxz,hzy⟩
  · exact (disjoint_left.mp hdis (e' ▸ hxK) hyH).elim
  · exact (disjoint_left.mp hdis (K.closed hxK (H.sub hyH) h) hyH).elim
  · rcases outer_neighbor G (K.sub hxK) hxz with hz | hz
    · apply mem_biUnion.mpr
      refine ⟨z,hz,mem_product.mpr ⟨mem_filter.mpr ⟨he,?_⟩,mem_filter.mpr ⟨hf',?_⟩⟩⟩
      · rcases hx with rfl | rfl
        · exact Or.inl hxz.symm
        · exact Or.inr hxz.symm
      · rcases hy with rfl | rfl
        · exact Or.inl hzy
        · exact Or.inr hzy
    · exact (disjoint_left.mp hdis (K.closed hxK hz hxz) (H.closed hyH hz hzy.symm)).elim

lemma blocks_pair_count (hf : ¬ Erdos934.HasFarEdges G 3) (R : FourRoot G u)
    (h3 : ∀ x ∈ outer G u, (nbr G (outer G u) x).card = 3)
    (K H : Block G u) (hdis : Disjoint K.verts H.verts)
    (ht : ∀ z ∈ secondLayer G u, K.t z * H.t z + 1 = K.t z + H.t z) :
    K.left.card * H.left.card + 16 ≤ 4 * K.left.card + 4 * H.left.card := by
  have hn := (card_le_card (blocks_cover hf K H hdis)).trans card_biUnion_le
  rw [card_product, (K.edge_card h3).1, (H.edge_card h3).1] at hn
  simp only [card_product] at hn
  have hm : ∑ z ∈ secondLayer G u, (K.touch z).card * (H.touch z).card ≤
      9 * ∑ z ∈ secondLayer G u, K.t z * H.t z := by
    rw [mul_sum]
    apply sum_le_sum
    intro z _
    calc
      _ ≤ (3 * K.t z) * (3 * H.t z) := Nat.mul_le_mul (K.touch_card h3 z) (H.touch_card h3 z)
      _ = _ := by ring
  have hs := sum_congr (s₁ := secondLayer G u) rfl ht
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_one, R.secondCard,
    K.t_sum R h3, H.t_sum R h3] at hs
  have ha : (K.left.card * 3) * (H.left.card * 3) = 9 * (K.left.card * H.left.card) := by ring
  rw [ha] at hn
  omega

end

def side (u : V) (S : Finset V) := (outer G u).filter (fun x => directions G u x = S)

lemma side_hit (hf : ¬ Erdos934.HasFarEdges G 3) {u : V} (R : FourRoot G u)
    (hd : ∀ v, G.degree v ≤ 5) (hmin : ∀ v ∈ active G, 4 ≤ G.degree v)
    {S : Finset V} (hS : S ⊆ firstLayer G u) (h2 : S.card = 2)
    {j z : V} (hj : j ∈ S) (hz : z ∈ branch G u j) :
    ∃ x ∈ side G u S, G.Adj z x := by
  obtain ⟨i,hi,hij⟩ := exists_mem_ne (by omega : 1 < S.card) j
  obtain ⟨hzB,hjz⟩ := (mem_nbr G).mp hz
  obtain ⟨x,hx⟩ := card_pos.mp (hits_pos G hf R hd hmin (hS hi) hzB)
  obtain ⟨hx,hiD⟩ := mem_filter.mp hx
  obtain ⟨hx,hzx⟩ := (mem_nbr G).mp hx
  have hjD := in_dir G (hS hj) hzB hjz hzx.symm
  have he {T : Finset V} (ht : T.card = 2) (hi : i ∈ T) (hj : j ∈ T) :
      {i,j} = T := eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
        (by simp [ht,hij])
  exact ⟨x,mem_filter.mpr ⟨hx,(he (dir_two G hf R hmin hx) hiD hjD).symm.trans (he h2 hi hj)⟩,hzx⟩

def pairBlock (hf : ¬ Erdos934.HasFarEdges G 3) {u : V} (R : FourRoot G u)
    (hmin : ∀ v ∈ active G, 4 ≤ G.degree v) (S : Finset V)
    (hS : S ⊆ firstLayer G u) (hn : S.Nonempty) : Block G u where
  left := side G u S
  right := side G u (firstLayer G u \ S)
  lsub := filter_subset _ _
  rsub := filter_subset _ _
  disj := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have he := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    obtain ⟨i,hi⟩ := hn
    exact (mem_sdiff.mp (he ▸ hi)).2 hi
  lr := by
    intro x hx y hy
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
    exact mem_filter.mpr ⟨hy,by rw [dir_compl G hf R hmin hx hy hxy, he]⟩
  rl := by
    intro x hx y hy
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
    exact mem_filter.mpr ⟨hy,by rw [dir_compl G hf R hmin hx hy hxy, he, Finset.sdiff_sdiff_eq_self hS]⟩

-- Normalize a pair by selecting the half that contains a fixed first direction.
def oriented (u a x : V) := if a ∈ directions G u x then directions G u x
  else firstLayer G u \ directions G u x

lemma oriented_spec (hf : ¬ Erdos934.HasFarEdges G 3) {u : V} (R : FourRoot G u)
    (hmin : ∀ v ∈ active G, 4 ≤ G.degree v) {x a : V} (hx : x ∈ outer G u)
    (ha : a ∈ firstLayer G u) :
    ∃ i ∈ (firstLayer G u).erase a, oriented G u a x = {a,i} := by
  have hsub := dir_subset G u x
  have hc := dir_two G hf R hmin hx
  have hsub' : oriented G u a x ⊆ firstLayer G u := by
    unfold oriented
    split <;> first | exact hsub | exact sdiff_subset
  have ha' : a ∈ oriented G u a x := by
    by_cases h : a ∈ directions G u x <;> simp [oriented,h,ha]
  have htwo : (oriented G u a x).card = 2 := by
    unfold oriented
    split
    · exact hc
    · rw [card_sdiff_of_subset hsub, hc, show (firstLayer G u).card = 4 from R.deg]
  have h1 : ((oriented G u a x).erase a).card = 1 := by rw [card_erase_of_mem ha',htwo]
  obtain ⟨i,hi⟩ := card_eq_one.mp h1
  have hm : i ∈ (oriented G u a x).erase a := hi ▸ mem_singleton_self _
  refine ⟨i,mem_erase.mpr ⟨(mem_erase.mp hm).1,hsub' (mem_erase.mp hm).2⟩,?_⟩
  rw [← insert_erase ha',hi]

lemma block_product {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : p + q + r ≤ 4) : p * q + 1 = p + q := by
  have hp' : p ≤ 2 := by omega
  interval_cases p <;> omega

lemma one_side_four {p q : ℕ} (hp : 4 ≤ p) (hq : 4 ≤ q)
    (h : p * q + 16 ≤ 4 * p + 4 * q) : p = 4 ∨ q = 4 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hq
  simp only [Nat.add_mul, Nat.mul_add] at h
  have hz : a * b = 0 := by omega
  rcases Nat.mul_eq_zero.mp hz with hz | hz <;> omega

lemma three_blocks (hf : ¬ Erdos934.HasFarEdges G 3) {u : V} (R : FourRoot G u)
    (hd : ∀ v, G.degree v ≤ 5) (hmin : ∀ v ∈ active G, 4 ≤ G.degree v)
    (h3 : ∀ x ∈ outer G u, (nbr G (outer G u) x).card = 3) :
    ∃ K H J : Block G u, K.verts ∪ H.verts ∪ J.verts = outer G u ∧
      Disjoint K.verts H.verts ∧ Disjoint K.verts J.verts ∧ Disjoint H.verts J.verts ∧
      ((K.left.card = 8 ∧ H.left.card = 4 ∧ J.left.card = 4) ∨
       (H.left.card = 8 ∧ K.left.card = 4 ∧ J.left.card = 4) ∨
       (J.left.card = 8 ∧ K.left.card = 4 ∧ H.left.card = 4)) := by
  let A := firstLayer G u
  let B := secondLayer G u
  let U := outer G u
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hA⟩ := card_eq_four.mp
    (show A.card = 4 from R.deg)
  have ha : a ∈ A := by simp [hA]
  have hiS {i : V} (hi : i ∈ A.erase a) : ({a,i} : Finset V) ⊆ A :=
    insert_subset ha (singleton_subset_iff.mpr (mem_erase.mp hi).2)
  let K := fun (i : V) (hi : i ∈ A.erase a) =>
    pairBlock G hf R hmin {a,i} (hiS hi) (insert_nonempty _ _)
  have key (i : V) (hi : i ∈ A.erase a) (x : V) :
      x ∈ (K i hi).verts ↔ x ∈ U ∧ oriented G u a x = {a,i} := by
    change x ∈ side G u {a,i} ∪ side G u (A \ {a,i}) ↔ _
    simp only [side, mem_union, mem_filter]
    by_cases hm : a ∈ directions G u x
    · simp only [oriented, hm, ite_true]
      have hn : directions G u x ≠ A \ {a,i} := fun e =>
        (mem_sdiff.mp (e ▸ hm)).2 (mem_insert_self _ _)
      tauto
    · simp only [oriented, hm, ite_false]
      have hn : directions G u x ≠ {a,i} := fun e => hm (e ▸ mem_insert_self _ _)
      have he : directions G u x = A \ {a,i} ↔ A \ directions G u x = {a,i} := by
        constructor
        · intro h
          rw [h,Finset.sdiff_sdiff_eq_self (hiS hi)]
        · intro h
          rw [← h,Finset.sdiff_sdiff_eq_self (dir_subset G u x)]
      change (_ ∧ _) ∨ (_ ∧ _) ↔ _ ∧ A \ directions G u x = {a,i}
      tauto
  have sep {i j : V} {hi : i ∈ A.erase a} {hj : j ∈ A.erase a} (hne : i ≠ j) :
      Disjoint (K i hi).verts (K j hj).verts := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have he := ((key i hi x).mp hx).2.symm.trans ((key j hj x).mp hx').2
    have hij : i ∈ ({a,j} : Finset V) := he ▸ mem_insert_of_mem (mem_singleton_self i)
    exact hne ((mem_insert.mp hij).resolve_left (mem_erase.mp hi).1 |> mem_singleton.mp)
  have pos {i : V} (hi : i ∈ A.erase a) (z : V) (hz : z ∈ B) : 0 < (K i hi).t z := by
    obtain ⟨j,hj⟩ := card_pos.mp (second_parent G hz)
    obtain ⟨hj,hzj⟩ := (mem_nbr G).mp hj
    have hz' : z ∈ branch G u j := (mem_nbr G).mpr ⟨hz,hzj.symm⟩
    have hc : ({a,i} : Finset V).card = 2 := by simp [(mem_erase.mp hi).1.symm]
    apply card_pos.mpr
    by_cases hm : j ∈ ({a,i} : Finset V)
    · obtain ⟨x,hx,hzx⟩ := side_hit G hf R hd hmin (hiS hi) hc hm hz'
      exact ⟨x,(mem_nbr G).mpr ⟨mem_union_left _ hx,hzx⟩⟩
    · have hc' : (A \ {a,i}).card = 2 := by
        rw [card_sdiff_of_subset (hiS hi),hc,show A.card = 4 from R.deg]
      obtain ⟨x,hx,hzx⟩ := side_hit G hf R hd hmin (S := A \ {a,i}) sdiff_subset hc'
        (mem_sdiff.mpr ⟨hj,hm⟩) hz'
      exact ⟨x,(mem_nbr G).mpr ⟨mem_union_right _ hx,hzx⟩⟩
  have hb : b ∈ A.erase a := mem_erase.mpr ⟨hab.symm,by simp [hA]⟩
  have hc : c ∈ A.erase a := mem_erase.mpr ⟨hac.symm,by simp [hA]⟩
  have hd' : d ∈ A.erase a := mem_erase.mpr ⟨had.symm,by simp [hA]⟩
  let X := K b hb
  let Y := K c hc
  let Z := K d hd'
  have hXY : Disjoint X.verts Y.verts := sep (hi := hb) (hj := hc) hbc
  have hXZ : Disjoint X.verts Z.verts := sep (hi := hb) (hj := hd') hbd
  have hYZ : Disjoint Y.verts Z.verts := sep (hi := hc) (hj := hd') hcd
  have cover : X.verts ∪ Y.verts ∪ Z.verts = U := by
    apply Subset.antisymm (union_subset (union_subset X.sub Y.sub) Z.sub)
    intro x hx
    obtain ⟨i,hi,he⟩ := oriented_spec G hf R hmin hx ha
    have h := (mem_erase.mp hi).2
    change i ∈ A at h
    rw [hA] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h.resolve_left (mem_erase.mp hi).1 with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ ((key _ hb x).mpr ⟨hx,he⟩))
    · exact mem_union_left _ (mem_union_right _ ((key _ hc x).mpr ⟨hx,he⟩))
    · exact mem_union_right _ ((key _ hd' x).mpr ⟨hx,he⟩)
  have totals (z : V) (hz : z ∈ B) : X.t z + Y.t z + Z.t z = 4 := by
    have hsum (S T : Finset V) (hdis : Disjoint S T) :
        (nbr G (S ∪ T) z).card = (nbr G S z).card + (nbr G T z).card := by
      unfold nbr
      rw [filter_union, card_union_of_disjoint (hdis.mono (filter_subset _ _) (filter_subset _ _))]
    have h := (R.second z hz).2.2.2
    change (nbr G U z).card = 4 at h
    rwa [← cover,hsum _ _ (disjoint_union_left.mpr ⟨hXZ,hYZ⟩),hsum _ _ hXY] at h
  have low {i : V} (hi : i ∈ A.erase a) : 4 ≤ (K i hi).left.card := by
    have h := sum_le_sum (s := B) (f := fun _ => 1) (g := (K i hi).t) (fun z hz => pos hi z hz)
    have hs := (K i hi).t_sum R h3
    change (∑ z ∈ B, _) = _ at hs
    simp only [sum_const, Nat.nsmul_eq_mul, mul_one, show B.card = 16 from R.secondCard] at h
    omega
  have sX : 4 ≤ X.left.card := low hb
  have sY : 4 ≤ Y.left.card := low hc
  have sZ : 4 ≤ Z.left.card := low hd'
  have xy := one_side_four sX sY (blocks_pair_count hf R h3 X Y hXY (fun z hz =>
    block_product (pos hb z hz) (pos hc z hz) (pos hd' z hz) (totals z hz).le))
  have xz := one_side_four sX sZ (blocks_pair_count hf R h3 X Z hXZ (fun z hz =>
    block_product (pos hb z hz) (pos hd' z hz) (pos hc z hz)
      (by have := totals z hz; change X.t z + Z.t z + Y.t z ≤ 4; omega)))
  have yz := one_side_four sY sZ (blocks_pair_count hf R h3 Y Z hYZ (fun z hz =>
    block_product (pos hc z hz) (pos hd' z hz) (pos hb z hz)
      (by have := totals z hz; change Y.t z + Z.t z + X.t z ≤ 4; omega)))
  have hcard (W : Block G u) : W.verts.card = W.left.card + W.left.card := by
    rw [Block.verts,card_union_of_disjoint W.disj,(W.edge_card h3).2]
  have hsplit := congrArg Finset.card cover
  change _ = U.card at hsplit
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hXZ,hYZ⟩),
    card_union_of_disjoint hXY,hcard,hcard,hcard,show U.card = 32 from R.outerCard] at hsplit
  exact ⟨X,Y,Z,cover,hXY,hXZ,hYZ,by omega⟩

/-! ## Rerooting in a four-vertex side -/

-- The five-root budget (8), specialized to N = 53 and total deficit one.
lemma five_root_repeats (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hmin : ∀ v ∈ active G, 4 ≤ G.degree v) (hn : (active G).card = 53)
    (hD : deficit G (active G) = 1) {x : V} (hx : G.degree x = 5) :
    cross G (secondLayer G x) (firstLayer G x) ≤ (secondLayer G x).card + 2 := by
  let A := firstLayer G x
  let B := secondLayer G x
  let U := outer G x
  have hA : A.card = 5 := hx
  have hC : cross G B A ≤ 20 := (second_count G hd).trans_eq (by change A.card * 4 = 20; rw [hA])
  have hN := count_active G ((active_mem G).mpr (by omega : 0 < G.degree x))
  change (active G).card = 1 + A.card + B.card + U.card at hN
  have hDU := deficit_mono G (show U ⊆ active G from filter_subset _ _)
  have hb := refined_budget G hf hx hd (fun v hv => (by decide : 3 ≤ 4).trans (hmin v hv))
  change 5 * (5 * U.card) + 5 * (cross G B A + cross G B B + deficit G B) +
    4 * deficit G U + 18 * B.card + 2 * (∑ y ∈ U, shortfall G x y) ≤
    12 * U.card + 18 * cross G B A + 5 * (5 * B.card) + 5 * deficit G U at hb
  change cross G B A ≤ B.card + 2
  omega

-- In a cubic block with four vertices on each side, six nonreturning
-- two-step paths from x end among at most three vertices of its own side.
lemma four_block_repeats {u : V} (K : Block G u) (h4 : K.left.card = 4)
    (h3 : ∀ x ∈ outer G u, (nbr G (outer G u) x).card = 3)
    {x : V} (hx : x ∈ K.left) :
    (secondLayer G x).card + 3 ≤ cross G (secondLayer G x) (firstLayer G x) := by
  let B := secondLayer G x
  let A := firstLayer G x
  let U := outer G u
  let W := nbr G U x
  let S := K.left.erase x ∩ B
  have hS : S ⊆ B := inter_subset_right
  have hc : S.card ≤ 3 := (card_le_card (inter_subset_left (s₂ := B))).trans
    (by rw [card_erase_of_mem hx,h4])
  have paths (w : V) (hw : w ∈ W) : 2 ≤ (nbr G S w).card := by
    have hwR := K.lr x hx hw
    obtain ⟨hwU,hxw⟩ := (mem_nbr G).mp hw
    have hmem : x ∈ nbr G U w := (mem_nbr G).mpr ⟨K.lsub hx,hxw.symm⟩
    have h2 : ((nbr G U w).erase x).card = 2 := by
      rw [card_erase_of_mem hmem,show (nbr G U w).card = 3 from h3 w hwU]
    rw [← h2]
    apply card_le_card
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    have hyL := K.rl w hwR hy
    obtain ⟨hyU,hwy⟩ := (mem_nbr G).mp hy
    have hna : ¬ G.Adj x y := fun h => Finset.disjoint_left.mp K.disj hyL
      (K.lr x hx ((mem_nbr G).mpr ⟨hyU,h⟩))
    have hyB : y ∈ B := mem_filter.mpr ⟨adj_active G hwy.symm,hne,hna,⟨w,hxw,hwy⟩⟩
    exact (mem_nbr G).mpr ⟨mem_inter.mpr ⟨mem_erase.mpr ⟨hne,hyL⟩,hyB⟩,hwy⟩
  have h6 := sum_le_sum paths
  change (∑ _w ∈ W, 2) ≤ cross G W S at h6
  have hW : W.card = 3 := h3 x (K.lsub hx)
  simp only [sum_const,Nat.nsmul_eq_mul,hW] at h6
  have hswap : cross G W S = cross G S W := cross_swap G _ _
  have hmono : cross G S W ≤ cross G S A := by
    apply sum_le_sum
    intro y _
    apply card_le_card
    intro w hw
    obtain ⟨hw,hyw⟩ := (mem_nbr G).mp hw
    exact (mem_nbr G).mpr ⟨by simpa [A,firstLayer] using ((mem_nbr G).mp hw).2,hyw⟩
  have hrest := sum_le_sum (s := B \ S)
    (fun z hz => second_parent G (mem_sdiff.mp hz).1)
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one,card_sdiff_of_subset hS] at hrest
  change B.card - S.card ≤ ∑ z ∈ B \ S, (nbr G A z).card at hrest
  have he := sum_sdiff (f := fun z => (nbr G A z).card) hS
  change (∑ z ∈ B \ S, (nbr G A z).card) + cross G S A = cross G B A at he
  change B.card + 3 ≤ cross G B A
  omega

lemma large_four_impossible (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : 130 ≤ G.edgeFinset.card) {u : V} (hu : G.degree u = 4) : False := by
  obtain ⟨R,hN,_⟩ := root_of_counts G hf hd hm hu
  have hmin := min_degree_of_large G hf hd (k := 2) (by omega)
  have h3 (x : V) (hx : x ∈ outer G u) : (nbr G (outer G u) x).card = 3 := by
    have h := outer_degree G hx
    rw [R.two x hx,outer_five G hf R hd hmin hx] at h
    omega
  obtain ⟨K,H,J,_,_,_,_,hs⟩ := three_blocks G hf R hd hmin h3
  obtain ⟨Q,hQ⟩ : ∃ Q : Block G u, Q.left.card = 4 := by
    rcases hs with h | h | h
    · exact ⟨H,h.2.1⟩
    · exact ⟨K,h.2.1⟩
    · exact ⟨K,h.2.1⟩
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < Q.left.card)
  have hlow := four_block_repeats G Q hQ h3 hx
  have hhigh := five_root_repeats G hf hd hmin hN (only_root_deficit G hf R hd hmin)
    (outer_five G hf R hd hmin (Q.lsub hx))
  omega

end
end H35

namespace Erdos934

theorem no_131_132 {n : ℕ} (G : SimpleGraph (Fin n)) (hd : ∀ v, (G.neighborSet v).ncard ≤ 5)
    (hm : G.edgeSet.ncard = 131 ∨ G.edgeSet.ncard = 132) : HasFarEdges G 3 := by
  classical
  by_contra hf
  have hdeg (v : Fin n) : G.degree v ≤ 5 := by
    simpa only [SimpleGraph.ncard_neighborSet] using hd v
  rw [edgeSet_ncard_eq_edgeFinset_card] at hm
  have hmin := H35.min_degree_of_large G hf hdeg (k := 2) (by omega)
  obtain ⟨u,hu⟩ := H35.exists_degree_four G hdeg hmin (by omega)
  exact H35.large_four_impossible G hf hdeg (by omega) hu

theorem no_130_nonregular {n : ℕ} (G : SimpleGraph (Fin n)) (hd : ∀ v, (G.neighborSet v).ncard ≤ 5)
    (hm : G.edgeSet.ncard = 130) (hirr : ∃ v, (G.neighborSet v).ncard = 4) : HasFarEdges G 3 := by
  classical
  by_contra hf
  have hdeg (v : Fin n) : G.degree v ≤ 5 := by
    simpa only [SimpleGraph.ncard_neighborSet] using hd v
  obtain ⟨u,hu⟩ := hirr
  rw [SimpleGraph.ncard_neighborSet] at hu
  rw [edgeSet_ncard_eq_edgeFinset_card] at hm
  have h := (H35.root_of_counts G hf hdeg hm.ge hu).2.2
  omega

theorem h_three_five_le_131_of_no_135
    (h135 : ∀ n (G : SimpleGraph (Fin n)), (∀ v, (G.neighborSet v).ncard ≤ 5) →
      G.edgeSet.ncard = 135 → HasFarEdges G 3) : h 3 5 ≤ 131 := by
  let P (m : ℕ) := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ 5) → m ≤ G.edgeSet.ncard → HasFarEdges G 3
  have hleast : P (h 3 5) := Nat.sInf_mem (s := {m | P m}) ⟨136, far_of_at_least_136⟩
  apply Nat.sInf_le (s := {m | P m})
  intro n G hd hm
  by_cases h136 : 136 ≤ G.edgeSet.ncard
  · exact hleast n G hd (h_three_five_le_136.trans h136)
  by_cases h1 : G.edgeSet.ncard = 135
  · exact h135 n G hd h1
  by_cases h2 : 133 ≤ G.edgeSet.ncard
  · exact no_133_134 G hd (by omega)
  · exact no_131_132 G hd (by omega)

end Erdos934

#print axioms Erdos934.no_131_132
#print axioms Erdos934.no_130_nonregular
#print axioms Erdos934.h_three_five_le_131_of_no_135
