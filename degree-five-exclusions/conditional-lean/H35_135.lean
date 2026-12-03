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
# Layer bounds for the 135-edge reduction in the `(3,5)` problem

The starting point is the supplied `H35_133.lean`, including its bound
for 136 or more edges and its loss budget at degree-four roots.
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


def nbr (S : Finset V) (x : V) : Finset V :=
  S.filter (G.Adj x)

omit [Fintype V] [DecidableEq V] in
lemma mem_nbr {S : Finset V} {x y : V} :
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
def active : Finset V := univ.filter (fun v => 0 < G.degree v)

omit [DecidableEq V] in
lemma active_mem {v : V} : v ∈ active G ↔ 0 < G.degree v := by
  simp [active]

omit [DecidableEq V] in
lemma adj_active {x y : V} (h : G.Adj x y) : x ∈ active G := by
  apply (active_mem G).mpr
  exact card_pos.mpr ⟨y, by simpa using h⟩

omit [DecidableEq V] in
private lemma active_sum :
    (∑ x ∈ active G, G.degree x) = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  exact sum_subset (subset_univ _) (by simp [active])

def firstLayer (u : V) : Finset V := G.neighborFinset u

def secondLayer (u : V) : Finset V :=
  (active G).filter (fun x => x ≠ u ∧ ¬ G.Adj u x ∧ ∃ w, G.Adj u w ∧ G.Adj w x)

def outer (u : V) : Finset V :=
  (active G).filter (fun x => 3 ≤ G.edist u x)

omit [DecidableEq V] in
lemma outer_spec {u x : V} (hx : x ∈ outer G u) :
    x ≠ u ∧ ¬ G.Adj u x ∧ ∀ w, G.Adj u w → ¬ G.Adj w x := by
  have hh := (mem_filter.mp hx).2
  refine ⟨?_, fun h => (not_lt_of_ge hh) (adj_of_near G h),
    fun w h h' => (not_lt_of_ge hh) (two_of_near G h h')⟩
  intro h
  subst x
  simp at hh

lemma layers_cover {u : V} (hu : u ∈ active G) :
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

lemma outer_second_disjoint (u : V) : Disjoint (secondLayer G u) (outer G u) := by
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

def directions (u z : V) : Finset V :=
  (nbr G (secondLayer G u) z).biUnion (nbr G (firstLayer G u))

lemma directions_cover (hf : ¬ Erdos934.HasFarEdges G 3) {u x y : V}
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
def cross (S T : Finset V) : ℕ :=
  ∑ x ∈ S, (nbr G T x).card

-- The outer-layer inequality before specializing the degree of the root.
private lemma outer_budget (hf : ¬ Erdos934.HasFarEdges G 3) {u : V} {k : ℕ}
    (hu : G.degree u = k) (hd : ∀ v, G.degree v ≤ 5)
    (hmin : ∀ v ∈ active G, 3 ≤ G.degree v) :
    let B := secondLayer G u
    let U := outer G u
    let C := cross G B (firstLayer G u)
    k * (5 * U.card) + k * (C + cross G B B + deficit G B) +
        4 * deficit G U + 24 * B.card ≤
      12 * U.card + 24 * C + k * (5 * B.card) + k * deficit G U := by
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
  let Q := ∑ x ∈ U, Qx x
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
  have hQ : Q ≤ 3 * excess := by
    dsimp only [Q, Qx, excess]
    rw [weighted_swap G, mul_sum]
    apply sum_le_sum
    intro w hw
    by_cases hr : r w ≤ 1
    · have : r w - 1 = 0 := by omega
      simp [this]
    · have hh : r w + (nbr G U w).card ≤ 5 :=
        (second_degree G (u := u) (x := w)).trans (hd w)
      exact Nat.mul_le_mul_right _ (by omega)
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
      paths x * b x + 2 * (5 - G.degree x) ≤ 6 + 4 * Qx x := by
    have hab : a x + b x = G.degree x := outer_degree G hx
    have hprod := degree_product (hmin x (mem_filter.mp hx).1) (hd x) hab
    have hweight : Qx x * b x ≤ 4 * Qx x := by
      by_cases ha : a x = 0
      · have he : nbr G B x = ∅ := card_eq_zero.mp ha
        simp [Qx, he]
      · rw [Nat.mul_comm 4]
        exact Nat.mul_le_mul_left _ (by have := hd x; omega)
    rw [hp, Nat.add_mul]
    omega
  have hsum : (∑ x ∈ U, paths x * b x) + 2 * D ≤ 6 * U.card + 4 * Q := by
    dsimp only [D, deficit, Q]
    rw [mul_sum U _ 2, ← sum_add_distrib, mul_sum U _ 4]
    calc
      _ ≤ ∑ x ∈ U, (6 + 4 * Qx x) := sum_le_sum hterm
      _ = _ := by simp [sum_add_distrib, Nat.mul_comm 6]
  -- The internal incidences cancel using the degree sum on U.
  have htotal := congrArg (fun m : ℕ => k * m) hL
  have hcapacity := Nat.mul_le_mul_left k hP
  change k * (5 * U.card) + k * (C + cross G B B + deficit G B) +
      4 * D + 24 * B.card ≤ 12 * U.card + 24 * C + k * (5 * B.card) + k * D
  simp only [Nat.mul_add] at htotal hcapacity ⊢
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

private lemma second_card_le_cross (u : V) :
    (secondLayer G u).card ≤ cross G (secondLayer G u) (firstLayer G u) := by
  unfold cross
  rw [card_eq_sum_ones]
  exact sum_le_sum (fun _ hw => second_parent G hw)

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

omit [Fintype V] [DecidableEq V] in
/-- Twice the edge count of the graph induced on a vertex finset. -/
theorem internal_handshake (S : Finset V) :
    cross G S S = 2 * (G.induce (S : Set V)).edgeFinset.card := by
  have hdeg (v : S) : (G.induce (S : Set V)).degree v = (nbr G S v).card := by
    rw [← card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun x _ => x.val)
    · intro x hx
      exact (mem_nbr G).mpr ⟨x.property, (by simpa using hx : (G.induce (S : Set V)).Adj v x)⟩
    · intro x _ y _ h
      exact Subtype.ext h
    · intro y hy
      refine ⟨⟨y, ((mem_nbr G).mp hy).1⟩, ?_, rfl⟩
      rw [mem_neighborFinset]
      exact ((mem_nbr G).mp hy).2
  rw [← (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges]
  simp_rw [hdeg]
  exact (Finset.sum_attach S (fun v => (nbr G S v).card)).symm

theorem regular_of_large (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : 135 ≤ G.edgeFinset.card) :
    ∀ v ∈ active G, G.degree v = 5 := by
  have hmin := min_degree_of_large G hf hd (k := 2) (by omega)
  have hs := degree_deficit_sum G hd (active G)
  rw [active_sum G] at hs
  intro v hv
  have hv4 := hmin v hv
  have hv5 := hd v
  by_contra hn
  have hb := degree_four_loss_budget G hf (show G.degree v = 4 by omega) hd hmin
  dsimp only at hb
  omega

lemma first_saturated (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : 135 ≤ G.edgeFinset.card)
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
  have hr := regular_of_large G hf hd hm
  have hzero : deficit G U = 0 := by
    apply sum_eq_zero
    intro x hx
    rw [hr x (mem_filter.mp hx).1]
    decide
  have hpar : cross G A A + cross G A B = 20 := by
    have hs (v : V) (hv : v ∈ A) : (nbr G A v).card + (nbr G B v).card = 4 := by
      have huv : G.Adj u v := by simpa [A, firstLayer] using hv
      have dis : Disjoint (nbr G A v) (nbr G B v) := by
        apply Finset.disjoint_left.mpr
        intro w hw hw'
        exact (mem_filter.mp ((mem_nbr G).mp hw').1).2.2.1
          (by simpa [A, firstLayer] using ((mem_nbr G).mp hw).1)
      have he : nbr G A v ∪ nbr G B v = (G.neighborFinset v).erase u := by
        ext w
        simp only [mem_union, mem_nbr, mem_erase, mem_neighborFinset]
        constructor
        · rintro (⟨hw, hvw⟩ | ⟨hw, hvw⟩)
          · exact ⟨(show G.Adj u w by simpa [A, firstLayer] using hw).ne.symm, hvw⟩
          · exact ⟨(mem_filter.mp hw).2.1, hvw⟩
        · rintro ⟨hne, hvw⟩
          by_cases ha : G.Adj u w
          · exact Or.inl ⟨by simpa [A,firstLayer] using ha, hvw⟩
          · exact Or.inr ⟨mem_filter.mpr ⟨adj_active G hvw.symm, hne, ha, v, huv, hvw⟩, hvw⟩
      rw [← card_union_of_disjoint dis, he, card_erase_of_mem (by simpa using huv.symm),
        card_neighborFinset_eq_degree, hr v (adj_active G huv.symm)]
    simp only [cross, ← sum_add_distrib, sum_congr rfl hs, sum_const, Nat.nsmul_eq_mul, hA]
  have evenA := internal_handshake G A
  have hswap : cross G B A = cross G A B := cross_swap G B A
  have hCe : cross G B A = 20 := by omega
  have hcap (v : V) (hv : v ∈ A) :
      insert u (nbr G B v) ⊆ G.neighborFinset v ∧
        (insert u (nbr G B v)).card = (nbr G B v).card + 1 := by
    have huv : G.Adj u v := by simpa [A, firstLayer] using hv
    have hn : u ∉ nbr G B v := fun h => (mem_filter.mp ((mem_nbr G).mp h).1).2.1 rfl
    exact ⟨insert_subset (by simpa using huv.symm) (nbr_subset G), card_insert_of_notMem hn⟩
  have hc (v : V) (hv : v ∈ A) : (nbr G B v).card ≤ 4 := by
    obtain ⟨hs, he⟩ := hcap v hv
    have h := card_le_card hs
    rw [he, card_neighborFinset_eq_degree] at h
    have := hd v
    omega
  have hs : (∑ v ∈ A, (nbr G B v).card) = ∑ _v ∈ A, 4 := by
    rw [cross_swap G, ← cross, hCe]
    simp [hA]
  intro v hv
  have he : (nbr G B v).card = 4 := by
    by_contra hne
    have hlt := sum_lt_sum hc ⟨v, hv, lt_of_le_of_ne (hc v hv) hne⟩
    omega
  obtain ⟨hsub, hcard⟩ := hcap v hv
  have hle := card_le_card hsub
  rw [hcard, he, card_neighborFinset_eq_degree] at hle
  have hdeg : G.degree v = 5 := le_antisymm (hd v) hle
  refine ⟨he, hdeg, (eq_of_subset_of_card_le hsub ?_).symm⟩
  rw [hcard, he, card_neighborFinset_eq_degree, hdeg]

private lemma saturated_regular (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : 136 ≤ G.edgeFinset.card) :
    ∀ x ∈ active G, G.degree x = 5 := by
  obtain ⟨u, hu⟩ := exists_degree_five G hf hd (by omega)
  have step {a b : V} (ha : G.degree a = 5) (hab : G.Adj a b) : G.degree b = 5 :=
    (first_saturated G hf hd (by omega) ha b (by simpa [firstLayer] using hab)).2.1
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
      _ = ∑ _v ∈ A, 4 := sum_congr rfl (fun v hv => (first_saturated G hf hd (by omega) hu v hv).1)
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

theorem no_triangle (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : 135 ≤ G.edgeFinset.card)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c := by
  have ha := regular_of_large G hf hd hm a (adj_active G hab)
  intro hbc
  have hc : c ∈ G.neighborFinset b := by simpa using hbc
  rw [(first_saturated G hf hd (by omega) ha b (by simpa [firstLayer] using hab)).2.2] at hc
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
      fun h => no_triangle G hf hd (by omega) hax h hbx.symm, ⟨x, hax, hbx.symm⟩⟩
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
      fun h => no_triangle G hf hd (by omega) hvq' h hqz, ⟨q, hvq', hqz⟩⟩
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
  have hT : T.card = 4 := (first_saturated G hf hd (by omega) hu v hv).1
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
      exact no_triangle G hf hd (by omega) ((mem_nbr G).mp hwt).2 ((mem_nbr G).mp hzt).2 hwz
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

-- The two-element direction classes cannot partition five directions under these bounds.
omit [Fintype V] in
private lemma direction_partition_impossible (A U : Finset V) (D : V → Finset V)
    (hA : A.card = 5)
    (htype : ∀ x ∈ U, (D x).card = 2 ∨ (D x).card = 3)
    (hdeg : ∀ x ∈ U, (D x).card + (nbr G U x).card = 5)
    (hsubset : ∀ x, D x ⊆ A)
    (hcomp : ∀ x ∈ U, ∀ y ∈ nbr G U x, ∀ v, v ∈ D y ↔ v ∈ A ∧ v ∉ D x)
    (hsum : ∀ x ∈ U, ∀ y ∈ nbr G U x, (D x).card + (D y).card = 5)
    (hcommon : ∀ {p q y z}, p ≠ q → G.Adj p y → G.Adj q y → G.Adj p z → G.Adj q z → y = z)
    (hwindow : ∀ v ∈ A,
      let w := (U.filter (fun x => v ∈ D x)).card
      let n := (U.filter (fun x => (D x).card = 3)).card
      4 + 2*w ≤ 2*n ∧ 2*n ≤ 6 + 2*w) : False := by
  classical
  let X := U.filter (fun x => (D x).card = 2)
  let Y := U.filter (fun x => (D x).card = 3)
  have hXY : X ⊆ U := filter_subset _ _
  have hYU : Y ⊆ U := filter_subset _ _
  have hdx (x : V) (hx : x ∈ X) : (nbr G U x).card = 3 := by
    have h := hdeg x (hXY hx)
    have h' := (mem_filter.mp hx).2
    omega
  have hdy (y : V) (hy : y ∈ Y) : (nbr G U y).card = 2 := by
    have h := hdeg y (hYU hy)
    have h' := (mem_filter.mp hy).2
    omega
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
    exact hyz (hcommon hpq (ha y p hny hp) (ha y q hny hq)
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
    have hwin := hwindow v hv
    change 4 ≤ S.card ∧ S.card ≤ 6
    change 4 + 2*W.card ≤ 2*Y.card ∧ 2*Y.card ≤ 6 + 2*W.card at hwin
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
  apply direction_partition_impossible G A U D hA htype
    (fun x hx => outer_degree_directions G hf hd hm hu hx) hsubset hcomp hsum
    (fun hpq hpy hqy hpz hqz => common_unique G hf hd hm hpq hpy hqy hpz hqz)
  intro v hv
  obtain ⟨hl,hh⟩ := tight_direction_count G hf hd hm hu hv hI
  change 15 ≤ (U.filter (fun x => v ∈ D x)).card at hl
  change (U.filter (fun x => v ∈ D x)).card ≤ 16 at hh
  change 4 + 2*((U.filter (fun x => v ∈ D x)).card) ≤ 2*Y.card ∧
    2*Y.card ≤ 6 + 2*((U.filter (fun x => v ∈ D x)).card)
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

theorem h_three_five_le_136 : h 3 5 ≤ 136 := by
  unfold h
  apply Nat.sInf_le
  intro n G hd hm
  by_contra hf
  have hb := edgeSet_bound G hd hf
  omega

theorem no_133_134 {n : ℕ} (G : SimpleGraph (Fin n)) (hd : ∀ v, (G.neighborSet v).ncard ≤ 5)
    (hm : G.edgeSet.ncard = 133 ∨ G.edgeSet.ncard = 134) : HasFarEdges G 3 := by
  classical
  by_contra hf
  have hdeg (v : Fin n) : G.degree v ≤ 5 := by
    simpa only [SimpleGraph.ncard_neighborSet] using hd v
  rw [edgeSet_ncard_eq_edgeFinset_card] at hm
  exact H35.edge_count_133_134_impossible G hf hdeg hm

theorem h_three_five_le_133_of_no_135
    (h135 : ∀ n (G : SimpleGraph (Fin n)), (∀ v, (G.neighborSet v).ncard ≤ 5) →
      G.edgeSet.ncard = 135 → HasFarEdges G 3) : h 3 5 ≤ 133 := by
  unfold h
  apply Nat.sInf_le
  intro n G hd hm
  by_contra hf
  have hb := edgeSet_bound G hd hf
  apply hf
  by_cases hm135 : G.edgeSet.ncard = 135
  · exact h135 n G hd hm135
  · exact no_133_134 G hd (by omega)

end Erdos934

#print axioms Erdos934.h_three_five_le_136
#print axioms Erdos934.no_133_134
#print axioms Erdos934.h_three_five_le_133_of_no_135

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The extra parent incidences in the second layer. -/
def B (u : V) := ∑ w ∈ secondLayer G u, ((nbr G (firstLayer G u) w).card - 1)

/-- The number of undirected edges internal to the second layer. -/
def I (u : V) := (G.induce (secondLayer G u : Set V)).edgeFinset.card

def a (u x : V) := (nbr G (secondLayer G u) x).card
def q (u x : V) := ∑ w ∈ nbr G (secondLayer G u) x, ((nbr G (firstLayer G u) w).card - 1)
def b (u x : V) := (nbr G (outer G u) x).card
def weight (u x : V) := a G u x + q G u x

theorem active_card_135 (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135) :
    (active G).card = 54 := by
  have hr := regular_of_large G hf hd hm.ge
  have hs := active_sum G
  rw [Finset.sum_congr rfl hr, sum_const, Nat.nsmul_eq_mul] at hs
  omega

theorem parent_excess (u : V) : B G u + (secondLayer G u).card =
    cross G (secondLayer G u) (firstLayer G u) := by
  unfold B cross
  rw [card_eq_sum_ones, ← sum_add_distrib]
  exact sum_congr rfl (fun w hw => Nat.sub_add_cancel (second_parent G hw))

theorem weight_paths (u x : V) : weight G u x =
    ∑ w ∈ nbr G (secondLayer G u) x, (nbr G (firstLayer G u) w).card := by
  unfold weight a q
  rw [card_eq_sum_ones, ← sum_add_distrib]
  apply sum_congr rfl
  intro w hw
  have := second_parent G ((mem_nbr G).mp hw).1
  omega

theorem weight_cover (hf : ¬ Erdos934.HasFarEdges G 3) {u x y : V}
    (hu : G.degree u = 5) (hx : x ∈ outer G u) (hy : y ∈ outer G u) (hxy : G.Adj x y) :
    5 ≤ weight G u x + weight G u y := by
  rw [weight_paths, weight_paths]
  exact (show (firstLayer G u).card = 5 from hu) ▸ outer_edge_paths G hf hx hy hxy

theorem outer_weight_sum (u : V) :
    (∑ x ∈ outer G u, ∑ y ∈ nbr G (outer G u) x, (weight G u x + weight G u y)) =
      2 * ∑ x ∈ outer G u, weight G u x * b G u x := by
  simp only [sum_add_distrib, weighted_swap G, sum_const, Nat.nsmul_eq_mul, b, two_mul]
  simp only [Nat.mul_comm]

theorem q_le_B (u x : V) : q G u x ≤ B G u :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

theorem sum_q_le (hd : ∀ v, G.degree v ≤ 5) (u : V) :
    (∑ x ∈ outer G u, q G u x) ≤ 3 * B G u := by
  unfold q B
  rw [weighted_swap G, mul_sum]
  apply sum_le_sum
  intro w _
  by_cases hr : (nbr G (firstLayer G u) w).card ≤ 1
  · simp [Nat.sub_eq_zero_of_le hr]
  · have hh := (second_degree G (u := u) (x := w)).trans (hd w)
    exact Nat.mul_le_mul_right _ (by omega)

theorem root_counts (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u : V} (hu : G.degree u = 5) :
    (secondLayer G u).card + B G u = 20 ∧
    (outer G u).card = 28 + B G u ∧
    cross G (outer G u) (secondLayer G u) + 5 * B G u + 2 * I G u = 80 ∧
    cross G (outer G u) (outer G u) = 60 + 10 * B G u + 2 * I G u ∧
    14 * B G u + 10 * I G u ≤ 36 := by
  let F := firstLayer G u
  let T := secondLayer G u
  let U := outer G u
  have hr := regular_of_large G hf hd hm.ge
  have hF : F.card = 5 := hu
  have hC : cross G T F = 20 := by
    rw [cross, cross_swap G T F, sum_congr rfl
      (fun v hv => (first_saturated G hf hd hm.ge hu v hv).1)]
    simp [show (firstLayer G u).card = 5 from hu]
  have hN := count_active G ((active_mem G).mpr (by omega : 0 < G.degree u))
  rw [active_card_135 G hf hd hm] at hN
  change 54 = 1 + F.card + T.card + U.card at hN
  have hB : B G u + T.card = cross G T F := parent_excess G u
  have hI : cross G T T = 2 * I G u := internal_handshake G T
  have hP : cross G T F + cross G T U + cross G T T = 5 * T.card := by
    simp only [cross, ← sum_add_distrib]
    calc
      _ = ∑ _w ∈ T, 5 := sum_congr rfl (fun w hw =>
        (second_degree_eq G hw).trans (hr w (mem_filter.mp hw).1))
      _ = _ := by simp [Nat.mul_comm]
  have hL : cross G U T + cross G U U = 5 * U.card := by
    simp only [cross, ← sum_add_distrib]
    calc
      _ = ∑ _x ∈ U, 5 := sum_congr rfl (fun x hx =>
        (outer_degree G hx).trans (hr x (mem_filter.mp hx).1))
      _ = _ := by simp [Nat.mul_comm]
  have hswap : cross G U T = cross G T U := cross_swap G U T
  have hD : deficit G U = 0 := by
    apply sum_eq_zero
    intro x hx
    rw [hr x (mem_filter.mp hx).1]
    decide
  have hO := outer_bound G hf hu hd (fun v hv => by rw [hr v hv]; decide)
  change 13 * U.card + cross G T F + 5 * cross G T T ≤ 20 * cross G T F + T.card + deficit G U at hO
  change T.card + B G u = 20 ∧ U.card = _ ∧ cross G U T + _ + _ = 80 ∧ cross G U U = _ ∧ _
  omega

private lemma weight_term {a b q : ℕ} (h : a + b = 5) (hq : q ≤ 2) :
    (a + q) * b ≤ 6 + 3*q := by
  have : a ≤ 5 := by omega
  obtain rfl : b = 5-a := by omega
  interval_cases a <;> norm_num <;> omega

/-- The sharpened budget gives both individual bounds and the bound at a square. -/
theorem root_budget_135 (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u : V} (hu : G.degree u = 5) : 10 * B G u + 5 * I G u ≤ 18 := by
  obtain ⟨_, hn, _, hL, hrough⟩ := root_counts G hf hd hm hu
  let U := outer G u
  have hc : 5 * cross G U U ≤ 2 * ∑ x ∈ U, weight G u x * b G u x := by
    rw [← outer_weight_sum]
    unfold cross
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    rw [Nat.mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun y hy => weight_cover G hf hu hx ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy).2)
  have ht : (∑ x ∈ U, weight G u x * b G u x) ≤ ∑ x ∈ U, (6 + 3 * q G u x) := by
    apply sum_le_sum
    intro x hx
    have hdeg := (outer_degree G hx).trans (regular_of_large G hf hd hm.ge x (mem_filter.mp hx).1)
    exact weight_term hdeg ((q_le_B G u x).trans (by omega))
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, ← mul_sum] at ht
  have hQ := sum_q_le G hd u
  dsimp only [U] at hc ht
  omega


/-- A square through `u`: `z` is the opposite vertex and `P` is the unordered
pair of intervening vertices. This counts neither orientations nor choices of start. -/
def SquareAt (u z : V) (P : Finset V) : Prop :=
  z ≠ u ∧ P.card = 2 ∧ ∀ v ∈ P, G.Adj u v ∧ G.Adj z v

private lemma square_parents (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u z : V} {P : Finset V} (h : SquareAt G u z P) :
    z ∈ secondLayer G u ∧ P ⊆ nbr G (firstLayer G u) z ∧ G.degree u = 5 := by
  obtain ⟨hne,h2,hpath⟩ := h
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨huv,hzv⟩ := hpath v hv
  refine ⟨mem_filter.mpr ⟨adj_active G hzv, hne, ?_, v, huv, hzv.symm⟩, ?_,
    regular_of_large G hf hd hm.ge u (adj_active G huv)⟩
  · exact no_triangle G hf hd hm.ge huv.symm hzv.symm
  · intro w hw
    obtain ⟨huw,hzw⟩ := hpath w hw
    exact (mem_nbr G).mpr ⟨by simpa [firstLayer] using huw, hzw⟩

/-- Any two square descriptions sharing a vertex agree after taking it as root. -/
theorem squares_vertex_disjoint (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u z z' : V} {P P' : Finset V} (h : SquareAt G u z P) (h' : SquareAt G u z' P') :
    z = z' ∧ P = P' := by
  obtain ⟨hz,hP,hu⟩ := square_parents G hf hd hm h
  obtain ⟨hz',hP',_⟩ := square_parents G hf hd hm h'
  have hB := root_budget_135 G hf hd hm hu
  let r := fun w => (nbr G (firstLayer G u) w).card - 1
  have hr : 1 ≤ r z := by have := card_le_card hP; have := h.2.1; dsimp [r]; omega
  have hr' : 1 ≤ r z' := by have := card_le_card hP'; have := h'.2.1; dsimp [r]; omega
  have he : z = z' := by
    by_contra hn
    have hs : ({z,z'} : Finset V) ⊆ secondLayer G u := insert_subset hz (singleton_subset_iff.mpr hz')
    have hle : (∑ w ∈ ({z,z'} : Finset V), r w) ≤ B G u :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
    simp [hn] at hle
    omega
  subst z'
  have hle : r z ≤ B G u := single_le_sum (f := r) (fun _ _ => Nat.zero_le _) hz
  dsimp only [r] at hle
  have hp := h.2.1
  have hp' := h'.2.1
  exact ⟨rfl, (eq_of_subset_of_card_le hP (by omega)).trans (eq_of_subset_of_card_le hP' (by omega)).symm⟩

theorem no_K23 (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u z : V} (hne : z ≠ u) : (nbr G (firstLayer G u) z).card ≤ 2 := by
  by_contra! h
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (nbr G (firstLayer G u) z).card)
  obtain ⟨hv,hzv⟩ := (mem_nbr G).mp hv
  have huv : G.Adj u v := by simpa [firstLayer] using hv
  have hu := regular_of_large G hf hd hm.ge u (adj_active G huv)
  have hz : z ∈ secondLayer G u := mem_filter.mpr ⟨adj_active G hzv, hne,
    no_triangle G hf hd hm.ge huv.symm hzv.symm, v, huv, hzv.symm⟩
  have hle : (nbr G (firstLayer G u) z).card - 1 ≤ B G u :=
    single_le_sum (f := fun w => (nbr G (firstLayer G u) w).card - 1) (fun _ _ => Nat.zero_le _) hz
  have hb := root_budget_135 G hf hd hm hu
  omega

theorem outer_has_parent (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u x : V} (hu : G.degree u = 5) (hx : x ∈ outer G u) : 1 ≤ a G u x := by
  by_contra! hn
  have hzero : nbr G (secondLayer G u) x = ∅ := card_eq_zero.mp (by change a G u x = 0; omega)
  have hw : weight G u x = 0 := by simp [weight_paths, hzero]
  have hB := root_budget_135 G hf hd hm hu
  have hQ := sum_q_le G hd u
  have hab := (outer_degree G hx).trans (regular_of_large G hf hd hm.ge x (mem_filter.mp hx).1)
  rw [hzero, card_empty, zero_add] at hab
  have hle : (nbr G (outer G u) x).card ≤ ∑ y ∈ nbr G (outer G u) x, q G u y := by
    rw [card_eq_sum_ones]
    apply sum_le_sum
    intro y hy
    obtain ⟨hy',hxy⟩ := (mem_nbr G).mp hy
    have hc := weight_cover G hf hu hx hy' hxy
    rw [hw, zero_add, weight] at hc
    have hb : 0 < (nbr G (outer G u) y).card := card_pos.mpr ⟨x, (mem_nbr G).mpr ⟨hx,hxy.symm⟩⟩
    have hay := outer_degree G hy'
    change a G u y + _ = _ at hay
    have := hd y
    omega
  have hsub : (∑ y ∈ nbr G (outer G u) x, q G u y) ≤ ∑ y ∈ outer G u, q G u y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  omega

/-- Totals used in the exact loss identity. Edges of the outer layer are
counted twice in `twiceSlack` so division is unnecessary. -/
def loss (u x : V) := 6 - a G u x * b G u x
def twiceSlack (u : V) := ∑ x ∈ outer G u, ∑ y ∈ nbr G (outer G u) x,
  (weight G u x + weight G u y - 5)

theorem slack_identity (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u : V} (hu : G.degree u = 5) :
    2 * (∑ x ∈ outer G u, loss G u x) + twiceSlack G u +
      38 * B G u + 10 * I G u =
    36 + 2 * ∑ x ∈ outer G u, q G u x * b G u x := by
  let U := outer G u
  have hs : twiceSlack G u + 5 * cross G U U = 2 * ∑ x ∈ U, weight G u x * b G u x := by
    rw [← outer_weight_sum]
    unfold twiceSlack cross
    rw [mul_sum]
    change (∑ x ∈ U, _) + (∑ x ∈ U, _) = _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rw [Nat.mul_comm 5, ← Nat.nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun y hy => Nat.sub_add_cancel
      (weight_cover G hf hu hx ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy).2)
  have hl : (∑ x ∈ U, loss G u x) + (∑ x ∈ U, a G u x * b G u x) = U.card * 6 := by
    rw [← sum_add_distrib, ← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro x hx
    have hab : a G u x + b G u x = 5 :=
      (outer_degree G hx).trans (regular_of_large G hf hd hm.ge x (mem_filter.mp hx).1)
    have := @weight_term (a G u x) (b G u x) 0 hab (by decide)
    simp only [Nat.add_zero, Nat.mul_zero] at this
    exact Nat.sub_add_cancel this
  simp only [weight, Nat.add_mul, sum_add_distrib] at hs
  obtain ⟨_,hn,_,hL,_⟩ := root_counts G hf hd hm hu
  dsimp only [U] at hs hl
  omega

end
end H35
#print axioms H35.root_budget_135
#print axioms H35.squares_vertex_disjoint
#print axioms H35.outer_has_parent
#print axioms H35.slack_identity

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def level (u : V) (j : ℕ) := (outer G u).filter (fun x => a G u x = j)
def nj (u : V) (j : ℕ) := (level G u j).card

theorem ab_eq (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u x : V} (hx : x ∈ outer G u) : a G u x + b G u x = 5 :=
  (outer_degree G hx).trans (regular_of_large G hf hd hm.ge x (mem_filter.mp hx).1)

private theorem five_sum (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u : V} (hu : G.degree u = 5) (f : ℕ → ℕ) :
    (∑ x ∈ outer G u, f (a G u x)) =
      nj G u 1 * f 1 + nj G u 2 * f 2 + nj G u 3 * f 3 + nj G u 4 * f 4 + nj G u 5 * f 5 := by
  let U := outer G u
  have hmem (x : V) (hx : x ∈ U) : a G u x ∈ range 6 := by
    rw [mem_range]
    have := ab_eq G hf hd hm hx
    omega
  have h0 : nj G u 0 = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx',he⟩ := mem_filter.mp hx
    have h := outer_has_parent G hf hd hm hu hx'
    omega
  rw [← sum_fiberwise_of_maps_to hmem (fun x => f (a G u x))]
  have hterm (j : ℕ) :
      (∑ x ∈ U.filter (fun x => a G u x = j), f (a G u x)) = nj G u j * f j := by
    rw [sum_congr rfl (g := fun _ => f j) (fun x hx => congrArg f (mem_filter.mp hx).2)]
    simp [nj,level,U]
  simp only [hterm, sum_range_succ, sum_range_zero, zero_add, h0, zero_mul]

theorem outer_histogram (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u : V} (hu : G.degree u = 5) :
    let n := nj G u
    n 1 + n 2 + n 3 + n 4 + n 5 = 28 + B G u ∧
    n 1 + 2*n 2 + 3*n 3 + 4*n 4 + 5*n 5 + 5*B G u + 2*I G u = 80 ∧
    (∑ x ∈ outer G u, loss G u x) = 2*n 1 + 2*n 4 + 6*n 5 := by
  obtain ⟨_,hn,hP,_,_⟩ := root_counts G hf hd hm hu
  have hn' := five_sum G hf hd hm hu (fun _ => 1)
  have hP' := five_sum G hf hd hm hu id
  have hD := five_sum G hf hd hm hu (fun j => 6-j*(5-j))
  simp only [sum_const, Nat.nsmul_eq_mul, Nat.mul_one] at hn'
  change (∑ x ∈ outer G u, a G u x) + _ + _ = 80 at hP
  have hl : (∑ x ∈ outer G u, loss G u x) = ∑ x ∈ outer G u, (6-a G u x*(5-a G u x)) := by
    apply sum_congr rfl
    intro x hx
    have he := ab_eq G hf hd hm hx
    simp only [loss, show 5 - a G u x = b G u x by omega]
  dsimp only at hP' hD ⊢
  norm_num at hD
  simp only [id_eq, Nat.mul_one] at hP'
  omega

theorem weight_of_B_zero {u : V} (hb : B G u = 0) (x : V) :
    weight G u x = a G u x := by
  have h := q_le_B G u x
  unfold weight
  omega

theorem free_budget (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u : V} (hu : G.degree u = 5) (hb : B G u = 0) :
    4*nj G u 1 + 4*nj G u 4 + 12*nj G u 5 + twiceSlack G u + 10*I G u = 36 := by
  have h := slack_identity G hf hd hm hu
  have hq (x : V) : q G u x = 0 := Nat.eq_zero_of_le_zero (hb ▸ q_le_B G u x)
  simp only [hq, zero_mul, sum_const_zero, hb, Nat.mul_zero] at h
  have hh := (outer_histogram G hf hd hm hu).2.2
  omega

theorem stars_bound (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u : V} (hu : G.degree u = 5) (hb : B G u = 0) : 4 * nj G u 1 ≤ nj G u 4 := by
  let U := outer G u
  let X := level G u 1
  let Y := level G u 4
  have ht (x : V) (hx : x ∈ X) : ∀ y ∈ nbr G U x, y ∈ Y := by
    obtain ⟨hxu,hax⟩ := mem_filter.mp hx
    intro y hy
    obtain ⟨hyu,hxy⟩ := (mem_nbr G).mp hy
    have h := weight_cover G hf hu hxu hyu hxy
    simp only [weight_of_B_zero G hb] at h
    have hdg := ab_eq G hf hd hm hyu
    have hpos : 0 < b G u y := card_pos.mpr ⟨x, (mem_nbr G).mpr ⟨hxu,hxy.symm⟩⟩
    exact mem_filter.mpr ⟨hyu, by omega⟩
  have hX : cross G X Y = X.card * 4 := by
    apply cross_of_full G (filter_subset _ _) _ ht
    intro x hx
    obtain ⟨hx',ha⟩ := mem_filter.mp hx
    have he := ab_eq G hf hd hm hx'
    change b G u x = 4
    omega
  have hY : cross G Y X ≤ Y.card := by
    unfold cross
    rw [card_eq_sum_ones Y]
    apply sum_le_sum
    intro y hy
    obtain ⟨hy',ha⟩ := mem_filter.mp hy
    have he := ab_eq G hf hd hm hy'
    have hs : nbr G X y ⊆ nbr G U y := by
      intro x hx
      exact (mem_nbr G).mpr ⟨(mem_filter.mp ((mem_nbr G).mp hx).1).1, ((mem_nbr G).mp hx).2⟩
    have hle : (nbr G X y).card ≤ b G u y := card_le_card hs
    omega
  have hs : cross G X Y = cross G Y X := cross_swap G X Y
  change 4*X.card ≤ Y.card
  omega

/-- The two scalar cases underlying the four families at a root with I=3. -/
theorem I_three_histogram (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u : V} (hu : G.degree u = 5) (hi : I G u = 3) :
    B G u = 0 ∧ nj G u 1 = 0 ∧ nj G u 5 = 0 ∧
    ((nj G u 2 = 10 ∧ nj G u 3 = 18 ∧ nj G u 4 = 0 ∧ twiceSlack G u = 6) ∨
     (nj G u 2 = 11 ∧ nj G u 3 = 16 ∧ nj G u 4 = 1 ∧ twiceSlack G u = 2)) := by
  have hB := root_budget_135 G hf hd hm hu
  have hb : B G u = 0 := by omega
  have hs := stars_bound G hf hd hm hu hb
  obtain ⟨hn,hP,_⟩ := outer_histogram G hf hd hm hu
  have h := free_budget G hf hd hm hu hb
  omega

end
end H35
#print axioms H35.I_three_histogram

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def incidence (u v : V) := cross G (nbr G (secondLayer G u) v) (secondLayer G u)

theorem parents_of_B_zero {u w : V} (hb : B G u = 0) (hw : w ∈ secondLayer G u) :
    (nbr G (firstLayer G u) w).card = 1 := by
  have h : (nbr G (firstLayer G u) w).card - 1 ≤ B G u :=
    single_le_sum (f := fun w => (nbr G (firstLayer G u) w).card - 1) (fun _ _ => Nat.zero_le _) hw
  have := second_parent G hw
  omega

theorem free_common_unique (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    (hB : ∀ v, B G v = 0) {a b x y : V} (hab : a ≠ b) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hby : G.Adj b y) : x = y := by
  have hb : b ∈ secondLayer G a :=
    mem_filter.mpr ⟨adj_active G hbx, Ne.symm hab,
      fun h => no_triangle G hf hd hm.ge hax h hbx.symm, ⟨x, hax, hbx.symm⟩⟩
  have hn (z : V) (haz : G.Adj a z) (hbz : G.Adj b z) :
      z ∈ nbr G (firstLayer G a) b :=
    (mem_nbr G).mpr ⟨by simpa [firstLayer] using haz, hbz⟩
  have h := parents_of_B_zero G (hB a) hb
  obtain ⟨z, hz⟩ := card_eq_one.mp h
  have hx := hn x hax hbx
  have hy := hn y hay hby
  rw [hz, mem_singleton] at hx hy
  exact hx.trans hy.symm

theorem free_directions_card (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135) (hB : ∀ v, B G v = 0)
    {u z : V} (hz : z ∈ outer G u) :
    (directions G u z).card = (nbr G (secondLayer G u) z).card := by
  unfold directions
  rw [card_biUnion]
  · rw [card_eq_sum_ones]
    exact sum_congr rfl (fun w hw => parents_of_B_zero G (hB u)
      ((mem_nbr G).mp hw).1)
  · intro w hw w' hw' hne
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    have hvz : v ≠ z := by
      intro h
      subst v
      exact (outer_spec G hz).2.1 (by simpa [firstLayer] using ((mem_nbr G).mp hv).1)
    exact hne (free_common_unique G hf hd hm hB hvz ((mem_nbr G).mp hv).2.symm
      ((mem_nbr G).mp hw).2 ((mem_nbr G).mp hv').2.symm ((mem_nbr G).mp hw').2)


theorem incidence_sum_free {u : V} (hb : B G u = 0) :
    (∑ v ∈ firstLayer G u, incidence G u v) = 2 * I G u := by
  unfold incidence cross
  rw [weighted_swap G]
  calc
    _ = cross G (secondLayer G u) (secondLayer G u) := by
      apply sum_congr rfl
      intro w hw
      rw [parents_of_B_zero G hb hw, one_mul]
    _ = _ := internal_handshake G _

theorem free_direction_count (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135) (hB : ∀ v, B G v = 0)
    {u v : V} (hu : G.degree u = 5) (hv : v ∈ firstLayer G u) :
    ((outer G u).filter (fun x => v ∈ directions G u x)).card + incidence G u v = 16 := by
  let B := secondLayer G u
  let U := outer G u
  let T := nbr G B v
  let W := U.filter (fun x => v ∈ directions G u x)
  let f := fun w => (nbr G B w).card
  have hT : T.card = 4 := (first_saturated G hf hd hm.ge hu v hv).1
  have hsub : T ⊆ B := filter_subset _ _
  have hP : cross G T U + (∑ w ∈ T, f w) = 16 := by
    simp only [cross, ← sum_add_distrib]
    calc
      _ = ∑ _w ∈ T, 4 := by
        apply sum_congr rfl
        intro x hx
        have he := second_degree_eq G (hsub hx)
        have hp := parents_of_B_zero G (hB u) (hsub hx)
        have hr := regular_of_large G hf hd hm.ge x (mem_filter.mp (hsub hx)).1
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
      exact free_common_unique G hf hd hm hB hvx ((mem_nbr G).mp ((mem_nbr G).mp hz').1).2
        ((mem_nbr G).mp hz').2 ((mem_nbr G).mp ((mem_nbr G).mp hy).1).2 ((mem_nbr G).mp hy).2
    · rw [ite_eq_right hv', eq_comm, card_eq_zero]
      exact eq_empty_iff_forall_notMem.mpr fun y hy => hv' (hmem.mpr ⟨y,hy⟩)
  have hswap : cross G U T = cross G T U := cross_swap G U T
  change W.card + (∑ w ∈ T, f w) = 16
  omega

theorem disjoint_if_I_zero (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    (hzero : ∀ v, I G v = 0)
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
      fun h => no_triangle G hf hd hm.ge hvq' h hqz, ⟨q, hvq', hqz⟩⟩
  have hle : cross G (secondLayer G v) (secondLayer G v) = 2 * I G v := internal_handshake G _
  have hge := internal_two G (hs x w hx hw hvw) (hs y w' hy hw' hvw') hxy
  have := hzero v
  omega


private theorem balance_levels (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u : V} (hc : ∀ x ∈ outer G u, ∀ y ∈ nbr G (outer G u) x, a G u x + a G u y = 5)
    {j k : ℕ} (hjk : j+k=5) : k * nj G u j = j * nj G u k := by
  let U := outer G u
  have he (i l : ℕ) (hil : i+l=5) :
      cross G (level G u i) (level G u l) = (level G u i).card * l := by
    apply cross_of_full G (U := U) (filter_subset _ _)
    · intro x hx
      obtain ⟨hx',ha⟩ := mem_filter.mp hx
      have := ab_eq G hf hd hm hx'
      change b G u x = l
      omega
    · intro x hx y hy
      obtain ⟨hx',ha⟩ := mem_filter.mp hx
      have := hc x hx' y hy
      exact mem_filter.mpr ⟨((mem_nbr G).mp hy).1, by omega⟩
  have hswap : cross G (level G u j) (level G u k) = cross G (level G u k) (level G u j) :=
    cross_swap G _ _
  rw [he j k hjk, he k j (by omega)] at hswap
  simpa only [nj, Nat.mul_comm] using hswap

theorem zero_histogram (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    (hb : ∀ v, B G v = 0) (hi : ∀ v, I G v = 0)
    {u : V} (hu : G.degree u = 5) :
    nj G u 1 = 0 ∧ nj G u 2 = 10 ∧ nj G u 3 = 15 ∧ nj G u 4 = 0 ∧ nj G u 5 = 3 := by
  have hc (x : V) (hx : x ∈ outer G u) (y : V) (hy : y ∈ nbr G (outer G u) x) :
      a G u x + a G u y = 5 := by
    obtain ⟨hy',hxy⟩ := (mem_nbr G).mp hy
    have he := outer_direction_sum G hf hu hx hy' hxy (disjoint_if_I_zero G hf hd hm hi hx hy' hxy)
    simpa only [free_directions_card G hf hd hm hb hx, free_directions_card G hf hd hm hb hy', a] using he
  have h14 := balance_levels G hf hd hm hc (j := 1) (k := 4) rfl
  have h23 := balance_levels G hf hd hm hc (j := 2) (k := 3) rfl
  obtain ⟨hn,hP,_⟩ := outer_histogram G hf hd hm hu
  have := hb u
  have := hi u
  omega

end
end H35
#print axioms H35.zero_histogram

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem no_free_J_zero (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    (hb : ∀ v, B G v = 0) (hi : ∀ v, I G v = 0) : False := by
  obtain ⟨u,hu⟩ := exists_degree_five G hf hd (by omega)
  let F := firstLayer G u
  let O := outer G u
  let D := directions G u
  let U := O.filter (fun x => a G u x ≠ 5)
  have hF : F.card = 5 := hu
  have hsub : U ⊆ O := filter_subset _ _
  have hD (x : V) (hx : x ∈ O) : (D x).card = a G u x := free_directions_card G hf hd hm hb hx
  have hDF (x : V) : D x ⊆ F := fun v hv => ((mem_nbr G).mp (mem_biUnion.mp hv).choose_spec.2).1
  obtain ⟨hn1,_,hn3,hn4,hn5⟩ := zero_histogram G hf hd hm hb hi hu
  have htype (x : V) (hx : x ∈ U) : (D x).card = 2 ∨ (D x).card = 3 := by
    obtain ⟨hx',h5⟩ := mem_filter.mp hx
    have h := ab_eq G hf hd hm hx'
    have hp := outer_has_parent G hf hd hm hu hx'
    have hne (j : ℕ) (hj : nj G u j = 0) : a G u x ≠ j := by
      intro he
      have : 0 < nj G u j := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx',he⟩⟩
      omega
    have := hne 1 hn1
    have := hne 4 hn4
    rw [hD x hx']
    omega
  have hrow (x : V) (hx : x ∈ U) : nbr G U x = nbr G O x := by
    apply nbr_eq_of_subset G hsub
    intro y hy
    obtain ⟨hy',hxy⟩ := (mem_nbr G).mp hy
    have h := ab_eq G hf hd hm hy'
    have hp : 0 < b G u y := card_pos.mpr ⟨x, (mem_nbr G).mpr ⟨hsub hx,hxy.symm⟩⟩
    exact mem_filter.mpr ⟨hy',by omega⟩
  have hdeg (x : V) (hx : x ∈ U) : (D x).card + (nbr G U x).card = 5 := by
    rw [hD x (hsub hx), hrow x hx]
    exact ab_eq G hf hd hm (hsub hx)
  have hcomp (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ nbr G U x) :
      D x ∪ D y = F ∧ Disjoint (D x) (D y) := by
    obtain ⟨hy',hxy⟩ := (mem_nbr G).mp hy
    exact ⟨directions_cover G hf (hsub hx) (hsub hy') hxy,
      disjoint_if_I_zero G hf hd hm hi (hsub hx) (hsub hy') hxy⟩
  apply direction_partition_impossible G F U D hF htype hdeg hDF
  · intro x hx y hy v
    obtain ⟨hc,hdis⟩ := hcomp x hx y hy
    constructor
    · intro h
      exact ⟨hDF y h, fun h' => Finset.disjoint_left.mp hdis h' h⟩
    · rintro ⟨h,hn⟩
      exact (mem_union.mp (hc.symm ▸ h)).resolve_left hn
  · intro x hx y hy
    obtain ⟨hc,hdis⟩ := hcomp x hx y hy
    rw [← card_union_of_disjoint hdis, hc,hF]
  · exact fun hpq hpy hqy hpz hqz => free_common_unique G hf hd hm hb hpq hpy hqy hpz hqz
  · intro v hv
    let W := U.filter (fun x => v ∈ D x)
    let Y := U.filter (fun x => (D x).card = 3)
    let Z := level G u 5
    have heY : Y = level G u 3 := by
      ext x
      simp only [Y,U,level,mem_filter]
      constructor
      · rintro ⟨⟨hx,_⟩,h3⟩
        exact ⟨hx,hD x hx ▸ h3⟩
      · rintro ⟨hx,h3⟩
        exact ⟨⟨hx,by omega⟩,(hD x hx).trans h3⟩
    have hcov : W ∪ Z = O.filter (fun x => v ∈ D x) := by
      ext x
      simp only [W,U,Z,level,mem_union,mem_filter]
      constructor
      · rintro (⟨⟨hx,_⟩,h⟩ | ⟨hx,h5⟩)
        · exact ⟨hx,h⟩
        · have he : D x = F := eq_of_subset_of_card_le (hDF x) (by rw [hD x hx,h5,hF])
          exact ⟨hx,he.symm ▸ hv⟩
      · rintro ⟨hx,h⟩
        by_cases he : a G u x = 5
        · exact Or.inr ⟨hx,he⟩
        · exact Or.inl ⟨⟨hx,he⟩,h⟩
    have hdis : Disjoint W Z := Finset.disjoint_left.mpr fun _ hx hz =>
      (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp hz).2
    have hW := card_union_of_disjoint hdis
    rw [hcov] at hW
    have hc := free_direction_count G hf hd hm hb hu hv
    have hiv : incidence G u v = 0 := by
      have hle := single_le_sum (f := incidence G u) (fun _ _ => Nat.zero_le _) hv
      rw [incidence_sum_free G (hb u),hi] at hle
      omega
    change (O.filter (fun x => v ∈ D x)).card + incidence G u v = 16 at hc
    change Z.card = 3 at hn5
    change (level G u 3).card = 15 at hn3
    change 4 + 2*W.card ≤ 2*Y.card ∧ 2*Y.card ≤ 6 + 2*W.card
    rw [heY,hn3]
    omega

end
end H35
#print axioms H35.no_free_J_zero

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A double parent at any root is forbidden on a second-layer internal edge (§2). -/
def CleanOpposite : Prop := ∀ u p, p ∈ secondLayer G u →
  (nbr G (secondLayer G u) p).Nonempty → (nbr G (firstLayer G u) p).card = 1

theorem clean_of_free (hb : ∀ u, B G u = 0) : CleanOpposite G :=
  fun u _ hp _ => parents_of_B_zero G (hb u) hp

def seen (u v : V) := (outer G u).filter (fun x => v ∈ directions G u x)

private theorem two_step_second (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {v p q : V} (hne : q ≠ v) (hvp : G.Adj v p) (hpq : G.Adj p q) : q ∈ secondLayer G v :=
  mem_filter.mpr ⟨adj_active G hpq.symm, hne, no_triangle G hf hd hm.ge hvp.symm hpq, p, hvp, hpq⟩

theorem seen_second (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u v : V} (hv : v ∈ firstLayer G u) : seen G u v ⊆ secondLayer G v := by
  intro x hx
  obtain ⟨hx,hv'⟩ := mem_filter.mp hx
  obtain ⟨p,hp,hpv⟩ := mem_biUnion.mp hv'
  apply two_step_second G hf hd hm _ ((mem_nbr G).mp hpv).2.symm ((mem_nbr G).mp hp).2.symm
  intro he
  exact (outer_spec G hx).2.1 (he ▸ (show G.Adj u v by simpa [firstLayer] using hv))

omit [Fintype V] [DecidableEq V] in
private theorem cross_mono {S S' T T' : Finset V} (hs : S ⊆ S') (ht : T ⊆ T') :
    cross G S T ≤ cross G S' T' := by
  apply le_trans (sum_le_sum (s := S) (g := fun x => (nbr G T' x).card) ?_)
    (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => Nat.zero_le _)
  intro x _
  exact card_le_card (fun y hy => (mem_nbr G).mpr ⟨ht ((mem_nbr G).mp hy).1, ((mem_nbr G).mp hy).2⟩)

omit [Fintype V] in
private theorem mixed_cross {S T W Z : Finset V} (hs : S ⊆ Z) (ht : T ⊆ Z) (hw : W ⊆ Z)
    (hst : Disjoint S T) (hsw : Disjoint S W) (htw : Disjoint T W) :
    2 * cross G S T + cross G W W ≤ cross G Z Z := by
  have hu : S ∪ T ∪ W ⊆ Z := union_subset (union_subset hs ht) hw
  have hz := cross_mono G hu (Subset.rfl : Z ⊆ Z)
  have h₁ := cross_mono G (Subset.rfl : S ⊆ S) ht
  have h₂ := cross_mono G (Subset.rfl : T ⊆ T) hs
  have h₃ := cross_mono G (Subset.rfl : W ⊆ W) hw
  have hswap : cross G T S = cross G S T := cross_swap G T S
  unfold cross at *
  rw [sum_union (Finset.disjoint_union_left.mpr ⟨hsw,htw⟩), sum_union hst] at hz
  omega

/-- Directed form of PROOF.md (3), with the counts taken in the actual graph.
The two sides count the undirected edges twice. -/
theorem incidence_overlap_bound (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    (clean : CleanOpposite G) {u v : V} (hv : v ∈ firstLayer G u) :
    2 * incidence G u v + cross G (seen G u v) (seen G u v) ≤ 2 * I G v := by
  let F := firstLayer G u
  let L := secondLayer G u
  let C := nbr G L v
  let S := L.filter (fun q => (nbr G C q).Nonempty)
  let T := F.erase v
  let W := seen G u v
  have huv : G.Adj u v := by simpa [firstLayer] using hv
  have ht : T ⊆ secondLayer G v := by
    intro w hw
    obtain ⟨hne,hw⟩ := mem_erase.mp hw
    exact two_step_second G hf hd hm hne huv.symm (by simpa [F,firstLayer] using hw)
  have hs (q : V) (hq : q ∈ S) :
      q ∈ secondLayer G v ∧ (nbr G C q).card ≤ (nbr G T q).card := by
    obtain ⟨hq, p,hp⟩ := mem_filter.mp hq
    obtain ⟨hpC,hqp⟩ := (mem_nbr G).mp hp
    have hvp := ((mem_nbr G).mp hpC).2
    have hne : q ≠ v := fun he => (mem_filter.mp hq).2.2.1 (he ▸ huv)
    have hqv := two_step_second G hf hd hm hne hvp hqp.symm
    obtain ⟨w,huw,hwq⟩ := (mem_filter.mp hq).2.2.2
    have hw : w ∈ T := mem_erase.mpr ⟨by rintro rfl; exact (mem_filter.mp hqv).2.2.1 hwq,
      by simpa [F,firstLayer] using huw⟩
    have hpar := clean v q hqv ⟨w,(mem_nbr G).mpr ⟨ht hw,hwq.symm⟩⟩
    have hcap : nbr G C q ⊆ nbr G (firstLayer G v) q := by
      intro z hz
      obtain ⟨hz',hqz⟩ := (mem_nbr G).mp hz
      exact (mem_nbr G).mpr ⟨by simpa [firstLayer] using ((mem_nbr G).mp hz').2,hqz⟩
    have hle := card_le_card hcap
    have hpos : 0 < (nbr G T q).card := card_pos.mpr ⟨w, (mem_nbr G).mpr ⟨hw,hwq.symm⟩⟩
    exact ⟨hqv,by omega⟩
  have hinc : incidence G u v ≤ cross G S T := by
    change cross G C L ≤ _
    rw [cross, cross_swap G C L]
    have he : (∑ q ∈ S, (nbr G C q).card) = ∑ q ∈ L, (nbr G C q).card := by
      apply sum_subset (filter_subset _ _)
      intro q hq hn
      apply card_eq_zero.mpr
      exact not_nonempty_iff_eq_empty.mp fun h => hn (mem_filter.mpr ⟨hq,h⟩)
    rw [← he]
    exact sum_le_sum (fun q hq => (hs q hq).2)
  have hst : Disjoint S T := Finset.disjoint_left.mpr fun _ hq ht' =>
    (mem_filter.mp (mem_filter.mp hq).1).2.2.1 (by simpa [F,firstLayer] using (mem_erase.mp ht').2)
  have hsw : Disjoint S W :=
    (outer_second_disjoint G u).mono (filter_subset _ _) (filter_subset _ _)
  have htw : Disjoint T W := Finset.disjoint_left.mpr fun _ hx hx' =>
    (outer_spec G (mem_filter.mp hx').1).2.1 (by simpa [F,firstLayer] using (mem_erase.mp hx).2)
  have h := mixed_cross G (fun x hx => (hs x hx).1) ht (seen_second G hf hd hm hv) hst hsw htw
  have hh : cross G (secondLayer G v) (secondLayer G v) = 2*I G v := internal_handshake G _
  change 2 * incidence G u v + cross G (seen G u v) (seen G u v) ≤ _
  omega

omit [DecidableEq V] in
private theorem endpoints_sum (u : V) (f : V → ℕ) :
    (∑ x ∈ outer G u, ∑ y ∈ nbr G (outer G u) x, (f x + f y)) =
      2 * ∑ x ∈ outer G u, f x * b G u x := by
  simp only [sum_add_distrib, weighted_swap G, sum_const, Nat.nsmul_eq_mul, b, two_mul]
  simp only [Nat.mul_comm]

private theorem indicator_sum (u : V) (j : ℕ) :
    (∑ x ∈ outer G u, (if a G u x = j then 1 else 0) * b G u x) =
    ∑ x ∈ level G u j, b G u x := by
  simp only [level,sum_filter,ite_mul,one_mul,zero_mul]

theorem slack_lower_free (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u : V} (hu : G.degree u = 5) (hb : B G u = 0) :
    2*nj G u 4 ≤ twiceSlack G u + 8*nj G u 1 := by
  let U := outer G u
  let f := fun j x => if a G u x = j then 1 else 0
  have h (x y : V) (hx : x ∈ U) (hy : y ∈ U) :
      f 4 x + f 4 y ≤ (weight G u x + weight G u y - 5) + (f 1 x + f 1 y) := by
    simp only [weight_of_B_zero G hb, f]
    have := outer_has_parent G hf hd hm hu hx
    have := outer_has_parent G hf hd hm hu hy
    split <;> split <;> split <;> split <;> omega
  have hs : (∑ x ∈ U, ∑ y ∈ nbr G U x, (f 4 x + f 4 y)) ≤
      ∑ x ∈ U, ∑ y ∈ nbr G U x, ((weight G u x + weight G u y - 5) + (f 1 x + f 1 y)) :=
    sum_le_sum fun x hx => sum_le_sum fun y hy => h x y hx ((mem_nbr G).mp hy).1
  have hsum (j : ℕ) : (∑ x ∈ U, f j x * b G u x) = nj G u j * (5-j) := by
    rw [indicator_sum G u j]
    rw [sum_congr rfl (g := fun _ => 5-j)]
    · simp [nj]
    · intro x hx
      obtain ⟨hx,ha⟩ := mem_filter.mp hx
      have := ab_eq G hf hd hm hx
      omega
  rw [endpoints_sum] at hs
  conv_rhs at hs => simp only [sum_add_distrib]
  change 2*(∑ x ∈ U, f 4 x * b G u x) ≤ twiceSlack G u +
    ((∑ x ∈ U, ∑ y ∈ nbr G U x, f 1 x) + (∑ x ∈ U, ∑ y ∈ nbr G U x, f 1 y)) at hs
  rw [← sum_add_distrib] at hs
  simp_rw [← sum_add_distrib] at hs
  rw [endpoints_sum, hsum, hsum] at hs
  omega

end
end H35
#print axioms H35.incidence_overlap_bound
#print axioms H35.slack_lower_free

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def duplicates (u x : V) := weight G u x - (directions G u x).card

theorem directions_le_weight (u x : V) : (directions G u x).card ≤ weight G u x := by
  rw [weight_paths]
  exact card_biUnion_le

theorem directions_subset (u x : V) : directions G u x ⊆ firstLayer G u :=
  fun _ hv => ((mem_nbr G).mp (mem_biUnion.mp hv).choose_spec.2).1

private theorem seen_cross (u v : V) :
    cross G (seen G u v) (seen G u v) =
      ∑ x ∈ outer G u, ∑ y ∈ nbr G (outer G u) x,
        if v ∈ directions G u x ∧ v ∈ directions G u y then 1 else 0 := by
  unfold cross seen
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : v ∈ directions G u x
  · simp only [hx,ite_true,true_and]
    rw [← card_filter]
    congr 1
    ext y
    simp [nbr, and_assoc, and_comm]
  · simp [hx]

theorem overlap_sum (u : V) : (∑ v ∈ firstLayer G u, cross G (seen G u v) (seen G u v)) =
    ∑ x ∈ outer G u, ∑ y ∈ nbr G (outer G u) x, ((directions G u x) ∩ (directions G u y)).card := by
  simp_rw [seen_cross]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← card_filter]
  congr 1
  ext v
  simp only [mem_filter, mem_inter]
  exact ⟨And.right, fun h => ⟨directions_subset G u x h.1,h⟩⟩

theorem duplicate_slack (hf : ¬ Erdos934.HasFarEdges G 3) {u : V} (hu : G.degree u = 5) :
    twiceSlack G u = (∑ v ∈ firstLayer G u, cross G (seen G u v) (seen G u v)) +
      2 * ∑ x ∈ outer G u, duplicates G u x * b G u x := by
  rw [overlap_sum, ← endpoints_sum]
  unfold twiceSlack
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  obtain ⟨hy',hxy⟩ := (mem_nbr G).mp hy
  have h := card_union_add_card_inter (directions G u x) (directions G u y)
  rw [directions_cover G hf hx hy' hxy, show (firstLayer G u).card = 5 from hu] at h
  have hx' := directions_le_weight G u x
  have hy'' := directions_le_weight G u y
  unfold duplicates
  omega

theorem free_max_budget (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135) (hb : ∀ v, B G v = 0)
    {u : V} (hu : G.degree u = 5) (hmax : ∀ v, I G v ≤ I G u) :
    twiceSlack G u ≤ 6 * I G u := by
  have hdup (x : V) (hx : x ∈ outer G u) : duplicates G u x = 0 := by
    simp only [duplicates, weight_of_B_zero G (hb u), free_directions_card G hf hd hm hb hx, a,
      Nat.sub_self]
  have ht := duplicate_slack G hf hu
  rw [sum_eq_zero (s := outer G u) (fun x hx => by rw [hdup x hx,zero_mul]), Nat.mul_zero, Nat.add_zero] at ht
  have hs := sum_le_sum (s := firstLayer G u) (fun v hv =>
    (incidence_overlap_bound G hf hd hm (clean_of_free G hb) hv).trans (Nat.mul_le_mul_left 2 (hmax v)))
  rw [sum_add_distrib, ← mul_sum, incidence_sum_free G (hb u), ← ht, sum_const, Nat.nsmul_eq_mul,
    show (firstLayer G u).card = 5 from hu] at hs
  omega

/-- All scalar cases that enter the corrected free-profile enumeration (§5). -/
theorem free_max_histograms (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135) (hb : ∀ v, B G v = 0)
    {u : V} (hu : G.degree u = 5) (hmax : ∀ v, I G v ≤ I G u) :
    let r := nj G u 1
    let x := nj G u 4
    let y := nj G u 5
    (I G u = 2 → r = 0 ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 0))) ∧
    (I G u = 1 → ((r = 0 ∧ x = 2 ∧ y = 1) ∨ (r = 0 ∧ x = 0 ∧ y = 2) ∨
      (r = 1 ∧ x = 4 ∧ y = 0) ∨ (r = 1 ∧ x = 5 ∧ y = 0))) := by
  have h1 := stars_bound G hf hd hm hu (hb u)
  have h2 := free_budget G hf hd hm hu (hb u)
  have h3 := slack_lower_free G hf hd hm hu (hb u)
  have h4 := free_max_budget G hf hd hm hb hu hmax
  dsimp only
  omega

/-- Endpoints going to any group other than the usual complementary group. -/
def escaping (U S T : Finset V) := ∑ x ∈ S, (nbr G (U \ T) x).card

/-- The group balance giving the sign of a satellite incident with the right side.
For ordinary groups with a=2 and a=3, the positive term accompanying 3|L|
is the number of exceptional incidences at R. -/
theorem group_balance (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u : V} {L R : Finset V} (hL : L ⊆ level G u 2) (hR : R ⊆ level G u 3) :
    2*R.card + escaping G (outer G u) L R = 3*L.card + escaping G (outer G u) R L := by
  let U := outer G u
  have he (S T : Finset V) (ht : T ⊆ U) (d : ℕ) (hs : S ⊆ level G u d) :
      cross G S T + escaping G U S T = S.card * (5-d) := by
    rw [cross, escaping, ← sum_add_distrib, ← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro x hx
    have he : nbr G T x ∪ nbr G (U \ T) x = nbr G U x := by
      ext y
      simp only [mem_union,mem_nbr,mem_sdiff]
      exact ⟨by rintro (⟨hT,ha⟩|⟨⟨hU,_⟩,ha⟩); exact ⟨ht hT,ha⟩; exact ⟨hU,ha⟩,
        fun ⟨hU,ha⟩ => (em (y ∈ T)).elim (fun h => Or.inl ⟨h,ha⟩) (fun h => Or.inr ⟨⟨hU,h⟩,ha⟩)⟩
    have hdis : Disjoint (nbr G T x) (nbr G (U \ T) x) :=
      Finset.disjoint_left.mpr fun _ hy hy' => (mem_sdiff.mp ((mem_nbr G).mp hy').1).2 ((mem_nbr G).mp hy).1
    rw [← card_union_of_disjoint hdis, he]
    obtain ⟨hx',hd'⟩ := mem_filter.mp (hs hx)
    have h := ab_eq G hf hd hm hx'
    change b G u x = 5-d
    omega
  have hl := he L R (hR.trans (filter_subset _ _)) 2 hL
  have hr := he R L (hL.trans (filter_subset _ _)) 3 hR
  have hswap : cross G L R = cross G R L := cross_swap G L R
  dsimp only [U] at hl hr
  omega

end
end H35
#print axioms H35.free_max_histograms
#print axioms H35.group_balance

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of paths from u to x with v as the first step and middle vertex in layer two. -/
def pathsVia (u v x : V) := (nbr G (nbr G (secondLayer G u) v) x).card

theorem pathsVia_sum (u x : V) :
    (∑ v ∈ firstLayer G u, pathsVia G u v x) = weight G u x := by
  rw [weight_paths]
  let T := nbr G (secondLayer G u) x
  have he (v : V) : pathsVia G u v x = (nbr G T v).card := by
    unfold pathsVia
    congr 1
    ext z
    simp only [T,mem_nbr]
    tauto
  simp_rw [he]
  exact cross_swap G _ _

theorem direction_iff_path {u v : V} (hv : v ∈ firstLayer G u) (x : V) :
    v ∈ directions G u x ↔ 0 < pathsVia G u v x := by
  rw [pathsVia,card_pos]
  constructor
  · intro h
    obtain ⟨z,hz,hv'⟩ := mem_biUnion.mp h
    obtain ⟨hz',hxz⟩ := (mem_nbr G).mp hz
    exact ⟨z,(mem_nbr G).mpr ⟨(mem_nbr G).mpr ⟨hz',((mem_nbr G).mp hv').2.symm⟩,hxz⟩⟩
  · rintro ⟨z,hz⟩
    obtain ⟨hz',hxz⟩ := (mem_nbr G).mp hz
    obtain ⟨hz'',hvz⟩ := (mem_nbr G).mp hz'
    exact mem_biUnion.mpr ⟨z,(mem_nbr G).mpr ⟨hz'',hxz⟩,(mem_nbr G).mpr ⟨hv,hvz.symm⟩⟩

theorem path_indicator_of_tight {u x : V}
    (ht : (directions G u x).card = weight G u x) {v : V} (hv : v ∈ firstLayer G u) :
    pathsVia G u v x = if v ∈ directions G u x then 1 else 0 := by
  let F := firstLayer G u
  let D := directions G u x
  let f := fun w => if w ∈ D then 1 else 0
  have hs : (∑ w ∈ F, f w) = D.card := by
    dsimp [f]
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (directions_subset G u x)]
  have hle (w : V) (hw : w ∈ F) : f w ≤ pathsVia G u w x := by
    dsimp [f]
    split
    · exact (direction_iff_path G hw x).mp ‹_›
    · exact Nat.zero_le _
  by_contra hn
  have hh := sum_lt_sum hle ⟨v,hv,lt_of_le_of_ne (hle v hv) (Ne.symm hn)⟩
  rw [hs, pathsVia_sum] at hh
  exact (not_lt_of_ge ht.ge) hh

theorem direction_total_tight {u : V} (ht : ∀ x ∈ outer G u, (directions G u x).card = weight G u x)
    {v : V} (hv : v ∈ firstLayer G u) :
    (seen G u v).card = cross G (nbr G (secondLayer G u) v) (outer G u) := by
  unfold seen cross
  rw [card_filter, cross_swap G]
  exact sum_congr rfl fun x hx => (path_indicator_of_tight G (ht x hx) hv).symm

/-- Each term of a sum attaining a pointwise upper bound attains its own bound. -/
private theorem term_of_total {α : Type*} {S : Finset α} {f g : α → ℕ}
    (hle : ∀ x ∈ S, f x ≤ g x) (he : ∑ x ∈ S, f x = ∑ x ∈ S, g x)
    {x : α} (hx : x ∈ S) : f x = g x := by
  by_contra hn
  have := sum_lt_sum hle ⟨x,hx,lt_of_le_of_ne (hle x hx) hn⟩
  omega

private theorem slack_zero_edge {u x y : V} (hsl : twiceSlack G u = 0)
    (hx : x ∈ outer G u) (hy : y ∈ nbr G (outer G u) x) :
    weight G u x + weight G u y - 5 = 0 := by
  have h := single_le_sum (s := outer G u)
    (f := fun v => ∑ w ∈ nbr G (outer G u) v, (weight G u v + weight G u w - 5))
    (fun _ _ => Nat.zero_le _) hx
  have h' := single_le_sum (f := fun w => weight G u x + weight G u w - 5)
    (fun _ _ => Nat.zero_le _) hy
  unfold twiceSlack at hsl
  omega

theorem tight_edge (hf : ¬ Erdos934.HasFarEdges G 3) {u x y : V}
    (hu : G.degree u = 5) (hx : x ∈ outer G u) (hy : y ∈ nbr G (outer G u) x)
    (hsl : twiceSlack G u = 0) : (directions G u x).card = weight G u x ∧
    directions G u y = firstLayer G u \ directions G u x := by
  obtain ⟨hy',hxy⟩ := (mem_nbr G).mp hy
  have hc := directions_cover G hf hx hy' hxy
  have h := card_union_add_card_inter (directions G u x) (directions G u y)
  rw [hc,show (firstLayer G u).card = 5 from hu] at h
  have h₁ := directions_le_weight G u x
  have h₂ := directions_le_weight G u y
  have h₃ := slack_zero_edge G hsl hx hy
  have hempty := card_eq_zero.mp (show (directions G u x ∩ directions G u y).card = 0 by omega)
  refine ⟨by omega, ?_⟩
  ext v
  simp only [mem_sdiff]
  constructor
  · intro hv
    refine ⟨directions_subset G u y hv,fun hx' => ?_⟩
    have := mem_inter.mpr ⟨hx',hv⟩
    rw [hempty] at this
    exact notMem_empty _ this
  · rintro ⟨hv,hn⟩
    exact (mem_union.mp (hc.symm ▸ hv)).resolve_left hn

/-- With one double parent z, the surplus path count at x is the indicator for z~x. -/
theorem double_parent_data (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u z : V} (hu : G.degree u = 5) (hz : z ∈ secondLayer G u)
    (hr : 2 ≤ (nbr G (firstLayer G u) z).card) :
    B G u = 1 ∧
    (∀ w ∈ secondLayer G u, (nbr G (firstLayer G u) w).card = 1 + if w=z then 1 else 0) ∧
    (∀ x, q G u x = if G.Adj x z then 1 else 0) := by
  let T := secondLayer G u
  let f := fun w => (nbr G (firstLayer G u) w).card - 1
  have hB := root_budget_135 G hf hd hm hu
  have hle : f z ≤ B G u := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hz
  have hsum : ∑ w ∈ T, f w = B G u := rfl
  have hfz : 1 ≤ f z := by dsimp [f]; omega
  have hbase : B G u = 1 := by omega
  have hterm (w : V) (hw : w ∈ T) : f w = if w=z then 1 else 0 := by
    apply Eq.symm
    apply term_of_total (S := T) (f := fun w => if w=z then 1 else 0) (g := f) _ _ hw
    · intro t _
      split
      · next he => exact he ▸ hfz
      · omega
    · simp [show z ∈ T from hz,hsum,hbase]
  refine ⟨hbase,fun w hw => ?_,fun x => ?_⟩
  · have h := hterm w hw
    dsimp [f] at h
    have := second_parent G hw
    omega
  · unfold q
    rw [sum_congr rfl (g := fun w => if w=z then 1 else 0)
      (fun w hw => hterm w ((mem_nbr G).mp hw).1)]
    simp [mem_nbr,show z ∈ T from hz]

/-- A single internal edge accounts for the full degree sum on the second layer. -/
theorem single_edge_degrees {u z t : V} (hi : I G u = 1) (hz : z ∈ secondLayer G u)
    (ht : t ∈ secondLayer G u) (hzt : G.Adj z t) (w : V) (hw : w ∈ secondLayer G u) :
    (nbr G (secondLayer G u) w).card = (if w=z then 1 else 0) + (if w=t then 1 else 0) := by
  let T := secondLayer G u
  apply Eq.symm
  apply term_of_total (S := T) (g := fun w => (nbr G T w).card) _ _ hw
  · intro w _
    by_cases he : w=z
    · subst w
      simpa [hzt.ne] using (card_pos.mpr ⟨t,(mem_nbr G).mpr ⟨ht,hzt⟩⟩ :
        0 < (nbr G T z).card)
    · by_cases he' : w=t
      · subst w
        simpa [hzt.ne.symm] using (card_pos.mpr ⟨z,(mem_nbr G).mpr ⟨hz,hzt.symm⟩⟩ :
          0 < (nbr G T t).card)
      · simp [he,he']
  · rw [sum_add_distrib]
    change _ = cross G T T
    rw [internal_handshake]
    change _ = 2 * I G u
    simp [hz,ht,T,hi]

end
end H35
#print axioms H35.double_parent_data

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Consequences of the equality case if the double-parent vertex z
were incident with the only internal edge zt. -/
structure IncidentData (u z t : V) : Prop where
  excess : B G u = 1
  internal : I G u = 1
  special : (nbr G (outer G u) z).card = 2
  q_eq : ∀ x, q G u x = if G.Adj x z then 1 else 0
  slack : twiceSlack G u = 0
  types : ∀ x ∈ outer G u, a G u x = 2 ∨ (a G u x = 3 ∧ ¬G.Adj x z)
  exactDirs : ∀ x ∈ outer G u, (directions G u x).card = weight G u x
  countDir : ∀ v ∈ firstLayer G u, (seen G u v).card +
    2*(if G.Adj v z then 1 else 0) + (if G.Adj v t then 1 else 0) = 16

private theorem equality_terms {a b q : ℕ} (hab : a+b=5) (hq : q ≤ 1) :
    q*b ≤ 3*q + (6-a*b) ∧
    (q*b = 3*q + (6-a*b) → a=2 ∨ (a=3 ∧ q=0)) := by
  have h : a ≤ 5 := by omega
  obtain rfl : b = 5-a := by omega
  interval_cases a <;> interval_cases q <;> decide

theorem incident_data (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u z t : V} (hu : G.degree u = 5) (hz : z ∈ secondLayer G u) (ht : t ∈ secondLayer G u)
    (hzt : G.Adj z t) (hr : 2 ≤ (nbr G (firstLayer G u) z).card) : IncidentData G u z t := by
  let U := outer G u
  let T := secondLayer G u
  obtain ⟨hB,hpar,hq⟩ := double_parent_data G hf hd hm hu hz hr
  have hbudget := root_budget_135 G hf hd hm hu
  have hed := internal_two G hz ht hzt
  have hhs : cross G T T = 2*I G u := internal_handshake G _
  change 2 ≤ cross G T T at hed
  have hi : I G u = 1 := by omega
  have hint := single_edge_degrees G hi hz ht hzt
  have hX : (nbr G U z).card = 2 := by
    have h := second_degree_eq G hz
    rw [hpar z hz,hint z hz,regular_of_large G hf hd hm.ge z (mem_filter.mp hz).1] at h
    simp only [ite_true,ite_false,eq_self,hzt.ne] at h
    exact (by omega : (nbr G (outer G u) z).card = 2)
  have hQ : (∑ x ∈ U, q G u x) = 2 := by
    simp_rw [hq,G.adj_comm _ z]
    rw [← card_filter]
    exact hX
  have hq1 (x : V) : q G u x ≤ 1 := (q_le_B G u x).trans hB.le
  have hle (x : V) (hx : x ∈ U) : q G u x * b G u x ≤ 3*q G u x + loss G u x :=
    (equality_terms (ab_eq G hf hd hm hx) (hq1 x)).1
  have hsum := sum_le_sum hle
  have hsl := slack_identity G hf hd hm hu
  change 2*(∑ x ∈ U, loss G u x) + twiceSlack G u + _ + _ =
    36 + 2*∑ x ∈ U, q G u x * b G u x at hsl
  rw [sum_add_distrib, ← mul_sum, hQ] at hsum
  have hs : twiceSlack G u = 0 := by omega
  have htype (x : V) (hx : x ∈ U) : a G u x = 2 ∨ (a G u x = 3 ∧ ¬G.Adj x z) := by
    have he : q G u x * b G u x = 3*q G u x + loss G u x := by
      apply term_of_total hle _ hx
      rw [sum_add_distrib, ← mul_sum,hQ]
      omega
    rcases (equality_terms (ab_eq G hf hd hm hx) (hq1 x)).2 he with h | ⟨ha,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨ha,fun hxz => by simp [hq,hxz] at h⟩
  have hex (x : V) (hx : x ∈ U) : (directions G u x).card = weight G u x := by
    have h := ab_eq G hf hd hm hx
    have ha := htype x hx
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < b G u x by rcases ha with ha | ⟨ha,_⟩ <;> omega)
    exact (tight_edge G hf hu hx hy hs).1
  refine ⟨hB,hi,hX,hq,hs,htype,hex,?_⟩
  intro v hv
  rw [direction_total_tight G hex hv]
  let C := nbr G T v
  have hc : C.card = 4 := (first_saturated G hf hd hm.ge hu v hv).1
  have hterm (p : V) (hp : p ∈ C) :
      (nbr G (outer G u) p).card + 2*(if p=z then 1 else 0) + (if p=t then 1 else 0) = 4 := by
    have hp' := ((mem_nbr G).mp hp).1
    have h := second_degree_eq G hp'
    rw [hpar p hp', hint p hp',regular_of_large G hf hd hm.ge p (mem_filter.mp hp').1] at h
    omega
  have h := sum_congr rfl hterm
  simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.nsmul_eq_mul, hc] at h
  have hzC : z ∈ C ↔ G.Adj v z := by simp [C,mem_nbr,T,hz]
  have htC : t ∈ C ↔ G.Adj v t := by simp [C,mem_nbr,T,ht]
  simpa only [cross, C, T, Finset.sum_ite_eq', hzC, htC] using h

omit [Fintype V] in
/-- Two common neighbors give the unordered square based at either endpoint. -/
private theorem square_of_inter {p q : V} (hpq : p ≠ q) {R : Finset V}
    (h : 2 ≤ (nbr G R p ∩ nbr G R q).card) : ∃ P, SquareAt G p q P := by
  obtain ⟨P,hP,h2⟩ := exists_subset_card_eq h
  refine ⟨P,hpq.symm,h2,fun v hv => ?_⟩
  obtain ⟨hp,hq⟩ := mem_inter.mp (hP hv)
  exact ⟨((mem_nbr G).mp hp).2, ((mem_nbr G).mp hq).2⟩

/-- Three vertices with three neighbors each cannot all send them into four
vertices: the first vertex would lie on squares with different opposites. -/
theorem small_blocks (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {L R : Finset V} (hdeg : ∀ p ∈ L, 3 ≤ (nbr G R p).card) :
    (2 ≤ L.card → 4 ≤ R.card) ∧ (3 ≤ L.card → 5 ≤ R.card) := by
  have cap (p q : V) (hp : p ∈ L) (hq : q ∈ L) :
      6 ≤ R.card + (nbr G R p ∩ nbr G R q).card := by
    have h := card_union_add_card_inter (nbr G R p) (nbr G R q)
    have hle := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
      nbr G R p ∪ nbr G R q ⊆ R)
    have := hdeg p hp
    have := hdeg q hq
    omega
  constructor
  · intro hL
    obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hL
    have hsub : nbr G R p ∩ nbr G R q ⊆ nbr G (firstLayer G p) q := by
      intro w hw
      obtain ⟨hw,hw'⟩ := mem_inter.mp hw
      exact (mem_nbr G).mpr ⟨by simpa [firstLayer] using ((mem_nbr G).mp hw).2,
        ((mem_nbr G).mp hw').2⟩
    have hle := (card_le_card hsub).trans (no_K23 G hf hd hm hne.symm)
    have := cap p q hp hq
    omega
  · intro hL
    by_contra! hR
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < L.card)
    obtain ⟨q,hq,r,hr,hqr⟩ := one_lt_card.mp (show 1 < (L.erase p).card by
      rw [card_erase_of_mem hp]; omega)
    obtain ⟨hqp,hq⟩ := mem_erase.mp hq
    obtain ⟨hrp,hr⟩ := mem_erase.mp hr
    obtain ⟨P,hP⟩ := square_of_inter G hqp.symm (R := R) (by have := cap p q hp hq; omega)
    obtain ⟨P',hP'⟩ := square_of_inter G hrp.symm (R := R) (by have := cap p r hp hr; omega)
    exact hqr (squares_vertex_disjoint G hf hd hm hP hP').1

end
end H35
#print axioms H35.incident_data
#print axioms H35.small_blocks

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section

/-- In a sum of six whose nonzero terms are at least four, the sole nonzero term is six. -/
private lemma six_summand {α : Type*} [DecidableEq α] (A : Finset α) (f : α → ℕ)
    (h : ∑ x ∈ A, f x = 6) (hl : ∀ x ∈ A, f x = 0 ∨ 4 ≤ f x) : ∃ x ∈ A, f x = 6 := by
  obtain ⟨x,hx,hp⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ x ∈ A, f x) ≠ 0 by omega)
  have h4 := (hl x hx).resolve_left hp
  have he := sum_erase_add A f hx
  have hz : ∑ y ∈ A.erase x, f y = 0 := by
    apply sum_eq_zero
    intro y hy
    have hle := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hy
    have := hl y (mem_erase.mp hy).2
    omega
  exact ⟨x,hx,by omega⟩

private lemma incident_pair_weights {V : Type*} [DecidableEq V] (P : Finset (Finset V))
    (f s : Finset V → ℕ) (hp : ∀ p ∈ P, p.card = 2)
    (ht : ∑ p ∈ P, f p = 10) (hs : ∑ p ∈ P, s p = 2)
    (hsmall : ∀ p ∈ P, f p = 0 ∨ 4 ≤ f p ∨ (f p = 2 ∧ s p = 2))
    {d e a : V} (hde : d ≠ e) (had : a ≠ d) (hae : a ≠ e)
    (hd : (∑ p ∈ P.filter (d ∈ ·), f p) = 2) (he : (∑ p ∈ P.filter (e ∈ ·), f p) = 2)
    (ha : (∑ p ∈ P.filter (a ∈ ·), f p) = 6) : False := by
  obtain ⟨p,hpd,hn⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ p ∈ P.filter (d ∈ ·), f p) ≠ 0 by omega)
  have hle := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hpd
  obtain ⟨hpP,hdp⟩ := mem_filter.mp hpd
  have ⟨hf2,hs2⟩ : f p = 2 ∧ s p = 2 := by have := hsmall p hpP; omega
  have hrest (q : Finset V) (hq : q ∈ P) (hne : q ≠ p) : f q = 0 ∨ 4 ≤ f q := by
    have hh := sum_erase_add P s hpP
    have hq' := single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne,hq⟩)
    have := hsmall q hq
    omega
  have hep : e ∈ p := by
    obtain ⟨q,hqe,hnq⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ p ∈ P.filter (e ∈ ·), f p) ≠ 0 by omega)
    have hle := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hqe
    by_cases hqp : q=p
    · exact hqp ▸ (mem_filter.mp hqe).2
    · have := hrest q (mem_filter.mp hqe).1 hqp
      omega
  have hpair : ({d,e} : Finset V) = p :=
    eq_of_subset_of_card_le (insert_subset hdp (singleton_subset_iff.mpr hep)) (by simp [hp p hpP,hde])
  have han : a ∉ p := by simp [← hpair,had,hae]
  obtain ⟨q,hqa,hq6⟩ := six_summand _ f ha (fun q hq =>
    hrest q (mem_filter.mp hq).1 (fun heq => han (heq ▸ (mem_filter.mp hq).2)))
  have hqp : q ≠ p := fun h => han (h ▸ (mem_filter.mp hqa).2)
  have hq := mem_erase.mpr ⟨hqp,(mem_filter.mp hqa).1⟩
  have hrem := sum_erase_add (P.erase p) f hq
  have hsum := sum_erase_add P f hpP
  have hz : ∑ r ∈ (P.erase p).erase q, f r = 0 := by
    apply sum_eq_zero
    intro r hr
    have hle := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hr
    obtain ⟨hrp,hrP⟩ := mem_erase.mp (mem_erase.mp hr).2
    have := hrest r hrP hrp
    omega
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A group of weight two and its complementary group of weight three in §2. -/
private theorem incident_group (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u z t : V} (hu : G.degree u = 5) (h : IncidentData G u z t) (p : Finset V) (hp : p.card = 2) :
    let F := firstLayer G u
    let U := outer G u
    let L := U.filter (fun x => directions G u x = p)
    let R := U.filter (fun x => directions G u x = F \ p)
    let k := L.card
    let l := R.card
    let s := (R.filter (G.Adj z)).card
    p ⊆ F → 3*k = 2*l+s ∧ s ≤ k ∧ (k-s=0 ∨ 4 ≤ k-s ∨ (k-s=2 ∧ s=2)) := by
  let F := firstLayer G u
  let U := outer G u
  let D := directions G u
  let L := U.filter (fun x => D x = p)
  let R := U.filter (fun x => D x = F \ p)
  let S := R.filter (G.Adj z)
  change p ⊆ F → 3*L.card = 2*R.card+S.card ∧ S.card ≤ L.card ∧ _
  intro hpF
  have hc : (F \ p).card = 3 := by rw [card_sdiff_of_subset hpF,hp,show F.card = 5 from hu]
  have hL (x : V) (hx : x ∈ L) : b G u x = 3 ∧ nbr G U x = nbr G R x := by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have hex := h.exactDirs x hx
    change (D x).card = a G u x + q G u x at hex
    rw [he,hp,h.q_eq] at hex
    have ha := h.types x hx
    have hab := ab_eq G hf hd hm hx
    refine ⟨by split at hex <;> omega,?_⟩
    symm
    apply nbr_eq_of_subset G (filter_subset _ _)
    intro y hy
    exact mem_filter.mpr ⟨((mem_nbr G).mp hy).1, (tight_edge G hf hu hx hy h.slack).2.trans (congrArg (F \ ·) he)⟩
  have hR (x : V) (hx : x ∈ R) : b G u x = 2 + (if G.Adj z x then 1 else 0) ∧
      nbr G U x = nbr G L x := by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have hex := h.exactDirs x hx
    change (D x).card = a G u x + q G u x at hex
    rw [he,hc,h.q_eq] at hex
    simp only [G.adj_comm x z] at hex
    have hab := ab_eq G hf hd hm hx
    refine ⟨by split at hex <;> simp_all only [ite_true,ite_false] <;> omega,?_⟩
    symm
    apply nbr_eq_of_subset G (filter_subset _ _)
    intro y hy
    refine mem_filter.mpr ⟨((mem_nbr G).mp hy).1,?_⟩
    rw [show D y = F \ D x from (tight_edge G hf hu hx hy h.slack).2,he]
    ext v
    simp only [mem_sdiff]
    have hv := @hpF v
    tauto
  have hl : cross G L R = L.card*3 :=
    cross_const G fun x hx => (congrArg Finset.card (hL x hx).2.symm).trans (hL x hx).1
  have hr : cross G R L = R.card*2 + S.card := by
    unfold cross
    rw [sum_congr rfl (g := fun x => 2 + (if G.Adj z x then 1 else 0))
      (fun x hx => (congrArg Finset.card (hR x hx).2.symm).trans (hR x hx).1)]
    simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, ← card_filter,S]
  have hswap : cross G L R = cross G R L := cross_swap G _ _
  have hbal : 3*L.card = 2*R.card + S.card := by omega
  have hsr : S.card ≤ R.card := card_le_card (filter_subset _ _)
  have hsX : S ⊆ nbr G U z := fun _ hx => (mem_nbr G).mpr
    ⟨(mem_filter.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
  have hs2 := (card_le_card hsX).trans h.special.le
  have hdL (x : V) (hx : x ∈ L) : 3 ≤ (nbr G R x).card := by
    rw [← (hL x hx).2]
    exact (hL x hx).1.ge
  obtain ⟨h2,h3⟩ := small_blocks G hf hd hm hdL
  change _ ∧ _ ∧ (L.card-S.card=0 ∨ 4 ≤ L.card-S.card ∨ (L.card-S.card=2 ∧ S.card=2))
  exact ⟨hbal,by omega,by omega⟩

end
end H35
#print axioms H35.incident_group

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem no_incident_double (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u z t : V} (hu : G.degree u = 5) (hz : z ∈ secondLayer G u) (ht : t ∈ secondLayer G u)
    (hzt : G.Adj z t) (hr : 2 ≤ (nbr G (firstLayer G u) z).card) : False := by
  have h := incident_data G hf hd hm hu hz ht hzt hr
  let F := firstLayer G u
  let U := outer G u
  let D := directions G u
  let C := fun x => F \ D x
  let X := nbr G U z
  let P := F.powersetCard 2
  let k := fun p => (U.filter (D · = p)).card
  let l := fun p => (U.filter (C · = p)).card
  let s := fun p => (X.filter (C · = p)).card
  let f := fun p => k p - s p
  have hF : F.card = 5 := hu
  have hU : U.card = 29 := by have := (root_counts G hf hd hm hu).2.1; rw [h.excess] at this; exact this
  have hex (x : V) : D x ⊆ F := directions_subset G u x
  have htype (x : V) (hx : x ∈ U) :
      (D x).card = 2 ∨ (D x).card = 3 := by
    have he := h.exactDirs x hx
    change (D x).card = a G u x + q G u x at he
    rw [h.q_eq] at he
    rcases h.types x hx with ha | ⟨ha,hn⟩
    · split at he <;> omega
    · simp only [hn,ite_false] at he
      omega
  have hpair (x : V) (hx : x ∈ U) : C x ∈ P ↔ D x ∉ P := by
    simp only [P,C,mem_powersetCard,sdiff_subset,hex,true_and,card_sdiff_of_subset (hex x),hF]
    have := htype x hx
    omega
  have hsX (x : V) (hx : x ∈ X) : C x ∈ P := by
    obtain ⟨hx',hzx⟩ := (mem_nbr G).mp hx
    have ht := h.types x hx'
    have ha : a G u x = 2 := ht.resolve_right (fun h' => h'.2 hzx.symm)
    have he := h.exactDirs x hx'
    change (D x).card = a G u x + q G u x at he
    simp only [ha,h.q_eq,hzx.symm,ite_true] at he
    apply (hpair x hx').mpr
    intro hp
    exact (by omega : (D x).card ≠ 2) (mem_powersetCard.mp hp).2
  have hg (p : Finset V) (hp : p ∈ P) :
      3*k p = 2*l p+s p ∧ s p ≤ k p ∧ (f p=0 ∨ 4 ≤ f p ∨ (f p=2 ∧ s p=2)) := by
    obtain ⟨hpF,hp2⟩ := mem_powersetCard.mp hp
    have eqC (x : V) : C x = p ↔ D x = F \ p := by
      constructor <;> intro he <;> ext v
      · rw [← he]
        simp only [C,mem_sdiff]
        have hh := @hex x v
        tauto
      · simp only [C,mem_sdiff,he]
        have hh := @hpF v
        tauto
    have hR : U.filter (C · = p) = U.filter (D · = F \ p) := by ext x; simp [eqC]
    have hS : X.filter (C · = p) = (U.filter (D · = F \ p)).filter (G.Adj z) := by
      ext x
      simp only [X, mem_filter, mem_nbr, eqC]
      tauto
    dsimp only [f,k,l,s]
    rw [hR,hS]
    exact incident_group G hf hd hm hu h p hp2 hpF
  have hbal (H : Finset (Finset V)) (hH : H ⊆ P) :
      3*(∑ p ∈ H, k p) = 2*(∑ p ∈ H, l p) + ∑ p ∈ H, s p := by
    simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun p hp => (hg p (hH hp)).1
  have hdiff (H : Finset (Finset V)) (hH : H ⊆ P) :
      (∑ p ∈ H, f p) + ∑ p ∈ H, s p = ∑ p ∈ H, k p := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p hp => Nat.sub_add_cancel (hg p (hH hp)).2.1
  have hcounts (H : Finset (Finset V)) :
      (∑ p ∈ H, k p) = (U.filter (D · ∈ H)).card ∧
      (∑ p ∈ H, l p) = (U.filter (C · ∈ H)).card ∧
      (∑ p ∈ H, s p) = (X.filter (C · ∈ H)).card :=
    ⟨sum_card_fiberwise_eq_card_filter _ _ _,sum_card_fiberwise_eq_card_filter _ _ _,
     sum_card_fiberwise_eq_card_filter _ _ _⟩
  have htotal : (∑ p ∈ P, k p) + ∑ p ∈ P, l p = U.card := by
    rw [(hcounts P).1,(hcounts P).2.1,card_filter,card_filter,← sum_add_distrib,card_eq_sum_ones U]
    apply sum_congr rfl
    intro x hx
    by_cases hp : D x ∈ P <;> simp [hpair x hx,hp]
  have hs2 : ∑ p ∈ P, s p = 2 := by
    rw [(hcounts P).2.2, filter_eq_self.mpr hsX]
    exact h.special
  have hsum := hbal P Subset.rfl
  have hsub := hdiff P Subset.rfl
  have hf10 : ∑ p ∈ P, f p = 10 := by omega
  have hl17 : (U.filter (C · ∈ P)).card = 17 := by rw [← (hcounts P).2.1]; omega
  have dir (v : V) (hv : v ∈ F) :
      (∑ p ∈ P.filter (v ∈ ·), f p) + 2*(seen G u v).card = 34 := by
    let H := P.filter (v ∈ ·)
    have hb := hbal H (filter_subset _ _)
    have hd := hdiff H (filter_subset _ _)
    have hcount : (seen G u v).card + (∑ p ∈ H, l p) =
        (∑ p ∈ H, k p) + (U.filter (C · ∈ P)).card := by
      rw [(hcounts H).1,(hcounts H).2.1]
      simp only [seen,card_filter]
      change (∑ x ∈ U, _) + (∑ x ∈ U, _) = (∑ x ∈ U, _) + (∑ x ∈ U, _)
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      change (if v ∈ D x then 1 else 0) + (if C x ∈ H then 1 else 0) =
        (if D x ∈ H then 1 else 0) + (if C x ∈ P then 1 else 0)
      have hc : v ∈ C x ↔ v ∉ D x := by simp [C,hv]
      by_cases hi : D x ∈ P <;> by_cases hvx : v ∈ D x <;> simp [H,hpair x hx,hc,hi,hvx]
    change (∑ p ∈ H, f p) + 2*(seen G u v).card = 34
    omega
  let Pz := nbr G F z
  let Pt := nbr G F t
  obtain ⟨_,hpar,_⟩ := double_parent_data G hf hd hm hu hz hr
  have hz2 : Pz.card = 2 := by simpa [Pz,F] using hpar z hz
  have ht1 : Pt.card = 1 := by simpa [Pt,F,hzt.ne.symm] using hpar t ht
  have hdis : Disjoint Pz Pt := Finset.disjoint_left.mpr fun v hv hv' =>
    no_triangle G hf hd hm.ge ((mem_nbr G).mp hv).2.symm ((mem_nbr G).mp hv').2.symm hzt
  have hrest : (F \ (Pz ∪ Pt)).card = 2 := by
    rw [card_sdiff_of_subset (show Pz ∪ Pt ⊆ F from union_subset (filter_subset _ _) (filter_subset _ _)),
      card_union_of_disjoint hdis,hF,hz2,ht1]
  obtain ⟨d,hd',e,he',hde⟩ := one_lt_card.mp (by omega : 1 < (F \ (Pz ∪ Pt)).card)
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < Pz.card)
  obtain ⟨haF,hza⟩ := (mem_nbr G).mp ha
  have hta : ¬ G.Adj a t := fun hh => Finset.disjoint_left.mp hdis ha ((mem_nbr G).mpr ⟨haF,hh.symm⟩)
  have hlow (v : V) (hv : v ∈ F \ (Pz ∪ Pt)) : (∑ p ∈ P.filter (v ∈ ·), f p) = 2 := by
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    have hzv : ¬G.Adj v z := fun h => hn (mem_union_left _ ((mem_nbr G).mpr ⟨hv,h.symm⟩))
    have htv : ¬G.Adj v t := fun h => hn (mem_union_right _ ((mem_nbr G).mpr ⟨hv,h.symm⟩))
    have hc := h.countDir v hv
    simp only [hzv,htv,ite_false] at hc
    have := dir v hv
    omega
  refine incident_pair_weights (a := a) P f s (fun _ hp => (mem_powersetCard.mp hp).2) hf10 hs2
    (fun p hp => (hg p hp).2.2) hde ?_ ?_ (hlow d hd') (hlow e he') ?_
  · intro h
    exact (mem_sdiff.mp hd').2 (mem_union_left _ (h ▸ ha))
  · intro h
    exact (mem_sdiff.mp he').2 (mem_union_left _ (h ▸ ha))
  · have hc := h.countDir a haF
    simp only [hza.symm,hta,ite_true,ite_false] at hc
    have := dir a haF
    omega

theorem clean_opposite_135 (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135) : CleanOpposite G := by
  intro u z hz hex
  obtain ⟨t,ht⟩ := hex
  obtain ⟨ht,hzt⟩ := (mem_nbr G).mp ht
  obtain ⟨p,hup,_⟩ := (mem_filter.mp hz).2.2.2
  have hu := regular_of_large G hf hd hm.ge u (adj_active G hup)
  have hp := second_parent G hz
  by_contra hn
  exact no_incident_double G hf hd hm hu hz ht hzt (by omega)

end
end H35
#print axioms H35.clean_opposite_135

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem square_flip {u z : V} {P : Finset V} (h : SquareAt G u z P) : SquareAt G z u P :=
  ⟨h.1.symm,h.2.1,fun v hv => (h.2.2 v hv).symm⟩

theorem square_iff_B (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (u : V) :
    (∃ z P, SquareAt G u z P) ↔ B G u ≠ 0 := by
  constructor
  · rintro ⟨z,P,h⟩ hb
    obtain ⟨hz,hsub,_⟩ := square_parents G hf hd hm h
    have := card_le_card hsub
    rw [h.2.1,parents_of_B_zero G hb hz] at this
    omega
  · intro h
    obtain ⟨z,hz,hn⟩ := exists_ne_zero_of_sum_ne_zero h
    change (nbr G (firstLayer G u) z).card-1 ≠ 0 at hn
    obtain ⟨P,hP,h2⟩ := exists_subset_card_eq (show 2 ≤ (nbr G (firstLayer G u) z).card by omega)
    refine ⟨z,P,(mem_filter.mp hz).2.1,h2,fun v hv => ?_⟩
    obtain ⟨hv',hzv⟩ := (mem_nbr G).mp (hP hv)
    exact ⟨by simpa [firstLayer] using hv',hzv⟩

theorem square_common_le_one (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) {u z : V} {P : Finset V} (h : SquareAt G u z P)
    {x : V} (hx : x ≠ u) (hne : x ≠ z) : (nbr G (firstLayer G u) x).card ≤ 1 := by
  by_contra! hn
  obtain ⟨Q,hQ,h2⟩ := exists_subset_card_eq hn
  have h' : SquareAt G u x Q := ⟨hx,h2,fun v hv => by
    obtain ⟨hv',hxv⟩ := (mem_nbr G).mp (hQ hv)
    exact ⟨by simpa [firstLayer] using hv',hxv⟩⟩
  exact hne (squares_vertex_disjoint G hf hd hm h' h).1

def special (u z : V) := nbr G (outer G u) z
def charge (u z x : V) := if x ∈ special G u z then 3 + loss G u x - b G u x else loss G u x

structure SquareBudget (u z : V) : Prop where
  excess : B G u = 1
  special_card : (special G u z).card = 3
  q_count : ∀ x ∈ outer G u, q G u x = if x ∈ special G u z then 1 else 0
  one_neighbor : ∀ x ∈ outer G u, (nbr G (special G u z) x).card ≤ 1
  independent : ∀ x ∈ special G u z, ∀ y ∈ special G u z, ¬ G.Adj x y
  budget : 2*(∑ x ∈ outer G u, charge G u z x) + twiceSlack G u + 10*I G u = 16

theorem square_budget (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) {u z : V} {P : Finset V} (hsq : SquareAt G u z P) :
    SquareBudget G u z := by
  let U := outer G u
  let X := special G u z
  obtain ⟨hz,hP,hu⟩ := square_parents G hf hd hm hsq
  have hr : 2 ≤ (nbr G (firstLayer G u) z).card := hsq.2.1 ▸ card_le_card hP
  obtain ⟨hB,hp,hq'⟩ := double_parent_data G hf hd hm hu hz hr
  have hzero : (nbr G (secondLayer G u) z).card = 0 := by
    by_contra hn
    have := clean_opposite_135 G hf hd hm u z hz (card_pos.mp (Nat.pos_of_ne_zero hn))
    omega
  have hX : X.card = 3 := by
    have h := second_degree_eq G hz
    rw [hzero,regular_of_large G hf hd hm.ge z (mem_filter.mp hz).1,hp z hz] at h
    change (nbr G (outer G u) z).card = 3
    simp_all only [eq_self,ite_true]
    omega
  have hq (x : V) (hx : x ∈ U) : q G u x = if x ∈ X then 1 else 0 := by
    simp [hq',X,special,mem_nbr,show x ∈ outer G u from hx,G.adj_comm x z]
  refine ⟨hB,hX,hq,?_,?_,?_⟩
  · intro x hx
    have hsub : nbr G X x ⊆ nbr G (firstLayer G z) x := by
      intro w hw
      obtain ⟨hw',hxw⟩ := (mem_nbr G).mp hw
      exact (mem_nbr G).mpr ⟨by simpa [firstLayer] using ((mem_nbr G).mp hw').2,hxw⟩
    exact (card_le_card hsub).trans (square_common_le_one G hf hd hm (square_flip G hsq)
      (fun h => Finset.disjoint_left.mp (outer_second_disjoint G u) hz (h ▸ hx)) (outer_spec G hx).1)
  · intro x hx y hy
    exact no_triangle G hf hd hm.ge ((mem_nbr G).mp hx).2 ((mem_nbr G).mp hy).2
  · have hterm (x : V) (hx : x ∈ U) :
        charge G u z x + q G u x*b G u x = loss G u x + (if x ∈ X then 3 else 0) := by
      rw [hq x hx]
      change (if x ∈ X then 3 + loss G u x - b G u x else loss G u x) + _ = _
      split
      · have hh := ab_eq G hf hd hm hx
        have h := (equality_terms hh (q := 1) (by decide)).1
        change _ ≤ _ + loss G u x at h
        omega
      · simp
    have he := sum_congr rfl hterm
    simp only [sum_add_distrib, sum_ite_mem, sum_const, Nat.nsmul_eq_mul,
      inter_eq_right.mpr (show X ⊆ U from filter_subset _ _), hX] at he
    have h := slack_identity G hf hd hm hu
    dsimp only [U] at he
    omega

private theorem charge_table (hf : ¬ Erdos934.HasFarEdges G 3)
    (hd : ∀ v, G.degree v ≤ 5) (hm : G.edgeFinset.card = 135)
    {u z x : V} (hx : x ∈ outer G u) :
    charge G u z x = if x ∈ special G u z then 3+(6-a G u x*(5-a G u x))-(5-a G u x)
      else 6-a G u x*(5-a G u x) := by
  have h := ab_eq G hf hd hm hx
  simp only [charge,loss,show b G u x = 5-a G u x by omega]

theorem square_outer_types (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) {u z : V} {P : Finset V} (hsq : SquareAt G u z P) :
    (∀ x ∈ special G u z, a G u x ≤ 4) ∧
    (∀ x ∈ outer G u, x ∉ special G u z → 2 ≤ a G u x) := by
  let U := outer G u
  let X := special G u z
  let c := charge G u z
  have h := square_budget G hf hd hm hsq
  obtain ⟨_,_,hu⟩ := square_parents G hf hd hm hsq
  have hbudget := h.budget
  change 2*(∑ x ∈ U, c x) + _ + _ = 16 at hbudget
  constructor
  · intro x hx
    have hx' := ((mem_nbr G).mp hx).1
    have hc := single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hx'
    have he := ab_eq G hf hd hm hx'
    by_contra! hn
    have ha : a G u x = 5 := by omega
    have hcx : c x = 9 := by simp [c,charge_table G hf hd hm hx',hx,ha]
    change c x ≤ ∑ y ∈ U, c y at hc
    omega
  · intro x hx hnX
    by_contra! hn
    have hpos := outer_has_parent G hf hd hm hu hx
    have ha : a G u x = 1 := by omega
    have hcx : c x = 2 := by simp [c,charge_table G hf hd hm hx,hnX,ha]
    have hxw : weight G u x = 1 := by simp [weight,ha,h.q_count x hx,hnX]
    let N := nbr G U x
    have hh := ab_eq G hf hd hm hx
    have hN : N.card = 4 := (by change b G u x = 4; omega)
    have hlocal (y : V) (hy : y ∈ N) : 2 ≤ c y + (if y ∈ X then 1 else 0) := by
      obtain ⟨hy',hxy⟩ := (mem_nbr G).mp hy
      have hw := weight_cover G hf hu hx hy' hxy
      rw [hxw,weight,h.q_count y hy'] at hw
      have hdg := ab_eq G hf hd hm hy'
      have hyb : 0 < b G u y := card_pos.mpr ⟨x,(mem_nbr G).mpr ⟨hx,hxy.symm⟩⟩
      have hay : a G u y ≤ 4 := by omega
      dsimp only [c,X]
      rw [charge_table G hf hd hm hy']
      by_cases hys : y ∈ special G u z
      · simp only [hys,ite_true] at hw ⊢
        have hh : a G u y = 3 ∨ a G u y = 4 := by omega
        rcases hh with h | h <;> simp [h]
      · simp only [hys,ite_false] at hw ⊢
        rw [show a G u y = 4 by omega]
    have ht := sum_le_sum hlocal
    rw [sum_const, Nat.nsmul_eq_mul,hN,sum_add_distrib,← card_filter] at ht
    have hinter : N.filter (· ∈ X) = nbr G X x := by
      ext y
      simp only [N,mem_nbr,mem_filter]
      exact ⟨fun ⟨⟨_,hxy⟩,hy⟩ => ⟨hy,hxy⟩, fun ⟨hy,hxy⟩ =>
        ⟨⟨((mem_nbr G).mp hy).1,hxy⟩,hy⟩⟩
    rw [hinter] at ht
    have h1 := h.one_neighbor x hx
    have hsub : N ⊆ U.erase x := fun y hy => mem_erase.mpr
      ⟨((mem_nbr G).mp hy).2.ne.symm,((mem_nbr G).mp hy).1⟩
    have hle := sum_le_sum_of_subset_of_nonneg hsub (f := c) (fun _ _ _ => Nat.zero_le _)
    have hsum := sum_erase_add U c hx
    change (nbr G X x).card ≤ 1 at h1
    omega

end
end H35
#print axioms H35.square_outer_types

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
private theorem cross_weight_swap (S T : Finset V) (f : V → V → ℕ)
    (hsym : ∀ x y, f x y = f y x) :
    (∑ x ∈ S, ∑ y ∈ nbr G T x, f x y) = ∑ y ∈ T, ∑ x ∈ nbr G S y, f y x := by
  simp only [nbr,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp only [G.adj_comm x y,hsym x y]

omit [Fintype V] in
private theorem independent_weight (U X : Finset V) (hX : X ⊆ U)
    (hind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) (f : V → V → ℕ) (hsym : ∀ x y, f x y = f y x) :
    2*(∑ x ∈ X, ∑ y ∈ nbr G U x, f x y) ≤ ∑ x ∈ U, ∑ y ∈ nbr G U x, f x y := by
  let Y := U \ X
  have hz : (∑ x ∈ X, ∑ y ∈ nbr G U x, f x y) = ∑ x ∈ Y, ∑ y ∈ nbr G X x, f x y := by
    rw [← cross_weight_swap G X Y f hsym]
    apply sum_congr rfl
    intro x hx
    rw [nbr_eq_of_subset G sdiff_subset (fun y hy => mem_sdiff.mpr
      ⟨((mem_nbr G).mp hy).1, fun hy' => hind x hx y hy' ((mem_nbr G).mp hy).2⟩) (T := Y)]
  have hle : (∑ x ∈ Y, ∑ y ∈ nbr G X x, f x y) ≤ ∑ x ∈ Y, ∑ y ∈ nbr G U x, f x y := by
    apply sum_le_sum
    intro x _
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro y hy
    exact (mem_nbr G).mpr ⟨hX ((mem_nbr G).mp hy).1,((mem_nbr G).mp hy).2⟩
  have hh := sum_sdiff hX (f := fun x => ∑ y ∈ nbr G U x, f x y)
  change (∑ x ∈ Y, _) + _ = _ at hh
  omega

/-- The local inequality at one corner used to exclude the all-zero square (§6.2). -/
theorem corner_budget (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) {u z : V} {P : Finset V} (hsq : SquareAt G u z P) :
    let X := special G u z
    3*(∑ x ∈ X, a G u x) + (∑ y ∈ outer G u \ X, loss G u y) + 5*I G u ≤ 26 := by
  let U := outer G u
  let X := special G u z
  let c := charge G u z
  let e := fun x y => weight G u x + weight G u y - 5
  let slack := fun x => ∑ y ∈ nbr G U x, e x y
  have h := square_budget G hf hd hm hsq
  have types := square_outer_types G hf hd hm hsq
  have hu := (square_parents G hf hd hm hsq).2.2
  have hX : X ⊆ U := filter_subset _ _
  have hc (x : V) (hx : x ∈ X) : 3*a G u x ≤ 6+c x+slack x := by
    have hx' := hX hx
    have hle (y : V) (hy : y ∈ nbr G U x) : a G u x-2 ≤ e x y := by
      obtain ⟨hy',hxy⟩ := (mem_nbr G).mp hy
      have hyn : y ∉ X := fun hyX => h.independent x hx y hyX hxy
      have hay := types.2 y hy' hyn
      have hqx := h.q_count x hx'
      rw [ite_eq_left hx] at hqx
      dsimp only [e,weight]
      omega
    have ht := sum_le_sum hle
    rw [sum_const,Nat.nsmul_eq_mul] at ht
    change b G u x * (a G u x - 2) ≤ slack x at ht
    have he := ab_eq G hf hd hm hx'
    have hb : b G u x = 5-a G u x := by omega
    rw [hb] at ht
    dsimp only [c]
    rw [charge_table G hf hd hm hx',ite_eq_left hx]
    have ha := types.1 x hx
    interval_cases a G u x <;> omega
  have hc' := sum_le_sum hc
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, Nat.nsmul_eq_mul,
    show X.card = 3 from h.special_card] at hc'
  have hs := independent_weight G U X hX h.independent e (fun x y => by simp only [e,Nat.add_comm])
  change 2*(∑ x ∈ X, slack x) ≤ twiceSlack G u at hs
  have hcharge := sum_sdiff hX (f := c)
  have hbudget := h.budget
  change 2*(∑ x ∈ U, c x) + twiceSlack G u + 10*I G u = 16 at hbudget
  have hnorm : (∑ y ∈ U \ X, c y) = ∑ y ∈ U \ X, loss G u y := by
    apply sum_congr rfl
    intro y hy
    exact ite_eq_right (mem_sdiff.mp hy).2
  change 3*(∑ x ∈ X, a G u x) + (∑ y ∈ U \ X, loss G u y) + _ ≤ 26
  omega

end
end H35
#print axioms H35.corner_budget

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
abbrev Corner := Bool × Bool

namespace Corner
def opp (i : Corner) : Corner := (i.1,!i.2)
def left (i : Corner) : Corner := (!i.1,false)
def right (i : Corner) : Corner := (!i.1,true)
theorem opposite_or_eq : ∀ i j : Corner, i.1 = j.1 → j = i ∨ j = opp i := by decide
theorem across_iff : ∀ i j : Corner, i.1 ≠ j.1 ↔ j = left i ∨ j = right i := by decide
theorem opp_ne : ∀ i : Corner, opp i ≠ i := by decide
theorem opp_opp : ∀ i : Corner, opp (opp i) = i := by decide
theorem left_ne_right : ∀ i : Corner, left i ≠ right i := by decide
end Corner

structure SquareFrame {V : Type*} (G : SimpleGraph V) where
  c : Corner ↪ V
  adj : ∀ i j, G.Adj (c i) (c j) ↔ i.1 ≠ j.1

namespace SquareFrame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] (S : SquareFrame G)

def corners := univ.image S.c
def pair (i : Corner) : Finset V := {S.c (Corner.left i), S.c (Corner.right i)}
def W (i : Corner) := G.neighborFinset (S.c i) \ S.corners
def ring := univ.biUnion S.W
def Y := active G \ (S.corners ∪ S.ring)
def sees (i : Corner) (y : V) : Prop := (nbr G (S.W i) y).Nonempty
instance (i : Corner) (y : V) : Decidable (S.sees i y) := inferInstanceAs (Decidable (nbr G (S.W i) y).Nonempty)
def both (j : Bool) := S.Y.filter (fun y => S.sees (j,false) y ∧ S.sees (j,true) y)

omit [Fintype V] [DecidableRel G.Adj] in
theorem corner_mem (i : Corner) : S.c i ∈ S.corners := mem_image.mpr ⟨i,mem_univ _,rfl⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem square (i : Corner) : SquareAt G (S.c i) (S.c (Corner.opp i)) (S.pair i) := by
  have hn : S.c (Corner.left i) ≠ S.c (Corner.right i) := fun h => Corner.left_ne_right i (S.c.injective h)
  refine ⟨fun h => Corner.opp_ne i (S.c.injective h),by simp [pair,hn],?_⟩
  intro v hv
  rcases mem_insert.mp hv with h | h
  · subst v
    simp [S.adj,Corner.left,Corner.opp]
  · obtain rfl := mem_singleton.mp h
    simp [S.adj,Corner.right,Corner.opp]

theorem mem_W (i : Corner) (x : V) : x ∈ S.W i ↔ G.Adj (S.c i) x ∧ x ∉ S.corners := by
  simp [W]

theorem mem_ring (x : V) : x ∈ S.ring ↔ ∃ i, x ∈ S.W i := by simp [ring]
theorem mem_Y (x : V) : x ∈ S.Y ↔ x ∈ active G ∧ x ∉ S.corners ∧ x ∉ S.ring := by
  simp [Y]

theorem neighbor_corner {i : Corner} {x : V} (hx : G.Adj (S.c i) x) :
    x ∈ S.pair i ∨ x ∈ S.W i := by
  by_cases h : x ∈ S.corners
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h
    rcases (Corner.across_iff i j).mp ((S.adj i j).mp hx) with rfl | rfl <;> simp [pair]
  · exact Or.inr ((S.mem_W i x).mpr ⟨hx,h⟩)

theorem W_card (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (i : Corner) : (S.W i).card = 3 := by
  have hsq := S.square i
  have he : S.pair i ∪ S.W i = G.neighborFinset (S.c i) := by
    ext x
    rw [mem_union,mem_neighborFinset]
    exact ⟨fun h => h.elim (fun hp => (hsq.2.2 x hp).1) (fun hw => ((S.mem_W i x).mp hw).1),
      S.neighbor_corner⟩
  have hsub : S.pair i ⊆ S.corners := insert_subset (S.corner_mem _) (singleton_subset_iff.mpr (S.corner_mem _))
  have hdis : Disjoint (S.pair i) (S.W i) := Finset.disjoint_left.mpr fun _ hx hx' =>
    ((S.mem_W ..).mp hx').2 (hsub hx)
  have hc := card_union_of_disjoint hdis
  rw [he,card_neighborFinset_eq_degree,(square_parents G hf hd hm hsq).2.2,hsq.2.1] at hc
  omega

theorem W_unique (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) {i j : Corner} {x : V} (hi : x ∈ S.W i) (hj : x ∈ S.W j) : i=j := by
  obtain ⟨hix,hx⟩ := (S.mem_W ..).mp hi
  obtain ⟨hjx,_⟩ := (S.mem_W ..).mp hj
  by_cases hside : i.1 = j.1
  · rcases Corner.opposite_or_eq i j hside with h | h
    · exact h.symm
    · subst j
      let z := S.c (Corner.opp i)
      let A := nbr G (firstLayer G (S.c i)) z
      have hsub := (square_parents G hf hd hm (S.square i)).2.1
      have he : (S.pair i) = A := eq_of_subset_of_card_le hsub (by
        rw [(S.square i).2.1]; exact no_K23 G hf hd hm (S.square i).1)
      have hxa : x ∈ A := (mem_nbr G).mpr ⟨by simpa [firstLayer] using hix,hjx⟩
      rw [← he] at hxa
      have hsub' : S.pair i ⊆ S.corners := insert_subset (S.corner_mem _) (singleton_subset_iff.mpr (S.corner_mem _))
      exact (hx (hsub' hxa)).elim
  · exact (no_triangle G hf hd hm.ge hix.symm hjx.symm ((S.adj ..).mpr hside)).elim

private theorem common_unique_at (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (i : Corner) {x p q : V} (hx : x ∉ S.corners)
    (hip : G.Adj (S.c i) p) (hxp : G.Adj x p)
    (hiq : G.Adj (S.c i) q) (hxq : G.Adj x q) : p=q := by
  have hne (j : Corner) : x ≠ S.c j := fun he => hx (he ▸ S.corner_mem j)
  have h := square_common_le_one G hf hd hm (S.square i) (hne _) (hne _)
  exact card_le_one.mp h p ((mem_nbr G).mpr ⟨by simpa [firstLayer] using hip,hxp⟩)
    q ((mem_nbr G).mpr ⟨by simpa [firstLayer] using hiq,hxq⟩)

private theorem no_inner_edge {u x y : V} (hi : I G u = 0) (hx : x ∈ secondLayer G u)
    (hy : y ∈ secondLayer G u) : ¬G.Adj x y := by
  intro hxy
  have h := internal_two G hx hy hxy
  rw [internal_handshake] at h
  change 2 ≤ 2 * I G u at h
  omega

theorem ring_independent (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (hi : ∀ i, I G (S.c i) = 0)
    {x y : V} (hx : x ∈ S.ring) (hy : y ∈ S.ring) : ¬G.Adj x y := by
  obtain ⟨i,hix⟩ := (S.mem_ring _).mp hx
  obtain ⟨j,hjy⟩ := (S.mem_ring _).mp hy
  obtain ⟨hix,hxc⟩ := (S.mem_W ..).mp hix
  obtain ⟨hjy,hyc⟩ := (S.mem_W ..).mp hjy
  by_cases hside : i.1 = j.1
  · let m := Corner.left i
    have hmi : G.Adj (S.c m) (S.c i) := (S.adj ..).mpr (by simp [m,Corner.left])
    have hmj : G.Adj (S.c m) (S.c j) := (S.adj ..).mpr (by simp [m,Corner.left,hside])
    exact no_inner_edge (hi m)
      (two_step_second G hf hd hm (fun h => hxc (h ▸ S.corner_mem m)) hmi hix)
      (two_step_second G hf hd hm (fun h => hyc (h ▸ S.corner_mem m)) hmj hjy)
  · intro hxy
    have he := S.common_unique_at hf hd hm i hyc hix hxy.symm ((S.adj ..).mpr hside) hjy.symm
    exact hxc (he ▸ S.corner_mem j)

theorem Y_card (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) : S.Y.card = 38 := by
  have hcorn : S.corners.card = 4 := by
    rw [corners,card_image_of_injective _ S.c.injective]; decide
  have hring : S.ring.card = 12 := by
    rw [ring,card_biUnion (fun i _ j _ hij => Finset.disjoint_left.mpr fun _ hx hy =>
      hij (S.W_unique hf hd hm hx hy)), sum_congr rfl (g := fun _ => 3) (fun i _ => S.W_card hf hd hm i)]
    decide
  have hdis : Disjoint S.corners S.ring := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hix⟩ := (S.mem_ring _).mp hy
    exact ((S.mem_W ..).mp hix).2 hx
  have hsub : S.corners ∪ S.ring ⊆ active G := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact adj_active G ((S.adj i (Corner.left i)).mpr (by simp [Corner.left]))
    · obtain ⟨i,hix⟩ := (S.mem_ring _).mp hx
      exact adj_active G ((S.mem_W ..).mp hix).1.symm
  rw [Y,card_sdiff_of_subset hsub,card_union_of_disjoint hdis,hring,hcorn,active_card_135 G hf hd hm]

theorem W_neighbors (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (hi : ∀ i, I G (S.c i) = 0)
    {i : Corner} {x y : V} (hx : x ∈ S.W i) (hxy : G.Adj x y) :
    y = S.c i ∨ y ∈ S.Y := by
  by_cases hy : y ∈ S.corners
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have hxj := (S.mem_W j x).mpr ⟨hxy.symm,((S.mem_W ..).mp hx).2⟩
    exact Or.inl (congrArg S.c (S.W_unique hf hd hm hxj hx))
  · exact Or.inr ((S.mem_Y y).mpr ⟨adj_active G hxy.symm,hy,
      fun hyn => S.ring_independent hf hd hm hi ((S.mem_ring _).mpr ⟨i,hx⟩) hyn hxy⟩)

theorem W_cross_Y (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (hi : ∀ i, I G (S.c i) = 0) (i : Corner) :
    cross G (S.W i) S.Y = 12 := by
  rw [cross_const G (k := 4),S.W_card hf hd hm i]
  intro x hx
  have hix := ((S.mem_W ..).mp hx).1
  have he : nbr G S.Y x = (G.neighborFinset x).erase (S.c i) := by
    ext y
    simp only [mem_nbr,mem_erase,mem_neighborFinset]
    constructor
    · rintro ⟨hy,hxy⟩
      exact ⟨fun he => ((S.mem_Y _).mp hy).2.1 (he ▸ S.corner_mem i),hxy⟩
    · rintro ⟨hne,hxy⟩
      exact ⟨(S.W_neighbors hf hd hm hi hx hxy).resolve_left hne,hxy⟩
  rw [he,card_erase_of_mem (by simpa using hix.symm),card_neighborFinset_eq_degree,
    regular_of_large G hf hd hm.ge x (adj_active G hix.symm)]

end SquareFrame
end
end H35
#print axioms H35.SquareFrame.W_cross_Y

namespace H35.SquareFrame
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] (S : SquareFrame G)

private theorem Y_not_adj {y : V} (hy : y ∈ S.Y) (i : Corner) : ¬G.Adj (S.c i) y := by
  intro h
  obtain ⟨_,hn,hn'⟩ := (S.mem_Y _).mp hy
  exact hn' ((S.mem_ring _).mpr ⟨i,(S.mem_W ..).mpr ⟨h,hn⟩⟩)

theorem Y_second (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (i : Corner) {y : V} (hy : y ∈ S.Y) :
    y ∈ secondLayer G (S.c i) ↔ S.sees i y := by
  constructor
  · intro h
    obtain ⟨p,hip,hpy⟩ := (mem_filter.mp h).2.2.2
    rcases S.neighbor_corner hip with hp | hp
    · rcases mem_insert.mp hp with he | he
      · exact (S.Y_not_adj hy _ (he ▸ hpy)).elim
      · exact (S.Y_not_adj hy _ (mem_singleton.mp he ▸ hpy)).elim
    · exact ⟨p,(mem_nbr G).mpr ⟨hp,hpy.symm⟩⟩
  · rintro ⟨p,hp⟩
    obtain ⟨hp,hyp⟩ := (mem_nbr G).mp hp
    exact two_step_second G hf hd hm (fun h => ((S.mem_Y _).mp hy).2.1 (h ▸ S.corner_mem i))
      ((S.mem_W ..).mp hp).1 hyp.symm

theorem sees_card (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (i : Corner) {y : V} (hy : y ∈ S.Y) :
    (nbr G (S.W i) y).card = if S.sees i y then 1 else 0 := by
  have hle : (nbr G (S.W i) y).card ≤ 1 := card_le_one.mpr fun p hp q hq =>
    S.common_unique_at hf hd hm i ((S.mem_Y _).mp hy).2.1
      ((S.mem_W ..).mp ((mem_nbr G).mp hp).1).1 ((mem_nbr G).mp hp).2
      ((S.mem_W ..).mp ((mem_nbr G).mp hq).1).1 ((mem_nbr G).mp hq).2
  split
  · next h => have hh := card_pos.mpr h; omega
  · next h => exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)

theorem sees_same_side (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (hi : ∀ i, I G (S.c i) = 0)
    {i j : Corner} {y : V} (hy : y ∈ S.Y) (hiy : S.sees i y) (hjy : S.sees j y) : i.1 = j.1 := by
  by_contra hn
  obtain ⟨w,hw⟩ := hjy
  obtain ⟨hw,hyw⟩ := (mem_nbr G).mp hw
  obtain ⟨hjw,hwn⟩ := (S.mem_W ..).mp hw
  have hw' := two_step_second G hf hd hm (show w ≠ S.c i from fun h => hwn (h ▸ S.corner_mem i)) ((S.adj ..).mpr hn) hjw
  exact no_inner_edge (hi i) ((S.Y_second hf hd hm i hy).mpr hiy) hw' hyw

theorem shared_label_independent (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (hi : ∀ i, I G (S.c i) = 0)
    {i : Corner} {y w : V} (hy : y ∈ S.Y) (hw : w ∈ S.Y) (hy' : S.sees i y) (hw' : S.sees i w) :
    ¬G.Adj y w :=
  no_inner_edge (hi i) ((S.Y_second hf hd hm i hy).mpr hy') ((S.Y_second hf hd hm i hw).mpr hw')

/-- Counting the twelve attachments at each of the four corners. -/
theorem labels_balance (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (hi : ∀ i, I G (S.c i) = 0) :
    (S.both false).card + (S.both true).card =
      10 + (S.Y.filter (fun y => ¬∃ i, S.sees i y)).card := by
  classical
  let hits := fun y => ∑ i : Corner, (if S.sees i y then 1 else 0 : ℕ)
  have ht : (∑ y ∈ S.Y, hits y) = 48 := by
    dsimp only [hits]
    rw [sum_comm]
    have he (i : Corner) : (∑ y ∈ S.Y, (if S.sees i y then 1 else 0 : ℕ)) = 12 := by
      rw [sum_congr rfl (g := fun y => (nbr G (S.W i) y).card) (fun y hy =>
        by simpa only using (S.sees_card hf hd hm i hy).symm), cross_swap G,← cross]
      exact S.W_cross_Y hf hd hm hi i
    simp only [he,sum_const,card_univ,Nat.nsmul_eq_mul]
    decide
  let both := fun j y => S.sees (j,false) y ∧ S.sees (j,true) y
  have he (y : V) (hy : y ∈ S.Y) :
      hits y + (if ¬∃ i, S.sees i y then 1 else 0) =
      1 + (if both false y then 1 else 0) + (if both true y then 1 else 0) := by
    have hh : (∃ i, S.sees i y) ↔ S.sees (false,false) y ∨ S.sees (false,true) y ∨
        S.sees (true,false) y ∨ S.sees (true,true) y := by
      constructor
      · rintro ⟨⟨b,c⟩,h⟩
        cases b <;> cases c <;> tauto
      · rintro (h|h|h|h) <;> exact ⟨_,h⟩
    have hn (b c : Bool) : ¬(S.sees (false,b) y ∧ S.sees (true,c) y) := by
      rintro ⟨h,h'⟩
      exact Bool.false_ne_true (S.sees_same_side hf hd hm hi hy h h')
    have := hn false false
    have := hn false true
    have := hn true false
    have H := hn true true
    simp only [hits,Fintype.sum_prod_type,Fintype.sum_bool,both,hh]
    by_cases h1 : S.sees (false,false) y <;> by_cases h2 : S.sees (false,true) y <;>
      by_cases h3 : S.sees (true,false) y <;> by_cases h4 : S.sees (true,true) y <;> simp_all
  have hsum := sum_congr rfl he
  simp only [sum_add_distrib, ht, ← card_filter, sum_const, Nat.nsmul_eq_mul,
    S.Y_card hf hd hm, Nat.mul_one] at hsum
  change 48 + (S.Y.filter (fun y => ¬∃ i, S.sees i y)).card = 38 + (S.both false).card + (S.both true).card at hsum
  omega

private theorem in_outer_of_exclusions {u x : V} (hx : x ∈ active G) (hne : x ≠ u)
    (ha : ¬G.Adj u x) (h2 : ∀ w, G.Adj u w → ¬G.Adj w x) : x ∈ outer G u := by
  apply mem_filter.mpr
  refine ⟨hx,le_of_not_gt fun hn => ?_⟩
  rcases near G hn with he | h | ⟨w,hw,hw'⟩
  · exact hne he.symm
  · exact ha h
  · exact h2 w hw hw'

theorem special_eq_W (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (hi : ∀ i, I G (S.c i) = 0) (i : Corner) :
    special G (S.c i) (S.c (Corner.opp i)) = S.W (Corner.opp i) := by
  let j := Corner.opp i
  ext x
  change x ∈ nbr G (outer G (S.c i)) (S.c j) ↔ _
  rw [mem_nbr,S.mem_W]
  constructor
  · rintro ⟨hx,hjx⟩
    refine ⟨hjx,?_⟩
    rintro hc
    obtain ⟨k,_,rfl⟩ := mem_image.mp hc
    have hside := (S.adj ..).mp hjx
    exact (outer_spec G hx).2.1 ((S.adj ..).mpr hside)
  · rintro ⟨hjx,hn⟩
    have hxj : x ∈ S.W j := (S.mem_W ..).mpr ⟨hjx,hn⟩
    have hni : ¬ G.Adj (S.c i) x := fun h => Corner.opp_ne i
      (S.W_unique hf hd hm hxj ((S.mem_W ..).mpr ⟨h,hn⟩))
    refine ⟨in_outer_of_exclusions (adj_active G hjx.symm) (fun h => hn (h ▸ S.corner_mem i)) hni ?_,hjx⟩
    intro p hip hpx
    rcases S.neighbor_corner hip with hp | hp
    · rcases mem_insert.mp hp with he | he
      · have hps := (S.square i).2.2 p (mem_insert.mpr (Or.inl he))
        exact no_triangle G hf hd hm.ge hjx hps.2 hpx.symm
      · have hps := (S.square i).2.2 p (mem_insert.mpr (Or.inr he))
        exact no_triangle G hf hd hm.ge hjx hps.2 hpx.symm
    · exact S.ring_independent hf hd hm hi ((S.mem_ring _).mpr ⟨i,hp⟩)
        ((S.mem_ring _).mpr ⟨j,hxj⟩) hpx

theorem both_iff (i : Corner) (y : V) : y ∈ S.both i.1 ↔
    y ∈ S.Y ∧ S.sees i y ∧ S.sees (Corner.opp i) y := by
  obtain ⟨b,c⟩ := i
  cases c <;> simp [both,Corner.opp,and_comm]

private theorem opposite_second (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (i : Corner) : S.c (Corner.opp i) ∈ secondLayer G (S.c i) :=
  (square_parents G hf hd hm (S.square i)).1

theorem a_on_W (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (hi : ∀ i, I G (S.c i) = 0) (i : Corner)
    {x : V} (hx : x ∈ S.W (Corner.opp i)) :
    a G (S.c i) x = 1 + (nbr G (S.both i.1) x).card := by
  let j := Corner.opp i
  have hxz := ((S.mem_W ..).mp hx).1.symm
  have hne : S.c j ∉ nbr G (S.both i.1) x := by
    intro h
    have hy := ((S.both_iff i _).mp ((mem_nbr G).mp h).1).1
    exact ((S.mem_Y _).mp hy).2.1 (S.corner_mem j)
  have he : nbr G (secondLayer G (S.c i)) x = insert (S.c j) (nbr G (S.both i.1) x) := by
    ext y
    rw [mem_insert,mem_nbr]
    constructor
    · rintro ⟨hy,hxy⟩
      rcases S.W_neighbors hf hd hm hi hx hxy with hz | hY
      · exact Or.inl hz
      · have hjy : S.sees j y := ⟨x,(mem_nbr G).mpr ⟨hx,hxy.symm⟩⟩
        exact Or.inr ((mem_nbr G).mpr ⟨(S.both_iff i y).mpr
          ⟨hY,(S.Y_second hf hd hm i hY).mp hy,hjy⟩,hxy⟩)
    · rintro (rfl | hy)
      · exact ⟨S.opposite_second hf hd hm i,hxz⟩
      · obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
        obtain ⟨hY,hiy,_⟩ := (S.both_iff i y).mp hy
        exact ⟨(S.Y_second hf hd hm i hY).mpr hiy,hxy⟩
  rw [a,he,card_insert_of_notMem hne,Nat.add_comm]

theorem side_bound (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (hi : ∀ i, I G (S.c i) = 0) (i : Corner) :
    3*(S.both i.1).card + (∑ x ∈ outer G (S.c i) \ S.W (Corner.opp i), loss G (S.c i) x) ≤ 17 := by
  have h := corner_budget G hf hd hm (S.square i)
  dsimp only at h
  rw [S.special_eq_W hf hd hm hi i, sum_congr rfl (fun x hx => S.a_on_W hf hd hm hi i hx),
    sum_add_distrib,sum_const,Nat.nsmul_eq_mul,S.W_card hf hd hm, cross_swap G,
    ← cross, cross_const G (k := 1),hi] at h
  · omega
  · intro y hy
    obtain ⟨hY,_,hjy⟩ := (S.both_iff i y).mp hy
    rw [S.sees_card hf hd hm _ hY,ite_eq_left hjy]

end
end H35.SquareFrame
#print axioms H35.SquareFrame.labels_balance
#print axioms H35.SquareFrame.side_bound

namespace H35.SquareFrame
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] (S : SquareFrame G)

private theorem all_labeled (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (hi : ∀ i, I G (S.c i) = 0) :
    (S.both false).card = 5 ∧ (S.both true).card = 5 ∧ ∀ y ∈ S.Y, ∃ i, S.sees i y := by
  classical
  have hf' := S.side_bound hf hd hm hi (false,false)
  have ht' := S.side_bound hf hd hm hi (true,false)
  have hs := S.labels_balance hf hd hm hi
  change 3*(S.both false).card + _ ≤ 17 at hf'
  change 3*(S.both true).card + _ ≤ 17 at ht'
  refine ⟨by omega,by omega,?_⟩
  have h0 : (S.Y.filter (fun y => ¬∃ i, S.sees i y)).card = 0 := by omega
  intro y hy
  by_contra hn
  have hpos : 0 < (S.Y.filter (fun y => ¬∃ i, S.sees i y)).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hn⟩⟩
  omega

private theorem sees_both {y : V} {side : Bool} (hy : y ∈ S.both side) (i : Corner)
    (hi : i.1 = side) : S.sees i y := by
  obtain ⟨_,h0,h1⟩ := mem_filter.mp hy
  obtain ⟨v,b⟩ := i
  change v = side at hi
  subst v
  cases b <;> assumption

private theorem dual_outer (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (hi : ∀ i, I G (S.c i) = 0)
    {i : Corner} {y : V} (hy : y ∈ S.both (!i.1)) :
    y ∈ outer G (S.c i) \ S.W (Corner.opp i) := by
  obtain ⟨hyY,hse,_⟩ := mem_filter.mp hy
  obtain ⟨hactive,hn,hr⟩ := (S.mem_Y y).mp hyY
  apply mem_sdiff.mpr
  refine ⟨in_outer_of_exclusions hactive (fun h => hn (h ▸ S.corner_mem i)) (S.Y_not_adj hyY i) ?_,
    fun h => hr ((S.mem_ring _).mpr ⟨_,h⟩)⟩
  intro p hip hpy
  have hsec := two_step_second G hf hd hm (show y ≠ S.c i from fun h => hn (h ▸ S.corner_mem i)) hip hpy
  have his := (S.Y_second hf hd hm i hyY).mp hsec
  have hh := S.sees_same_side hf hd hm hi hyY his hse
  simp at hh

private theorem dual_degree (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (hi : ∀ i, I G (S.c i) = 0)
    (hall : ∀ y ∈ S.Y, ∃ i, S.sees i y) (i : Corner) {y : V} (hy : y ∈ S.both (!i.1)) :
    7 ≤ a G (S.c i) y + a G (S.c (Corner.opp i)) y := by
  let j := Corner.opp i
  let A := nbr G (secondLayer G (S.c i)) y
  let B := nbr G (secondLayer G (S.c j)) y
  have hyY := (mem_filter.mp hy).1
  have w2 (k l : Corner) {x : V} (hside : k.1 ≠ l.1) (hx : x ∈ S.W l) :
      x ∈ secondLayer G (S.c k) := by
    obtain ⟨hlx,hn⟩ := (S.mem_W ..).mp hx
    exact two_step_second G hf hd hm (fun h => hn (h ▸ S.corner_mem k)) ((S.adj ..).mpr hside) hlx
  have hwAB (k : Corner) (hk : k.1 = !i.1) {x : V} (hx : x ∈ S.W k) (hyx : G.Adj y x) :
      x ∈ A ∩ B := by
    have hne : i.1 ≠ k.1 := by simp [hk]
    exact mem_inter.mpr ⟨(mem_nbr G).mpr ⟨w2 i k hne hx,hyx⟩,(mem_nbr G).mpr ⟨w2 j k hne hx,hyx⟩⟩
  have hsub : G.neighborFinset y ⊆ A ∪ B := by
    intro x hx
    have hyx : G.Adj y x := by simpa using hx
    have hn : x ∉ S.corners := by
      rintro h
      obtain ⟨k,_,rfl⟩ := mem_image.mp h
      exact S.Y_not_adj hyY k hyx.symm
    by_cases hr : x ∈ S.ring
    · obtain ⟨k,hk⟩ := (S.mem_ring _).mp hr
      have hky : S.sees k y := ⟨x,(mem_nbr G).mpr ⟨hk,hyx⟩⟩
      have hside := S.sees_same_side hf hd hm hi hyY hky (mem_filter.mp hy).2.1
      exact mem_union_left _ (mem_inter.mp (hwAB k hside hk hyx)).1
    · have hxY := (S.mem_Y _).mpr ⟨adj_active G hyx.symm,hn,hr⟩
      obtain ⟨k,hk⟩ := hall x hxY
      have hside : i.1 = k.1 := by
        by_contra hn'
        have he : k.1 = !i.1 := Bool.eq_not_of_ne (Ne.symm hn')
        exact S.shared_label_independent hf hd hm hi hyY hxY (S.sees_both hy k he) hk hyx
      rcases Corner.opposite_or_eq i k hside with he | he
      · subst k
        exact mem_union_left _ ((mem_nbr G).mpr ⟨(S.Y_second hf hd hm i hxY).mpr hk,hyx⟩)
      · subst k
        exact mem_union_right _ ((mem_nbr G).mpr ⟨(S.Y_second hf hd hm j hxY).mpr hk,hyx⟩)
  obtain ⟨p,hp⟩ := (mem_filter.mp hy).2.1
  obtain ⟨q,hq⟩ := (mem_filter.mp hy).2.2
  obtain ⟨hp,hyp⟩ := (mem_nbr G).mp hp
  obtain ⟨hq,hyq⟩ := (mem_nbr G).mp hq
  have hp' := hwAB (!i.1,false) rfl hp hyp
  have hq' := hwAB (!i.1,true) rfl hq hyq
  have hn : p ≠ q := by
    rintro rfl
    have h := S.W_unique hf hd hm hp hq
    exact Bool.false_ne_true (congrArg Prod.snd h)
  have h₂ := one_lt_card.mpr ⟨p,hp',q,hq',hn⟩
  have h₁ := card_le_card hsub
  rw [card_neighborFinset_eq_degree,regular_of_large G hf hd hm.ge y ((S.mem_Y _).mp hyY).1] at h₁
  have h := card_union_add_card_inter A B
  change 7 ≤ A.card+B.card
  omega

/-- Every square has a corner with an internal second-layer edge (§6.2). -/
theorem has_pentagon_corner (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) : ∃ i, I G (S.c i) = 1 := by
  by_contra! hn
  have hi (i : Corner) : I G (S.c i) = 0 := by
    have hs := S.square i
    have hB := (square_iff_B G hf hd hm (S.c i)).mp ⟨_,_,hs⟩
    have hb := root_budget_135 G hf hd hm (square_parents G hf hd hm hs).2.2
    have := hn i
    omega
  obtain ⟨h5,h5',hall⟩ := S.all_labeled hf hd hm hi
  let i : Corner := (false,false)
  let j := Corner.opp i
  let D := S.both true
  have hbudget (k : Corner) (hk : k.1 = false) :
      (∑ y ∈ outer G (S.c k) \ S.W (Corner.opp k), loss G (S.c k) y) ≤ 2 := by
    have h := S.side_bound hf hd hm hi k
    rw [hk,h5] at h
    omega
  have hle (k : Corner) (hk : k.1 = false) : (∑ y ∈ D, loss G (S.c k) y) ≤ 2 := by
    apply le_trans _ (hbudget k hk)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro y hy
    exact S.dual_outer hf hd hm hi (i := k) (by simpa only [hk,Bool.not_false] using hy)
  have hterm (y : V) (hy : y ∈ D) : 2 ≤ loss G (S.c i) y + loss G (S.c j) y := by
    have h := S.dual_degree hf hd hm hi hall i hy
    have h₁ := ab_eq G hf hd hm (mem_sdiff.mp (S.dual_outer hf hd hm hi (i := i) hy)).1
    have h₂ := ab_eq G hf hd hm (mem_sdiff.mp (S.dual_outer hf hd hm hi (i := j) hy)).1
    change 7 ≤ a G (S.c i) y + a G (S.c j) y at h
    have hbig (k : Corner) (ha : 4 ≤ a G (S.c k) y) (hh : a G (S.c k) y + b G (S.c k) y = 5) :
        2 ≤ loss G (S.c k) y := by
      unfold loss
      have hc : a G (S.c k) y = 4 ∨ a G (S.c k) y = 5 := by omega
      rcases hc with he | he
      · rw [he,show b G (S.c k) y = 1 by omega]
      · rw [he,show b G (S.c k) y = 0 by omega]
        decide
    by_cases ha : 4 ≤ a G (S.c i) y
    · have := hbig i ha h₁; omega
    · have := hbig j (by omega) h₂; omega
  have hh := sum_le_sum hterm
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,show D.card = 5 from h5'] at hh
  have := hle i rfl
  have := hle j rfl
  omega

end
end H35.SquareFrame
#print axioms H35.SquareFrame.has_pentagon_corner

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem frame_of_square (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) {u z : V} {P : Finset V} (hs : SquareAt G u z P) :
    Nonempty (SquareFrame G) := by
  obtain ⟨v,w,hvw,he⟩ := card_eq_two.mp hs.2.1
  obtain ⟨huv,hzv⟩ := hs.2.2 v (he ▸ mem_insert_self ..)
  obtain ⟨huw,hzw⟩ := hs.2.2 w (he ▸ mem_insert_of_mem (mem_singleton_self _))
  let c : Corner → V := fun (p,q) => if p then (if q then w else v) else (if q then z else u)
  have huz := hs.1
  have h₁ := huv.ne
  have h₂ := hzv.ne
  have h₃ := huw.ne
  have h₄ := hzw.ne
  have hinj : Function.Injective c := by
    rintro ⟨a,b⟩ ⟨d,e⟩
    cases a <;> cases b <;> cases d <;> cases e <;> simp_all [c,ne_comm]
  refine ⟨⟨⟨c,hinj⟩,?_⟩⟩
  have ht₁ := no_triangle G hf hd hm.ge huv.symm hzv.symm
  have ht₂ := no_triangle G hf hd hm.ge huv huw
  rintro ⟨a,b⟩ ⟨d,e⟩
  cases a <;> cases b <;> cases d <;> cases e <;>
    simp [c,huv,hzv,huw,hzw,huv.symm,huw.symm,hzv.symm,hzw.symm,ht₁,ht₂,
      show ¬G.Adj z u from fun h => ht₁ h.symm,show ¬G.Adj w v from fun h => ht₂ h.symm]

private theorem zero_of_inactive {u : V} (hu : u ∉ active G) : B G u = 0 ∧ I G u = 0 := by
  have he : secondLayer G u = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨w,huw,_⟩ := (mem_filter.mp hx).2.2.2
    exact hu (adj_active G huw)
  have hI : cross G (secondLayer G u) (secondLayer G u) = 2*I G u := internal_handshake G _
  have hzero : I G u = 0 := by simp only [he,cross,sum_empty] at hI; omega
  exact ⟨by simp [B,he],hzero⟩

/-- The three branches which need local profile enumeration. Includes the
exclusion of J=0 and the counting argument for a square with no pentagons. -/
theorem root_branches (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) :
    (∃ u, G.degree u = 5 ∧ B G u = 0 ∧ I G u = 3) ∨
    ((∀ v, B G v = 0) ∧ ∃ u, G.degree u = 5 ∧ (I G u = 2 ∨ I G u = 1) ∧ ∀ v, I G v ≤ I G u) ∨
    ((∀ v, I G v ≤ 2) ∧ ∃ u, G.degree u = 5 ∧ B G u = 1 ∧ I G u = 1) := by
  have bound (v : V) : 10*B G v + 5*I G v ≤ 18 := by
    by_cases hv : v ∈ active G
    · exact root_budget_135 G hf hd hm (regular_of_large G hf hd hm.ge v hv)
    · obtain ⟨hB,hI⟩ := zero_of_inactive G hv
      omega
  by_cases h3 : ∃ u, I G u = 3
  · obtain ⟨u,hu⟩ := h3
    have h := bound u
    have hact : u ∈ active G := by by_contra hn; have := (zero_of_inactive G hn).2; omega
    exact Or.inl ⟨u,regular_of_large G hf hd hm.ge u hact,by omega,hu⟩
  have hmax (v : V) : I G v ≤ 2 := by
    have := bound v
    have h : I G v ≠ 3 := fun he => h3 ⟨v,he⟩
    omega
  by_cases hB : ∀ v, B G v = 0
  · refine Or.inr (Or.inl ⟨hB,?_⟩)
    obtain ⟨w,hw⟩ := exists_degree_five G hf hd (by omega)
    obtain ⟨u,hu,hM⟩ := exists_max_image univ (I G) ⟨w,mem_univ _⟩
    have hle (v : V) := hM v (mem_univ _)
    have hne : I G u ≠ 0 := fun he => no_free_J_zero G hf hd hm hB (fun v => by have := hle v; omega)
    have hact : u ∈ active G := by by_contra hn; exact hne (zero_of_inactive G hn).2
    exact ⟨u,regular_of_large G hf hd hm.ge u hact,by have := hmax u; omega,hle⟩
  · push Not at hB
    obtain ⟨v,hv⟩ := hB
    obtain ⟨z,P,hs⟩ := (square_iff_B G hf hd hm v).mpr hv
    obtain ⟨S⟩ := frame_of_square G hf hd hm hs
    obtain ⟨i,hi⟩ := S.has_pentagon_corner hf hd hm
    have hu := (square_parents G hf hd hm (S.square i)).2.2
    have hpos := (square_iff_B G hf hd hm _).mp ⟨_,_,S.square i⟩
    have := bound (S.c i)
    exact Or.inr (Or.inr ⟨hmax,S.c i,hu,by omega,hi⟩)

end
end H35
#print axioms H35.root_branches

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Distinct paths in a direction give distinct intermediate vertices of a square. -/
theorem repeated_direction_square {u v x : V} (hv : v ∈ firstLayer G u) (hx : x ∈ outer G u)
    (hrep : 2 ≤ pathsVia G u v x) : ∃ P, SquareAt G v x P := by
  obtain ⟨P,hP,h2⟩ := exists_subset_card_eq (show 2 ≤ (nbr G (nbr G (secondLayer G u) v) x).card from hrep)
  refine ⟨P,fun he => (outer_spec G hx).2.1 (he ▸ (show G.Adj u v by simpa [firstLayer] using hv)),
    h2,fun w hw => ?_⟩
  obtain ⟨hw',hxw⟩ := (mem_nbr G).mp (hP hw)
  exact ⟨((mem_nbr G).mp hw').2,hxw⟩

theorem path_count_bound (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) {u v x : V} (hv : v ∈ firstLayer G u) (hx : x ∈ outer G u) :
    pathsVia G u v x ≤ 2 := by
  have hsub : nbr G (nbr G (secondLayer G u) v) x ⊆ nbr G (firstLayer G v) x := by
    intro y hy
    obtain ⟨hy',hxy⟩ := (mem_nbr G).mp hy
    exact (mem_nbr G).mpr ⟨by simpa [firstLayer] using ((mem_nbr G).mp hy').2,hxy⟩
  exact (card_le_card hsub).trans (no_K23 G hf hd hm
    (fun he => (outer_spec G hx).2.1 (he ▸ (show G.Adj u v by simpa [firstLayer] using hv))))

theorem repeated_direction_unique (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) {u v x y : V} (hv : v ∈ firstLayer G u)
    (hx : x ∈ outer G u) (hy : y ∈ outer G u) (hrx : 2 ≤ pathsVia G u v x)
    (hry : 2 ≤ pathsVia G u v y) : x = y := by
  obtain ⟨_,h⟩ := repeated_direction_square G hv hx hrx
  obtain ⟨_,h'⟩ := repeated_direction_square G hv hy hry
  exact (squares_vertex_disjoint G hf hd hm h h').1

theorem incidence_sum (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (u : V) :
    (∑ v ∈ firstLayer G u, incidence G u v) = 2 * I G u := by
  have clean := clean_opposite_135 G hf hd hm
  unfold incidence cross
  rw [weighted_swap G]
  calc
    _ = cross G (secondLayer G u) (secondLayer G u) := by
      apply sum_congr rfl
      intro w hw
      by_cases h : (nbr G (secondLayer G u) w).Nonempty
      · simp [clean u w hw h]
      · simp [not_nonempty_iff_eq_empty.mp h]
    _ = _ := internal_handshake G _

theorem direction_paths_budget (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) {u v : V} (hu : G.degree u = 5) (hv : v ∈ firstLayer G u) :
    (∑ x ∈ outer G u, pathsVia G u v x) + incidence G u v +
    (∑ w ∈ nbr G (secondLayer G u) v, ((nbr G (firstLayer G u) w).card - 1)) = 16 := by
  rw [show (∑ x ∈ outer G u, pathsVia G u v x) = cross G (nbr G (secondLayer G u) v) (outer G u) from
    cross_swap G _ _]
  unfold incidence cross
  rw [← sum_add_distrib, ← sum_add_distrib, sum_congr rfl (g := fun _ => 4)]
  · simp [(first_saturated G hf hd hm.ge hu v hv).1]
  · intro w hw
    have hw' := ((mem_nbr G).mp hw).1
    have h := second_degree_eq G hw'
    rw [regular_of_large G hf hd hm.ge w (mem_filter.mp hw').1] at h
    have := second_parent G hw'
    omega

theorem repeats_budget (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) {u v x : V} (hv : v ∈ firstLayer G u) (hx : x ∈ outer G u)
    (hrep : 2 ≤ pathsVia G u v x) :
    2*incidence G u v + cross G (seen G u v) (seen G u v) ≤ 2 := by
  obtain ⟨P,hs⟩ := repeated_direction_square G hv hx hrep
  have hb := (square_iff_B G hf hd hm v).mp ⟨_,_,hs⟩
  have h := root_budget_135 G hf hd hm (square_parents G hf hd hm hs).2.2
  have he := incidence_overlap_bound G hf hd hm (clean_opposite_135 G hf hd hm) hv
  omega

/-- A repeated direction at a given vertex costs its full internal degree in excess. -/
theorem duplicates_bound (hf : ¬ Erdos934.HasFarEdges G 3) {u : V} (hu : G.degree u = 5) :
    2*(∑ x ∈ outer G u, duplicates G u x*b G u x) ≤ twiceSlack G u := by
  rw [duplicate_slack G hf hu]; omega

theorem duplicates_paths (u x : V) : duplicates G u x =
    ∑ v ∈ firstLayer G u, (pathsVia G u v x - 1) := by
  let F := firstLayer G u
  let D := directions G u x
  have hterm (v : V) (hv : v ∈ F) :
      (if v ∈ D then 1 else 0) + (pathsVia G u v x - 1) = pathsVia G u v x := by
    by_cases h : v ∈ D
    · have := (direction_iff_path G hv x).mp h
      simp only [h,ite_true]; omega
    · have hh : pathsVia G u v x = 0 := by
        by_contra hn
        exact h ((direction_iff_path G hv x).mpr (Nat.pos_of_ne_zero hn))
      simp [h,hh]
  have h := sum_congr rfl hterm
  simp only [sum_add_distrib,← card_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (show D ⊆ F from directions_subset G u x)] at h
  change D.card + _ = _ at h
  rw [pathsVia_sum G] at h
  unfold duplicates
  change _ - D.card = _
  change D.card + (∑ v ∈ firstLayer G u, (pathsVia G u v x-1)) = weight G u x at h
  omega

theorem direction_at_one_duplicate {u x : V} (hdup : duplicates G u x = 1) :
    ∃ v ∈ firstLayer G u, pathsVia G u v x = 2 ∧
      ∀ w ∈ firstLayer G u, w ≠ v → pathsVia G u w x ≤ 1 := by
  rw [duplicates_paths] at hdup
  let f := fun v => pathsVia G u v x-1
  let F := firstLayer G u
  change ∑ v ∈ F, f v = 1 at hdup
  obtain ⟨v,hv,hne⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ v ∈ F, f v) ≠ 0 by omega)
  have hpos : f v=1 := by have := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hv; omega
  refine ⟨v,hv,by dsimp [f] at hpos; omega,?_⟩
  intro w hw hwv
  have hh := sum_erase_add F f hv
  have hle := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hwv,hw⟩)
  change f w ≤ ∑ x ∈ F.erase v, f x at hle
  have hz : f w = 0 := by omega
  dsimp [f] at hz
  omega

end
end H35
#print axioms H35.repeats_budget

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem term_le_total {α : Type*} (S : Finset α) (f : α → ℕ) {x} (hx : x ∈ S) :
    f x ≤ ∑ t ∈ S, f t := single_le_sum (fun _ _ => Nat.zero_le _) hx

/-- First-layer shapes at I=3, including multiplicity and uniqueness of the
exceptional vertex. Edge types are determined by direction coverage and slack. -/
theorem I_three_shapes (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) {u : V} (hu : G.degree u = 5) (hi : I G u = 3) :
    let U := outer G u
    let dup := fun x => duplicates G u x
    ((nj G u 4 = 0 ∧ (∀ x ∈ U, (a G u x = 2 ∧ dup x = 0) ∨
          (a G u x = 3 ∧ dup x ≤ 1)) ∧ ((U.filter (fun x => 0 < dup x)).card ≤ 1)) ∨
     (∃ t ∈ U, a G u t = 4 ∧ dup t ≤ 1 ∧
       (∀ x ∈ U, x ≠ t → (a G u x = 2 ∨ a G u x = 3) ∧ dup x = 0))) := by
  let U := outer G u
  let d := duplicates G u
  let f := fun x => d x*b G u x
  obtain ⟨hb,h1,h5,hcases⟩ := I_three_histogram G hf hd hm hu hi
  have hd0 := duplicates_bound G hf hu
  change 2*(∑ x ∈ U, f x) ≤ twiceSlack G u at hd0
  have zero_excludes (j : ℕ) (hz : nj G u j = 0) (x : V) (hx : x ∈ U) : a G u x ≠ j := by
    intro he
    have : 0 < nj G u j := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
    omega
  have ht (x : V) (hx : x ∈ U) : a G u x = 2 ∨ a G u x = 3 ∨ a G u x = 4 := by
    have := zero_excludes 1 h1 x hx
    have := zero_excludes 5 h5 x hx
    have := outer_has_parent G hf hd hm hu hx
    have := ab_eq G hf hd hm hx
    omega
  rcases hcases with ⟨_,_,h4,he⟩ | ⟨_,_,h4,he⟩
  · left
    have ha23 (x : V) (hx : x ∈ U) : a G u x=2 ∨ a G u x=3 := by
      have := ht x hx
      have := zero_excludes 4 h4 x hx
      omega
    have hshape (x : V) (hx : x ∈ U) : (a G u x=2 ∧ d x=0) ∨ (a G u x=3 ∧ d x≤1) := by
      have hxle := term_le_total U f hx
      have hab := ab_eq G hf hd hm hx
      rcases ha23 x hx with ha | ha
      · left
        refine ⟨ha,?_⟩
        obtain ⟨y,hy⟩ := card_pos.mp (show 0 < b G u x by omega)
        obtain ⟨hy',hxy⟩ := (mem_nbr G).mp hy
        have hcov := card_union_le (directions G u x) (directions G u y)
        rw [directions_cover G hf hx hy' hxy,show (firstLayer G u).card = 5 from hu] at hcov
        have hly := directions_le_weight G u y
        have hlx := directions_le_weight G u x
        rw [weight_of_B_zero G hb] at hly hlx
        have := ha23 y hy'
        dsimp [d,duplicates]
        rw [weight_of_B_zero G hb]
        omega
      · right
        refine ⟨ha,?_⟩
        change d x * b G u x ≤ _ at hxle
        rw [show b G u x=2 by omega] at hxle
        omega
    refine ⟨h4,hshape,?_⟩
    let T := U.filter (fun x => 0 < d x)
    have hle : 2*T.card ≤ ∑ x ∈ T, f x := by
      calc
        _ = ∑ _x ∈ T, 2 := by simp [Nat.mul_comm]
        _ ≤ _ := by
          apply sum_le_sum
          intro x hx
          obtain ⟨hx,hpos⟩ := mem_filter.mp hx
          have h := hshape x hx
          have hab := ab_eq G hf hd hm hx
          change 2 ≤ d x*b G u x
          rw [show b G u x=2 by omega]
          omega
    have hsub := sum_le_sum_of_subset_of_nonneg (show T ⊆ U from filter_subset _ _) (f := f)
      (fun _ _ _ => Nat.zero_le _)
    change T.card ≤ 1
    omega
  · right
    obtain ⟨t,hT⟩ := card_eq_one.mp h4
    have ht' : t ∈ level G u 4 := hT ▸ mem_singleton_self _
    obtain ⟨htu,hat⟩ := mem_filter.mp ht'
    have htle := term_le_total U f htu
    have hab := ab_eq G hf hd hm htu
    change d t*b G u t ≤ _ at htle
    rw [show b G u t=1 by omega, Nat.mul_one] at htle
    refine ⟨t,htu,hat,(show d t ≤ 1 by omega),?_⟩
    intro x hx hxt
    have hn : a G u x ≠ 4 := by
      intro ha
      exact hxt (mem_singleton.mp (hT ▸ (mem_filter.mpr ⟨hx,ha⟩ : x ∈ level G u 4)))
    have hh := ht x hx
    have h23 : a G u x = 2 ∨ a G u x = 3 := by omega
    have hxle := term_le_total U f hx
    have hab := ab_eq G hf hd hm hx
    change d x*b G u x ≤ _ at hxle
    refine ⟨h23,?_⟩
    change d x = 0
    rcases h23 with h2 | h3
    · rw [show b G u x = 3 by omega] at hxle
      omega
    · rw [show b G u x = 2 by omega] at hxle
      omega

end
end H35
#print axioms H35.I_three_shapes

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A single orientation of every internal edge, independent of the input labelling. -/
def rank (x : V) : ℕ := (Fintype.equivFin V x).val
theorem rank_injective : Function.Injective (rank (V := V)) := fun _ _ h =>
  (Fintype.equivFin V).injective (Fin.ext h)

def arrows (U : Finset V) := (U ×ˢ U).filter (fun e => G.Adj e.1 e.2)
def edgesIn (U : Finset V) := (arrows G U).filter (fun e => rank e.1 < rank e.2)

theorem mem_arrows {U : Finset V} {x y : V} : (x,y) ∈ arrows G U ↔ x ∈ U ∧ y ∈ U ∧ G.Adj x y := by
  simp [arrows,and_assoc]
theorem mem_edgesIn {U : Finset V} {x y : V} :
    (x,y) ∈ edgesIn G U ↔ x ∈ U ∧ y ∈ U ∧ G.Adj x y ∧ rank x < rank y := by
  simp [edgesIn,mem_arrows,and_assoc]

theorem edgesIn_sum (U : Finset V) (f : V → V → ℕ) (hsym : ∀ a b, f a b = f b a) :
    2*(∑ e ∈ edgesIn G U, f e.1 e.2) = ∑ x ∈ U, ∑ y ∈ nbr G U x, f x y := by
  let F := edgesIn G U
  let T := arrows G U
  have hrev : (T \ F) = F.image Prod.swap := by
    ext ⟨x,y⟩
    simp only [F,T,mem_sdiff,mem_arrows,mem_edgesIn,mem_image]
    constructor
    · rintro ⟨⟨hx,hy,hxy⟩,h⟩
      have hn : rank x ≠ rank y := fun he => hxy.ne (rank_injective he)
      exact ⟨(y,x),(mem_edgesIn G).mpr ⟨hy,hx,hxy.symm,by by_contra! hle; exact h ⟨hx,hy,hxy,by omega⟩⟩,rfl⟩
    · rintro ⟨⟨v,w⟩,hh,hs⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
      obtain ⟨hv,hw,hvw,hr⟩ := (mem_edgesIn G).mp hh
      exact ⟨⟨hw,hv,hvw.symm⟩,fun hn => (Nat.lt_asymm hr hn.2.2.2)⟩
  have hh := sum_sdiff (show F ⊆ T from filter_subset _ _) (f := fun e => f e.1 e.2)
  rw [hrev, sum_image (fun a _ b _ h => Prod.swap_injective h)] at hh
  have he : (∑ e ∈ F, f e.swap.1 e.swap.2) = ∑ e ∈ F, f e.1 e.2 :=
    sum_congr rfl (fun _ _ => hsym ..)
  change _ + _ = _ at hh
  rw [he] at hh
  calc
    _ = ∑ e ∈ T, f e.1 e.2 := by rw [two_mul]; exact hh
    _ = _ := by simp only [T,arrows,Finset.sum_filter,Finset.sum_product,nbr]

theorem undirected_slack (u : V) :
    2*(∑ e ∈ edgesIn G (outer G u), (weight G u e.1 + weight G u e.2 - 5)) = twiceSlack G u :=
  edgesIn_sum G (outer G u) (fun x y => weight G u x + weight G u y - 5) (fun a b => by rw [Nat.add_comm])

/-- At a square root on a pentagon, the three special vertices have one, two
or three parents. Every other outer vertex has two, three or four parents. -/
structure SquareTypes (u z : V) : Prop where
  inside : ∀ x ∈ special G u z, 1 ≤ a G u x ∧ a G u x ≤ 3
  outside : ∀ x ∈ outer G u, x ∉ special G u z → 2 ≤ a G u x ∧ a G u x ≤ 4
  budget : twiceSlack G u + 4*((outer G u \ special G u z).filter (fun x => a G u x = 4)).card =
    2*((special G u z).filter (fun x => a G u x=2)).card
  heavy : 2*(2*((special G u z).filter (fun x => a G u x = 3)).card +
    ((outer G u \ special G u z).filter (fun x => a G u x=4)).card) ≤ twiceSlack G u

theorem square_pentagon_types (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) {u z : V} {P : Finset V} (hsq : SquareAt G u z P) (hi : I G u=1) :
    SquareTypes G u z := by
  let U := outer G u
  let X := special G u z
  let c := charge G u z
  have bgt := square_budget G hf hd hm hsq
  have hu := (square_parents G hf hd hm hsq).2.2
  have h := bgt.budget
  change 2*(∑ x ∈ U,c x)+twiceSlack G u+10*I G u=16 at h
  have types := square_outer_types G hf hd hm hsq
  have hxU : X ⊆ U := filter_subset _ _
  have hin (x : V) (hx : x ∈ X) : 1 ≤ a G u x ∧ a G u x ≤ 3 := by
    have hp := outer_has_parent G hf hd hm hu (hxU hx)
    have hh := types.1 x hx
    have hl := term_le_total U c (hxU hx)
    refine ⟨hp,?_⟩
    by_contra! hn
    have hv : a G u x=4 := by omega
    have hc : c x=4 := by simp [c,charge_table G hf hd hm (hxU hx),show x ∈ special G u z from hx,hv]
    omega
  have hout (x : V) (hx : x ∈ U) (hn : x ∉ X) : 2 ≤ a G u x ∧ a G u x ≤ 4 := by
    have hp := types.2 x hx hn
    have hh := ab_eq G hf hd hm hx
    have hl := term_le_total U c hx
    refine ⟨hp,?_⟩
    by_contra! h'
    have hv : a G u x=5 := by omega
    have hc : c x=6 := by simp [c,charge_table G hf hd hm hx,show x ∉ special G u z from hn,hv]
    omega
  let s := (X.filter fun x => a G u x=2).card
  let t := (X.filter fun x => a G u x=3).card
  let n := ((U \ X).filter fun x => a G u x=4).card
  have hX (x : V) (hx : x ∈ X) : c x + (if a G u x=2 then 1 else 0) = 1 := by
    obtain ⟨h1,h3⟩ := hin x hx
    simp only [c,charge_table G hf hd hm (hxU hx),ite_eq_left (show x ∈ special G u z from hx)]
    interval_cases a G u x <;> decide
  have hY (x : V) (hx : x ∈ U \ X) : c x = 2*(if a G u x=4 then 1 else 0) := by
    obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
    obtain ⟨h2,h4⟩ := hout x hx' hn
    simp only [c,charge_table G hf hd hm hx',if_neg (show x ∉ special G u z from hn)]
    interval_cases a G u x <;> decide
  have hxc := sum_congr rfl hX
  have hyc := sum_congr rfl hY
  rw [sum_add_distrib,← card_filter,sum_const,Nat.nsmul_eq_mul,mul_one] at hxc
  rw [← mul_sum,← card_filter] at hyc
  have hsplit := sum_sdiff hxU (f := c)
  have hxc3 := bgt.special_card
  change X.card=3 at hxc3
  change (∑ x ∈ X,c x)+s=X.card at hxc
  change (∑ x ∈ U\X,c x)=2*n at hyc
  have hb : twiceSlack G u + 4*n = 2*s := by omega
  refine ⟨hin,hout,hb,?_⟩
  let f := fun x => if weight G u x=4 then 1 else 0
  have hw (x : V) (hx : x ∈ U) : 2 ≤ weight G u x := by
    rw [weight,bgt.q_count x hx]
    split
    · next hh => have := (hin x hh).1; omega
    · next hh => exact (hout x hx hh).1
  have hed (x y : V) (hx : x ∈ U) (hy : y ∈ U) :
      f x + f y ≤ weight G u x + weight G u y - 5 := by
    have := hw x hx
    have := hw y hy
    dsimp only [f]
    split <;> split <;> omega
  have hsum : (∑ x ∈ U, ∑ y ∈ nbr G U x, (f x+f y)) ≤ twiceSlack G u :=
    sum_le_sum fun x hx => sum_le_sum fun y hy => hed x y hx ((mem_nbr G).mp hy).1
  rw [endpoints_sum] at hsum
  have hxs (x : V) (hx : x ∈ X) : f x*b G u x=2*(if a G u x=3 then 1 else 0) := by
    obtain ⟨h1,h3⟩ := hin x hx
    have hab := ab_eq G hf hd hm (hxU hx)
    simp only [f,weight,bgt.q_count x (hxU hx),ite_eq_left (show x ∈ special G u z from hx)]
    split <;> split <;> omega
  have hys (x : V) (hx : x ∈ U\X) : f x*b G u x=(if a G u x=4 then 1 else 0) := by
    obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
    have hab := ab_eq G hf hd hm hx'
    simp only [f,weight,bgt.q_count x hx',if_neg (show x ∉ special G u z from hn),Nat.add_zero]
    split <;> omega
  have hxs' := sum_congr rfl hxs
  have hys' := sum_congr rfl hys
  rw [← mul_sum,← card_filter] at hxs'
  rw [← card_filter] at hys'
  have htotal := sum_sdiff hxU (f := fun x => f x*b G u x)
  change (∑ x ∈ X,_) = 2*t at hxs'
  change (∑ x ∈ U\X,_) = n at hys'
  change 2*(∑ x ∈ U,_) ≤ _ at hsum
  change 2*(2*t+n) ≤ _
  omega

end
end H35
#print axioms H35.square_pentagon_types

namespace H35
open Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem endpoint_active {x y : V} (h : G.Adj x y) : x ∈ active G := adj_active G h

theorem endpoints_near (hf : ¬Erdos934.HasFarEdges G 3) {u v w x : V}
    (hu : G.Adj u v) (hw : G.Adj w x) :
    ∃ a ∈ ({u,v} : Finset V), ∃ b ∈ ({w,x} : Finset V),
      a=b ∨ G.Adj a b ∨ ∃ z, G.Adj a z ∧ G.Adj z b := by
  obtain ⟨a,ha,b,hb,h⟩ := close_edges G hf hu hw
  exact ⟨a,ha,b,hb,near G h⟩

end
end H35

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of vertices in the right part which see both vertices of a pair. -/
def commonIn (R p : Finset V) := R.filter (fun y => ∀ x ∈ p, G.Adj x y)

theorem two_paths_count (L R : Finset V) :
    (∑ p ∈ L.powersetCard 2, (commonIn G R p).card) =
    ∑ y ∈ R, ((nbr G L y).card).choose 2 := by
  have hf (y : V) : (L.powersetCard 2).filter (fun p => ∀ x ∈ p, G.Adj x y) =
      (nbr G L y).powersetCard 2 := by
    ext p
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨hl,h2⟩,ha⟩
      exact ⟨fun x hx => (mem_nbr G).mpr ⟨hl hx,(ha x hx).symm⟩,h2⟩
    · rintro ⟨hs,h2⟩
      exact ⟨⟨fun x hx => ((mem_nbr G).mp (hs hx)).1,h2⟩, fun x hx => ((mem_nbr G).mp (hs hx)).2.symm⟩
  simp only [commonIn,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [← card_filter,hf,card_powersetCard]

private theorem choose_lower (n : ℕ) : n ≤ n.choose 2 + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n => rw [Nat.choose_succ_succ,Nat.choose_one_right]; omega

theorem cross_le_pairs (L R : Finset V) :
    cross G L R ≤ R.card + ∑ p ∈ L.powersetCard 2, (commonIn G R p).card := by
  rw [two_paths_count,cross,cross_swap G L R]
  have h := sum_le_sum (s := R) (fun y _ => choose_lower (nbr G L y).card)
  simpa [cross,sum_add_distrib,Nat.add_comm] using h

private theorem square_from_common {R p : Finset V} (hp : p.card=2) (hc : 2 ≤ (commonIn G R p).card)
    {x : V} (hx : x ∈ p) : ∃ z, z ≠ x ∧ p={x,z} ∧ ∃ Q, SquareAt G x z Q := by
  obtain ⟨z,hz,hne⟩ := p.exists_mem_ne (by omega) x
  have hsub : ({x,z} : Finset V) ⊆ p := insert_subset hx (singleton_subset_iff.mpr hz)
  have he : p={x,z} := (eq_of_subset_of_card_le hsub (by rw [hp,card_pair hne.symm])).symm
  obtain ⟨Q,hQ,h2⟩ := exists_subset_card_eq hc
  exact ⟨z,hne,he,Q,hne,h2,fun y hy =>
    ⟨(mem_filter.mp (hQ hy)).2 x hx,(mem_filter.mp (hQ hy)).2 z hz⟩⟩

/-- The bipartite group bound used by the square-free search. -/
theorem group_pairs_free (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card=135) (hB : ∀v, B G v=0) (L R : Finset V) :
    cross G L R ≤ R.card + L.card.choose 2 := by
  have h (p : Finset V) (hp : p ∈ L.powersetCard 2) : (commonIn G R p).card ≤ 1 := by
    by_contra! hn
    have h2 := (mem_powersetCard.mp hp).2
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<p.card)
    obtain ⟨z,_,_,Q,hQ⟩ := square_from_common G h2 hn hx
    exact ((square_iff_B G hf hd hm x).mp ⟨z,Q,hQ⟩) (hB x)
  have hh := sum_le_sum h
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one,card_powersetCard] at hh
  exact (cross_le_pairs G L R).trans (Nat.add_le_add_left hh _)

/-- The extra term in the square case counts a matching of pairs that have
two common neighbors. The same bound applies after interchanging the parts. -/
theorem group_pairs_square (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card=135) (L R : Finset V) :
    cross G L R ≤ R.card + L.card.choose 2 + L.card/2 := by
  let ps := L.powersetCard 2
  let D := ps.filter (fun p => 2 ≤ (commonIn G R p).card)
  have bound2 (p : Finset V) (hp : p ∈ ps) : (commonIn G R p).card ≤ 2 := by
    obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
    have hsub : commonIn G R p ⊆ nbr G (firstLayer G a) b := by
      intro y hy
      have h := (mem_filter.mp hy).2
      have h1 := h a (he ▸ mem_insert_self ..)
      have h2 := h b (he ▸ mem_insert_of_mem (mem_singleton_self _))
      exact (mem_nbr G).mpr ⟨by simpa [firstLayer] using h1,h2⟩
    exact (card_le_card hsub).trans (no_K23 G hf hd hm hab.symm)
  have pairwise : (D : Set (Finset V)).PairwiseDisjoint id := by
    intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    obtain ⟨z,_,hz,Q,hs⟩ := square_from_common G (mem_powersetCard.mp hp).2 hp' hx
    obtain ⟨w,_,hw,T,ht⟩ := square_from_common G (mem_powersetCard.mp hq).2 hq' hy
    obtain rfl := (squares_vertex_disjoint G hf hd hm hs ht).1
    exact hne (hz.trans hw.symm)
  have hsub : D.biUnion id ⊆ L := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp (mem_filter.mp hp).1).1 hx
  have hh := card_le_card hsub
  rw [card_biUnion pairwise] at hh
  change (∑ p ∈ D,p.card) ≤ L.card at hh
  have htwo (p : Finset V) (hp : p ∈ D) : p.card=2 := (mem_powersetCard.mp (mem_filter.mp hp).1).2
  rw [sum_congr rfl htwo,sum_const,Nat.nsmul_eq_mul] at hh
  have hl (p : Finset V) (hp : p ∈ ps) : (commonIn G R p).card ≤ 1 + (if 2 ≤ (commonIn G R p).card then 1 else 0) := by
    have := bound2 p hp
    split <;> omega
  have ht := sum_le_sum hl
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one,← card_filter] at ht
  change _ ≤ (L.powersetCard 2).card + D.card at ht
  rw [card_powersetCard] at ht
  have := cross_le_pairs G L R
  change _ ≤ R.card + ∑ p ∈ ps, _ at this
  omega

end
end H35
#print axioms H35.group_pairs_square

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def edgeExcess (u : V) (e : V × V) := weight G u e.1 + weight G u e.2 - 5
def positiveEdges (u : V) := (edgesIn G (outer G u)).filter (fun p => 0 < edgeExcess G u p)

def orient (x y : V) := if rank x < rank y then (x,y) else (y,x)
theorem orient_mem {x y : V} {U : Finset V} (hx : x ∈ U) (hy : y ∈ U) (he : G.Adj x y) :
    orient x y ∈ edgesIn G U := by
  unfold orient
  split
  · next h => exact (mem_edgesIn G).mpr ⟨hx,hy,he,h⟩
  · next h =>
    have hh : rank x ≠ rank y := fun hh => he.ne (rank_injective hh)
    exact (mem_edgesIn G).mpr ⟨hy,hx,he.symm,by omega⟩

theorem orient_excess (u x y : V) : edgeExcess G u (orient x y) = weight G u x + weight G u y-5 := by
  unfold orient
  split <;> simp [edgeExcess,Nat.add_comm]

theorem orient_eq_iff {x y a b : V} : orient x y = orient a b → (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  unfold orient
  split <;> split <;> intro he <;> obtain ⟨h1,h2⟩ := Prod.mk.inj he <;> tauto

theorem positive_card_le (u : V) : 2*(positiveEdges G u).card ≤ twiceSlack G u := by
  rw [← undirected_slack]
  unfold positiveEdges
  gcongr
  rw [card_filter]
  apply sum_le_sum
  intro e _
  change (if 0<edgeExcess G u e then 1 else 0) ≤ edgeExcess G u e
  split <;> omega

theorem excess_le (u : V) {x y : V} (hx : x ∈ outer G u) (hy : y ∈ outer G u) (he : G.Adj x y) :
    2*(weight G u x+weight G u y-5) ≤ twiceSlack G u := by
  rw [← undirected_slack,← orient_excess]
  exact Nat.mul_le_mul_left _ (term_le_total _ (edgeExcess G u) (orient_mem G hx hy he))

theorem zero_complement (hf : ¬Erdos934.HasFarEdges G 3) {u x y : V} (hu : G.degree u=5)
    (hx : x ∈ outer G u) (hy : y ∈ outer G u) (he : G.Adj x y) (hz : weight G u x+weight G u y=5) :
    (directions G u x).card=weight G u x ∧ (directions G u y).card=weight G u y ∧
    directions G u y=firstLayer G u \ directions G u x := by
  have hcov := directions_cover G hf hx hy he
  have hh := card_union_add_card_inter (directions G u x) (directions G u y)
  have h1 := directions_le_weight G u x
  have h2 := directions_le_weight G u y
  rw [hcov,show (firstLayer G u).card=5 from hu] at hh
  have hdis : Disjoint (directions G u x) (directions G u y) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  refine ⟨by omega,by omega,?_⟩
  ext v
  simp only [mem_sdiff]
  exact ⟨fun h => ⟨directions_subset G u y h,fun hx => disjoint_left.mp hdis hx h⟩,
    fun ⟨hv,hn⟩ => (mem_union.mp (hcov ▸ hv)).resolve_left hn⟩

theorem three_positive_edges (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀ v, G.degree v ≤ 5)
    (hm : G.edgeFinset.card=135) {u : V} (hu : G.degree u=5) (hi : I G u=3) (h4 : nj G u 4=0) :
    (positiveEdges G u).card=3 ∧
    ∀ x ∈ outer G u, ∀ y ∈ outer G u, G.Adj x y →
      (orient x y ∈ positiveEdges G u ↔ a G u x=3 ∧ a G u y=3) := by
  obtain ⟨hb,_,_,hs⟩ := I_three_histogram G hf hd hm hu hi
  have hsl : twiceSlack G u=6 := by rcases hs with ⟨_,_,_,h⟩ | ⟨_,_,h,_⟩ <;> omega
  have hs := I_three_shapes G hf hd hm hu hi
  have h23 (x : V) (hx : x ∈ outer G u) : a G u x=2 ∨ a G u x=3 := by
    rcases hs with ⟨_,h,_⟩ | ⟨t,ht,hat,_⟩
    · exact ((h x hx).imp And.left And.left)
    · have hp : 0 < nj G u 4 := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,hat⟩⟩
      omega
  have hf' (p : V×V) (hp : p ∈ edgesIn G (outer G u)) :
      edgeExcess G u p=(if 0 < edgeExcess G u p then 1 else 0) := by
    obtain ⟨hx,hy,_,_⟩ := (mem_edgesIn G).mp hp
    have hx' := h23 p.1 hx
    have hy' := h23 p.2 hy
    simp only [edgeExcess,weight_of_B_zero G hb]
    split <;> omega
  constructor
  · have he := sum_congr rfl hf'
    rw [← card_filter] at he
    have hh := undirected_slack G u
    change (∑ p ∈ edgesIn G (outer G u), edgeExcess G u p) = (positiveEdges G u).card at he
    change 2*(∑ p ∈ edgesIn G (outer G u), edgeExcess G u p)=_ at hh
    omega
  · intro x hx y hy hxy
    have hx' := h23 x hx
    have hy' := h23 y hy
    simp only [positiveEdges,mem_filter,orient_mem G hx hy hxy,true_and,orient_excess,weight_of_B_zero G hb]
    omega

theorem four_positive_edge (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀ v,G.degree v≤5)
    (hm : G.edgeFinset.card=135) {u : V} (hu : G.degree u=5) (hi : I G u=3) (h4 : nj G u 4=1) :
    ∃ t ∈ outer G u, ∃ n ∈ outer G u, a G u t=4 ∧ a G u n=2 ∧ G.Adj t n ∧
      nbr G (outer G u) t={n} ∧ positiveEdges G u={orient t n} := by
  obtain ⟨hb,h1,_,hs⟩ := I_three_histogram G hf hd hm hu hi
  have hsl : twiceSlack G u=2 := by rcases hs with ⟨_,_,h,_⟩ | ⟨_,_,_,h⟩ <;> omega
  obtain ⟨t,he⟩ := card_eq_one.mp h4
  have ht := mem_filter.mp (he ▸ mem_singleton_self _ : t ∈ level G u 4)
  obtain ⟨htu,hat⟩ := ht
  have hh := ab_eq G hf hd hm htu
  obtain ⟨n,hn⟩ := card_eq_one.mp (show b G u t=1 by omega)
  obtain ⟨hnu,htn⟩ := (mem_nbr G).mp (hn ▸ mem_singleton_self _)
  have hh' := excess_le G u htu hnu htn
  rw [weight_of_B_zero G hb,weight_of_B_zero G hb] at hh'
  have hn1 : a G u n ≠ 1 := by
    intro h
    have hp : 0<nj G u 1 := card_pos.mpr ⟨n,mem_filter.mpr ⟨hnu,h⟩⟩
    omega
  have hp := outer_has_parent G hf hd hm hu hnu
  have han : a G u n=2 := by omega
  refine ⟨t,htu,n,hnu,hat,han,htn,hn,?_⟩
  have hmem : orient t n ∈ positiveEdges G u := mem_filter.mpr ⟨orient_mem G htu hnu htn,by
    rw [orient_excess,weight_of_B_zero G hb,weight_of_B_zero G hb,hat,han]; decide⟩
  have hl := positive_card_le G u
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem) (by simp; omega)).symm

end
end H35
#print axioms H35.three_positive_edges
#print axioms H35.four_positive_edge

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem weighted_indicator (A U : Finset V) (hAU : A ⊆ U) (f : V → Nat) (n : Nat)
    (h : ∀ x ∈ A, f x=n) :
    (∑ x ∈ U, (if x ∈ A then 1 else 0)*f x)=n*A.card := by
  simp only [ite_mul,one_mul,zero_mul,sum_ite_mem,inter_eq_right.mpr hAU]
  rw [sum_congr rfl h]
  simp [Nat.mul_comm]

/-- All four rows of the exceptional-vertex table of §6.3. Here `T`, `N`,
and `R` are respectively the high special children, the outside degree-four
vertices, and the outside degree-three vertices with a repeated direction. -/
theorem square_exception_cases (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀ v,G.degree v≤5)
    (hm : G.edgeFinset.card=135) {u z : V} {P : Finset V} (hsq : SquareAt G u z P) (hi : I G u=1) :
    let U := outer G u
    let X := special G u z
    let s := (X.filter (fun x => a G u x=2)).card
    let T := X.filter (fun x => a G u x=3)
    let N := (U\X).filter (fun x => a G u x=4)
    let R := (U\X).filter (fun x => a G u x=3 ∧ 0<duplicates G u x)
    ((T.card=0 ∧ N.card=0 ∧ R.card=0 ∧ twiceSlack G u=2*s) ∨
     (T.card=1 ∧ N.card=0 ∧ R.card=0 ∧ s=2 ∧ twiceSlack G u=4) ∨
     (T.card=0 ∧ N.card=0 ∧ R.card=1 ∧ 2 ≤ s ∧ twiceSlack G u=2*s) ∨
     (T.card=0 ∧ N.card=1 ∧ R.card=0 ∧ s=3 ∧ twiceSlack G u=2)) ∧
    (∀ x ∈ U, weight G u x=2 → duplicates G u x=0) ∧
    (∀ x ∈ U, weight G u x=3 → duplicates G u x≤1) ∧
    (∀ x ∈ U, weight G u x=4 → duplicates G u x≤1) := by
  let U := outer G u
  let X := special G u z
  let A := X.filter (fun x => a G u x=2)
  let T := X.filter (fun x => a G u x=3)
  let N := (U\X).filter (fun x => a G u x=4)
  let R := (U\X).filter (fun x => a G u x=3 ∧ 0<duplicates G u x)
  let w := weight G u
  let D := directions G u
  let f := fun x => (if x ∈ T then 1 else 0)+(if x ∈ N then 1 else 0)+(if x ∈ R then 1 else 0)
  have XU : X ⊆ U := filter_subset _ _
  have TU : T ⊆ U := (filter_subset _ _).trans XU
  have NU : N ⊆ U := (filter_subset _ _).trans sdiff_subset
  have RU : R ⊆ U := (filter_subset _ _).trans sdiff_subset
  have hu := (square_parents G hf hd hm hsq).2.2
  have H := square_budget G hf hd hm hsq
  have K := square_pentagon_types G hf hd hm hsq hi
  have hxc := H.special_card
  change X.card=3 at hxc
  have budget := K.budget
  change twiceSlack G u + 4*N.card=2*A.card at budget
  have hw (x : V) (hx : x ∈ U) : w x=a G u x+(if x ∈ X then 1 else 0) := by
    exact congrArg (_ + ·) (H.q_count x hx)
  have hbound (x : V) (hx : x ∈ U) : 2 ≤ w x ∧ w x ≤ 4 := by
    rw [hw x hx]
    split
    · next h => have := K.inside x h; omega
    · next h => have := K.outside x hx h; omega
  have high (x : V) (hx : x ∈ U) : w x=4 ↔ x ∈ T ∪ N := by
    simp only [T,N,mem_union,mem_filter,mem_sdiff,hw x hx,hx,true_and]
    by_cases h : x ∈ X <;> simp [h] <;> omega
  have behavior (x : V) (hx : x ∈ U) : f x=0 ∨
      (f x=1 ∧ (w x=4 ∨ (w x=3 ∧ (D x).card≤2))) := by
    by_cases ht : x ∈ T
    · have hX := (mem_filter.mp ht).1
      have hn : x ∉ N := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hX
      have hr : x ∉ R := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hX
      exact Or.inr ⟨by simp [f,ht,hn,hr],Or.inl ((high x hx).mpr (mem_union_left _ ht))⟩
    · by_cases hn : x ∈ N
      · have ha := (mem_filter.mp hn).2
        have hr : x ∉ R := fun hh => by have := (mem_filter.mp hh).2.1; omega
        exact Or.inr ⟨by simp [f,ht,hn,hr],Or.inl ((high x hx).mpr (mem_union_right _ hn))⟩
      · by_cases hr : x ∈ R
        · obtain ⟨hx',ha,hdup⟩ := mem_filter.mp hr
          have hw3 : w x=3 := by rw [hw x hx,ite_eq_right (mem_sdiff.mp hx').2,ha]
          change 0<w x-(D x).card at hdup
          exact Or.inr ⟨by simp [f,ht,hn,hr],Or.inr ⟨hw3,by omega⟩⟩
        · exact Or.inl (by simp [f,ht,hn,hr])
  have cover (x y : V) (hx : x ∈ U) (hy : y ∈ U) (he : G.Adj x y) : 5 ≤ (D x).card + (D y).card := by
    have hc := card_union_le (directions G u x) (directions G u y)
    rw [directions_cover G hf hx hy he,show (firstLayer G u).card=5 from hu] at hc
    exact hc
  have hedge (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ nbr G U x) :
      f x+f y ≤ w x+w y-5 := by
    obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
    have hl := cover x y hx hy hxy
    have hxb := hbound x hx
    have hyb := hbound y hy
    have hdx : (D x).card≤w x := directions_le_weight G u x
    have hdy : (D y).card≤w y := directions_le_weight G u y
    have hh := behavior x hx
    have hh' := behavior y hy
    omega
  have hsum : (∑ x ∈ U,∑ y ∈ nbr G U x,(f x+f y)) ≤ twiceSlack G u :=
    sum_le_sum fun x hx => sum_le_sum (hedge x hx)
  rw [endpoints_sum] at hsum
  have ht (x : V) (hx : x ∈ T) : b G u x=2 := by
    have := ab_eq G hf hd hm (TU hx); have := (mem_filter.mp hx).2; omega
  have hn (x : V) (hx : x ∈ N) : b G u x=1 := by
    have := ab_eq G hf hd hm (NU hx); have := (mem_filter.mp hx).2; omega
  have hr (x : V) (hx : x ∈ R) : b G u x=2 := by
    have := ab_eq G hf hd hm (RU hx); have := (mem_filter.mp hx).2.1; omega
  change 2*(∑ x ∈ U,f x*b G u x) ≤ _ at hsum
  simp only [f,add_mul,sum_add_distrib,weighted_indicator T U TU _ 2 ht,weighted_indicator N U NU _ 1 hn,
    weighted_indicator R U RU _ 2 hr,one_mul] at hsum
  have hdis : Disjoint A T := disjoint_left.mpr (fun x hx ht => by
    have := (mem_filter.mp hx).2; have := (mem_filter.mp ht).2; omega)
  have hAT := card_le_card (union_subset (filter_subset (fun x => a G u x=2) X)
    (filter_subset (fun x => a G u x=3) X))
  rw [card_union_of_disjoint hdis] at hAT
  change A.card+T.card ≤ X.card at hAT
  have hcases : (T.card=0 ∧ N.card=0 ∧ R.card=0 ∧ twiceSlack G u=2*A.card) ∨
     (T.card=1 ∧ N.card=0 ∧ R.card=0 ∧ A.card=2 ∧ twiceSlack G u=4) ∨
     (T.card=0 ∧ N.card=0 ∧ R.card=1 ∧ 2≤A.card ∧ twiceSlack G u=2*A.card) ∨
     (T.card=0 ∧ N.card=1 ∧ R.card=0 ∧ A.card=3 ∧ twiceSlack G u=2) := by omega
  refine ⟨hcases,?_,?_,?_⟩
  · intro x hx hw2
    have hh : 2 ≤ b G u x := by
      have hwx := hw x hx
      have := ab_eq G hf hd hm hx
      change w x=2 at hw2
      split at hwx <;> omega
    by_contra hne
    have hd : (D x).card<2 := by
      change w x - (D x).card ≠ 0 at hne
      change w x=2 at hw2
      omega
    have hsub : nbr G U x ⊆ T∪N := by
      intro y hy
      obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
      apply (high y hy).mp
      have hc := cover x y hx hy hxy
      have h' : (D y).card ≤ w y := directions_le_weight G u y
      have := hbound y hy
      omega
    have hle := (card_le_card hsub).trans (card_union_le T N)
    change (nbr G U x).card ≥ 2 at hh
    omega
  · intro x hx hw3
    by_contra! hd'
    have hc : (D x).card≤1 := by
      change 1 < w x-(D x).card at hd'
      change w x=3 at hw3
      omega
    have hsub : nbr G U x ⊆ T∪N := by
      intro y hy
      obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
      apply (high y hy).mp
      have := cover x y hx hy hxy
      have h' : (D y).card ≤ w y := directions_le_weight G u y
      have := hbound y hy
      omega
    have hle := (card_le_card hsub).trans (card_union_le T N)
    change b G u x ≤ _ at hle
    have := ab_eq G hf hd hm hx
    have wh := hw x hx
    change w x=3 at hw3
    split at wh <;> omega
  · intro x hx hw4
    change w x=4 at hw4
    have hx4 := (high x hx).mp hw4
    have hl (y : V) (hy : y ∈ nbr G U x) : 1 ≤ w x+w y-5 := by
      have := hbound y ((mem_nbr G).mp hy).1; omega
    have hstar := independent_weight G U {x} (singleton_subset_iff.mpr hx)
      (fun i hi j hj => by simp only [mem_singleton] at hi hj; subst i; subst j; exact G.loopless.irrefl _)
      (fun a b => w a+w b-5) (fun a b => by rw [Nat.add_comm])
    rw [sum_singleton] at hstar
    change 2*(∑ y ∈ nbr G U x,(w x+w y-5)) ≤ twiceSlack G u at hstar
    have hdegree (hx' : x ∈ T ∨ x ∈ N) : (b G u x=2 ∧ twiceSlack G u=4) ∨
        (b G u x=1 ∧ twiceSlack G u=2) := by
      rcases hx' with ht'|hn'
      · have hp := card_pos.mpr ⟨x,ht'⟩; have hd := ht x ht'; omega
      · have hp := card_pos.mpr ⟨x,hn'⟩; have hd := hn x hn'; omega
    have he := hdegree (mem_union.mp hx4)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0<b G u x by omega)
    have htotal : (∑ y ∈ nbr G U x,1) ≤ ∑ y ∈ nbr G U x,(w x+w y-5) := sum_le_sum hl
    have heq (y : V) (hy : y ∈ nbr G U x) : w x+w y-5=1 := by
      by_contra hn
      have hstrict := sum_lt_sum hl ⟨y,hy,lt_of_le_of_ne (hl y hy) (Ne.symm hn)⟩
      simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at hstrict
      change b G u x < _ at hstrict
      omega
    have hh := heq y hy
    obtain ⟨hy',hxy⟩ := (mem_nbr G).mp hy
    have := cover x y hx hy' hxy
    have hyw : (D y).card≤w y := directions_le_weight G u y
    change w x-(D x).card ≤ 1
    omega

end
end H35
#print axioms H35.square_exception_cases

namespace H35
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem edgesIn_both (U : Finset V) (f : V → V → ℕ) :
    (∑ e ∈ edgesIn G U, (f e.1 e.2 + f e.2 e.1)) = ∑ x ∈ U, ∑ y ∈ nbr G U x, f x y := by
  have h := edgesIn_sum G U (fun a b => f a b+f b a) (fun a b => Nat.add_comm ..)
  simp only [sum_add_distrib] at h
  have hs : (∑ x ∈ U,∑ y ∈ nbr G U x, f y x) = ∑ x ∈ U,∑ y ∈ nbr G U x,f x y := by
    simp only [nbr,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by by_cases he : G.Adj x y <;> simp [he,G.adj_comm y x]
  rw [hs] at h
  rw [sum_add_distrib]
  omega

theorem outer_group_degrees (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5)
    (hm : G.edgeFinset.card=135) {u : V} {L R : Finset V} (hl : L ⊆ level G u 2)
    (hr : R ⊆ outer G u) (h0 : escaping G (outer G u) L R=0) :
    ∀ x ∈ L, (nbr G R x).card=3 := by
  intro x hx
  obtain ⟨hx',ha⟩ := mem_filter.mp (hl hx)
  have hh := ab_eq G hf hd hm hx'
  have hle := term_le_total L (fun z => (nbr G (outer G u \ R) z).card) hx
  change _ ≤ escaping G (outer G u) L R at hle
  have hz : (nbr G (outer G u \ R) x).card=0 := by omega
  have he : nbr G R x=nbr G (outer G u) x := by
    apply nbr_eq_of_subset G hr
    intro y hy
    by_contra hne
    have hp : 0 < (nbr G (outer G u \ R) x).card := card_pos.mpr
      ⟨y,(mem_nbr G).mpr ⟨mem_sdiff.mpr ⟨((mem_nbr G).mp hy).1,hne⟩,((mem_nbr G).mp hy).2⟩⟩
    omega
  rw [he]
  change b G u x=3
  omega

end
end H35
