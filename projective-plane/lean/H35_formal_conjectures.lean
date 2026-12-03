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
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped ENat

namespace G107

abbrev Vertex := Fin 43

def edges : List (Vertex × Vertex) :=
  [
    (0, 21),
    (0, 26),
    (0, 28),
    (0, 38),
    (0, 41),
    (1, 21),
    (1, 22),
    (1, 27),
    (1, 29),
    (1, 39),
    (2, 22),
    (2, 23),
    (2, 28),
    (2, 30),
    (2, 40),
    (3, 23),
    (3, 24),
    (3, 29),
    (3, 31),
    (3, 41),
    (4, 21),
    (4, 24),
    (4, 25),
    (4, 30),
    (4, 32),
    (5, 22),
    (5, 25),
    (5, 26),
    (5, 31),
    (5, 33),
    (6, 23),
    (6, 26),
    (6, 27),
    (6, 32),
    (6, 34),
    (7, 24),
    (7, 27),
    (7, 28),
    (7, 33),
    (7, 35),
    (8, 25),
    (8, 28),
    (8, 29),
    (8, 34),
    (8, 36),
    (9, 26),
    (9, 29),
    (9, 30),
    (9, 35),
    (9, 37),
    (10, 27),
    (10, 30),
    (10, 31),
    (10, 36),
    (10, 38),
    (11, 28),
    (11, 31),
    (11, 32),
    (11, 37),
    (11, 42),
    (12, 29),
    (12, 32),
    (12, 33),
    (12, 38),
    (12, 40),
    (13, 30),
    (13, 33),
    (13, 34),
    (13, 41),
    (13, 42),
    (14, 21),
    (14, 31),
    (14, 34),
    (14, 35),
    (14, 42),
    (15, 22),
    (15, 32),
    (15, 35),
    (15, 36),
    (15, 41),
    (16, 21),
    (16, 23),
    (16, 33),
    (16, 36),
    (16, 37),
    (17, 22),
    (17, 24),
    (17, 34),
    (17, 37),
    (17, 38),
    (18, 23),
    (18, 25),
    (18, 35),
    (18, 38),
    (18, 39),
    (19, 24),
    (19, 26),
    (19, 36),
    (19, 39),
    (19, 40),
    (20, 25),
    (20, 27),
    (20, 37),
    (20, 40),
    (20, 41),
    (39, 42),
    (40, 42)
  ]

def undirectedEdges : List (Sym2 Vertex) :=
  edges.map fun e => s(e.1, e.2)

theorem table_spec :
    edges.length = 107 ∧ undirectedEdges.Nodup ∧
      ∀ e ∈ edges, e.1 ≠ e.2 := by
  refine ⟨rfl, by decide, ?_⟩
  have h : edges.all (fun e => decide (e.1 ≠ e.2)) = true := by decide
  exact fun e he => of_decide_eq_true (List.all_eq_true.mp h e he)

def neighbors (u : Vertex) : List Vertex :=
  edges.filterMap fun (a, b) =>
    if u = a then some b else if u = b then some a else none

def G : SimpleGraph Vertex where
  Adj u v := (u, v) ∈ edges ∨ (v, u) ∈ edges
  symm.symm _ _ h := h.elim Or.inr Or.inl
  loopless.irrefl u h := by
    obtain he | he := h <;> exact table_spec.2.2 (u, u) he rfl

instance : DecidableRel G.Adj := fun u v =>
  inferInstanceAs (Decidable ((u, v) ∈ edges ∨ (v, u) ∈ edges))

theorem mem_neighbors_iff {u v : Vertex} : v ∈ neighbors u ↔ G.Adj u v := by
  change v ∈ neighbors u ↔ (u, v) ∈ edges ∨ (v, u) ∈ edges
  unfold neighbors
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, he, h⟩
    dsimp at h
    split at h
    · rename_i ha
      cases ha
      cases h
      exact Or.inl he
    · split at h
      · rename_i hb
        cases hb
        cases h
        exact Or.inr he
      · contradiction
  · rintro (he | he)
    · exact ⟨(u, v), he, by simp⟩
    · refine ⟨(v, u), he, ?_⟩
      dsimp
      simp [Ne.symm (table_spec.2.2 (v, u) he)]

theorem edge_count : G.edgeFinset.card = 107 := by
  have h : G.edgeFinset = undirectedEdges.toFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, List.mem_toFinset,
        undirectedEdges, List.mem_map]
      change ((a, b) ∈ edges ∨ (b, a) ∈ edges) ↔ _
      constructor
      · rintro (he | he)
        · exact ⟨(a, b), he, rfl⟩
        · exact ⟨(b, a), he, Sym2.eq_swap⟩
      · rintro ⟨⟨u, v⟩, he, hEq⟩
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl he
        · exact Or.inr he
  rw [h, List.toFinset_card_of_nodup table_spec.2.1]
  exact table_spec.1

theorem neighbor_count_le_five : ∀ u : Vertex, (neighbors u).length ≤ 5 := by
  decide

theorem degree_le_five (u : Vertex) : G.degree u ≤ 5 := by
  have hEq : G.neighborFinset u = (neighbors u).toFinset := by
    ext v
    simp [mem_neighbors_iff]
  rw [← G.card_neighborFinset_eq_degree, hEq]
  exact (List.toFinset_card_le _).trans (neighbor_count_le_five u)

def withinTwo (u v : Vertex) : Prop :=
  u = v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v

def near (u : Vertex) : List Vertex :=
  u :: (neighbors u ++ (neighbors u).flatMap neighbors)

theorem mem_near_iff {u v : Vertex} : v ∈ near u ↔ withinTwo u v := by
  simp [near, withinTwo, mem_neighbors_iff, eq_comm]

def covered (e f : Vertex × Vertex) : Bool :=
  let vertices := near e.1 ++ near e.2
  vertices.contains f.1 || vertices.contains f.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coverage_check :
    edges.all (fun e => edges.all (covered e)) = true := by
  decide

theorem table_pair {e f : Vertex × Vertex} (he : e ∈ edges) (hf : f ∈ edges) :
    withinTwo e.1 f.1 ∨ withinTwo e.1 f.2 ∨
      withinTwo e.2 f.1 ∨ withinTwo e.2 f.2 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp coverage_check e he) f hf
  simp only [covered, Bool.or_eq_true, List.contains_iff_mem, List.mem_append,
    mem_near_iff] at h
  tauto

theorem edge_endpoints_within_two {e f : Sym2 Vertex}
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) :
    ∃ u ∈ e, ∃ v ∈ f, withinTwo u v := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ x y =>
      have lift (p q : Vertex × Vertex) (hp : p ∈ edges) (hq : q ∈ edges) :
          ∃ u ∈ s(p.1, p.2), ∃ v ∈ s(q.1, q.2), withinTwo u v := by
        rcases table_pair hp hq with h | h | h | h
        · exact ⟨_, Sym2.mem_mk_left .., _, Sym2.mem_mk_left .., h⟩
        · exact ⟨_, Sym2.mem_mk_left .., _, Sym2.mem_mk_right .., h⟩
        · exact ⟨_, Sym2.mem_mk_right .., _, Sym2.mem_mk_left .., h⟩
        · exact ⟨_, Sym2.mem_mk_right .., _, Sym2.mem_mk_right .., h⟩
      change (a, b) ∈ edges ∨ (b, a) ∈ edges at he
      change (x, y) ∈ edges ∨ (y, x) ∈ edges at hf
      rcases he with he | he <;> rcases hf with hf | hf
      · exact lift (a, b) (x, y) he hf
      · rw [Sym2.eq_swap (a := x) (b := y)]
        exact lift (a, b) (y, x) he hf
      · rw [Sym2.eq_swap (a := a) (b := b)]
        exact lift (b, a) (x, y) he hf
      · rw [Sym2.eq_swap (a := a) (b := b), Sym2.eq_swap (a := x) (b := y)]
        exact lift (b, a) (y, x) he hf

end G107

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

private theorem G107.no_far_edges : ¬ Erdos934.HasFarEdges G 3 := by
  rintro ⟨u, v, w, x, huv, hwx, hfar⟩
  obtain ⟨a, ha, b, hb, hnear⟩ :=
    edge_endpoints_within_two (e := s(u, v)) (f := s(w, x)) huv hwx
  have hle : G.edist a b ≤ 2 := by
    rcases hnear with rfl | hab | ⟨c, hac, hcb⟩
    · simp
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hab]
      decide
    · calc
        G.edist a b ≤ G.edist a c + G.edist c b := G.edist_triangle
        _ = 2 := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hac,
                       SimpleGraph.edist_eq_one_iff_adj.mpr hcb]; decide
  have hthree := hfar a (by simpa [Sym2.mem_iff] using ha)
    b (by simpa [Sym2.mem_iff] using hb)
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) (hthree.trans hle)

namespace Erdos934

/-- The set of thresholds in the definition of `h 3 5`. -/
def thresholds35 : Set ℕ :=
  {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ 5) → m ≤ G.edgeSet.ncard → HasFarEdges G 3}

theorem small_threshold_not_mem (m : ℕ) (hm : m ≤ 107) : m ∉ thresholds35 := by
  intro h
  apply G107.no_far_edges
  apply h 43 G107.G
  · intro v
    rw [SimpleGraph.ncard_neighborSet]
    exact G107.degree_le_five v
  · have hcard : G107.G.edgeSet.ncard = 107 := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, G107.edge_count]
    exact hcard ▸ hm

theorem h_three_five_ge_of_nonempty (hs : thresholds35.Nonempty) : 108 ≤ h 3 5 := by
  change 108 ≤ sInf thresholds35
  have hmem := csInf_mem hs
  by_contra h
  exact small_threshold_not_mem _ (by omega) hmem

end Erdos934

section ThresholdNonempty

open Finset

variable {n : ℕ} (G : SimpleGraph (Fin n))

private noncomputable def closedNeighbors (v : Fin n) : Finset (Fin n) := by
  classical
  exact insert v (G.neighborFinset v)

private noncomputable def ball : ℕ → Fin n → Finset (Fin n)
  | 0, v => {v}
  | k + 1, v => (closedNeighbors G v).biUnion (ball k)

private theorem self_mem_ball (k : ℕ) (v : Fin n) : v ∈ ball G k v := by
  induction k with
  | zero => simp [ball]
  | succ k ih =>
    exact mem_biUnion.mpr ⟨v, by simp [closedNeighbors], ih⟩

private theorem mem_ball_of_walk {u v : Fin n} (p : G.Walk u v)
    (k : ℕ) (hp : p.length ≤ k) : v ∈ ball G k u := by
  classical
  induction p generalizing k with
  | nil => exact self_mem_ball G k _
  | @cons u w v huw p ih =>
    cases k with
    | zero => simp at hp
    | succ k =>
      apply mem_biUnion.mpr
      refine ⟨w, ?_, ih k (Nat.le_of_succ_le_succ hp)⟩
      exact mem_insert_of_mem (SimpleGraph.mem_neighborFinset _ _ _ |>.mpr huw)

private theorem mem_ball_two {u v : Fin n} (h : G.edist u v < 3) : v ∈ ball G 2 u := by
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top (h.trans_le le_top).ne
  apply mem_ball_of_walk G p
  have hlen : (p.length : ℕ∞) < (↑(3 : ℕ) : ℕ∞) := hp ▸ h
  exact Nat.le_of_lt_succ (by exact_mod_cast hlen)

private theorem card_ball (hdegree : ∀ v, (G.neighborSet v).ncard ≤ 5)
    (k : ℕ) (v : Fin n) : (ball G k v).card ≤ 6 ^ k := by
  classical
  induction k generalizing v with
  | zero => simp [ball]
  | succ k ih =>
    have hc : (closedNeighbors G v).card ≤ 6 := by
      have hd := hdegree v
      rw [SimpleGraph.ncard_neighborSet] at hd
      exact (card_insert_le _ _).trans (Nat.succ_le_succ hd)
    calc
      (ball G (k + 1) v).card ≤ (closedNeighbors G v).card * 6 ^ k :=
        card_biUnion_le_card_mul _ _ _ (fun w _ ↦ ih w)
      _ ≤ 6 ^ (k + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hc

private theorem has_far_edges_of_large (hdegree : ∀ v, (G.neighborSet v).ncard ≤ 5)
    (hlarge : 361 ≤ G.edgeSet.ncard) : Erdos934.HasFarEdges G 3 := by
  classical
  have hcard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hcard] at hlarge
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < G.edgeFinset.card)
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    by_contra hfar
    let near := ball G 2 u ∪ ball G 2 v
    let incident (a : Fin n) := (G.neighborFinset a).image (fun b ↦ s(a, b))
    have hnear : near.card ≤ 72 :=
      (card_union_le _ _).trans (Nat.add_le_add (card_ball G hdegree 2 u)
        (card_ball G hdegree 2 v))
    have hcover : G.edgeFinset ⊆ near.biUnion incident := by
      intro f hf
      induction f using Sym2.inductionOn with
      | _ w x =>
        have hwx : G.Adj w x := SimpleGraph.mem_edgeFinset.mp hf
        have hn : ¬ ∀ a ∈ ({u, v} : Set (Fin n)), ∀ b ∈ ({w, x} : Set (Fin n)),
            (3 : ℕ∞) ≤ G.edist a b :=
          fun hh ↦ hfar ⟨u, v, w, x, huv, hwx, hh⟩
        push Not at hn
        obtain ⟨a, ha, b, hb, hab⟩ := hn
        have hbnear : b ∈ near := by
          rcases Set.mem_insert_iff.mp ha with rfl | ha
          · exact mem_union_left _ (mem_ball_two G hab)
          · obtain rfl := Set.mem_singleton_iff.mp ha
            exact mem_union_right _ (mem_ball_two G hab)
        apply mem_biUnion.mpr
        refine ⟨b, hbnear, ?_⟩
        rcases Set.mem_insert_iff.mp hb with rfl | hb
        · exact mem_image.mpr ⟨x, (SimpleGraph.mem_neighborFinset _ _ _).mpr hwx, rfl⟩
        · obtain rfl := Set.mem_singleton_iff.mp hb
          exact mem_image.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hwx.symm,
            Sym2.eq_swap⟩
    have hbound : G.edgeFinset.card ≤ 360 := calc
      G.edgeFinset.card ≤ (near.biUnion incident).card := card_le_card hcover
      _ ≤ near.card * 5 := by
        apply card_biUnion_le_card_mul
        intro a _
        exact card_image_le.trans (by simpa [SimpleGraph.ncard_neighborSet] using hdegree a)
      _ ≤ 360 := Nat.mul_le_mul_right 5 hnear
    omega

end ThresholdNonempty

theorem Erdos934.thresholds35_nonempty : Erdos934.thresholds35.Nonempty :=
  ⟨361, fun _ G ↦ has_far_edges_of_large G⟩

theorem h_three_five_ge : 108 ≤ Erdos934.h 3 5 :=
  Erdos934.h_three_five_ge_of_nonempty Erdos934.thresholds35_nonempty

#print axioms Erdos934.small_threshold_not_mem
#print axioms Erdos934.thresholds35_nonempty
#print axioms h_three_five_ge
