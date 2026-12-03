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
import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped ENat

namespace G192

abbrev Vertex := Fin 64

def edges : List (Vertex × Vertex) :=
  [
    (0, 31),
    (0, 50),
    (0, 59),
    (0, 61),
    (0, 62),
    (0, 63),
    (1, 31),
    (1, 32),
    (1, 45),
    (1, 51),
    (1, 55),
    (1, 60),
    (2, 32),
    (2, 33),
    (2, 46),
    (2, 52),
    (2, 56),
    (2, 61),
    (3, 31),
    (3, 33),
    (3, 34),
    (3, 47),
    (3, 53),
    (3, 57),
    (4, 32),
    (4, 34),
    (4, 35),
    (4, 48),
    (4, 54),
    (4, 58),
    (5, 33),
    (5, 35),
    (5, 36),
    (5, 49),
    (5, 55),
    (5, 59),
    (6, 34),
    (6, 36),
    (6, 37),
    (6, 50),
    (6, 56),
    (6, 60),
    (7, 35),
    (7, 37),
    (7, 38),
    (7, 51),
    (7, 57),
    (7, 61),
    (8, 31),
    (8, 36),
    (8, 38),
    (8, 39),
    (8, 52),
    (8, 58),
    (9, 32),
    (9, 37),
    (9, 39),
    (9, 40),
    (9, 53),
    (9, 59),
    (10, 33),
    (10, 38),
    (10, 40),
    (10, 41),
    (10, 62),
    (10, 63),
    (11, 34),
    (11, 39),
    (11, 41),
    (11, 42),
    (11, 55),
    (11, 61),
    (12, 31),
    (12, 35),
    (12, 40),
    (12, 42),
    (12, 43),
    (12, 56),
    (13, 32),
    (13, 36),
    (13, 41),
    (13, 43),
    (13, 44),
    (13, 57),
    (14, 33),
    (14, 37),
    (14, 42),
    (14, 44),
    (14, 45),
    (14, 58),
    (15, 34),
    (15, 38),
    (15, 43),
    (15, 45),
    (15, 46),
    (15, 59),
    (16, 35),
    (16, 39),
    (16, 46),
    (16, 47),
    (16, 62),
    (16, 63),
    (17, 36),
    (17, 40),
    (17, 45),
    (17, 47),
    (17, 48),
    (17, 61),
    (18, 31),
    (18, 37),
    (18, 41),
    (18, 46),
    (18, 48),
    (18, 49),
    (19, 32),
    (19, 38),
    (19, 42),
    (19, 47),
    (19, 49),
    (19, 50),
    (20, 33),
    (20, 39),
    (20, 43),
    (20, 48),
    (20, 50),
    (20, 51),
    (21, 34),
    (21, 40),
    (21, 44),
    (21, 49),
    (21, 51),
    (21, 52),
    (22, 35),
    (22, 41),
    (22, 45),
    (22, 50),
    (22, 52),
    (22, 53),
    (23, 36),
    (23, 42),
    (23, 46),
    (23, 51),
    (23, 53),
    (23, 54),
    (24, 37),
    (24, 43),
    (24, 47),
    (24, 52),
    (24, 54),
    (24, 55),
    (25, 38),
    (25, 44),
    (25, 48),
    (25, 53),
    (25, 55),
    (25, 56),
    (26, 39),
    (26, 45),
    (26, 49),
    (26, 54),
    (26, 56),
    (26, 57),
    (27, 40),
    (27, 46),
    (27, 50),
    (27, 55),
    (27, 57),
    (27, 58),
    (28, 41),
    (28, 47),
    (28, 51),
    (28, 56),
    (28, 58),
    (28, 59),
    (29, 42),
    (29, 48),
    (29, 52),
    (29, 57),
    (29, 59),
    (29, 60),
    (30, 43),
    (30, 49),
    (30, 53),
    (30, 58),
    (30, 60),
    (30, 61),
    (44, 62),
    (44, 63),
    (54, 62),
    (54, 63),
    (60, 62),
    (60, 63)
  ]

def undirectedEdges : List (Sym2 Vertex) :=
  edges.map fun e => s(e.1, e.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem table_spec :
    edges.length = 192 ∧ undirectedEdges.Nodup ∧
      ∀ e ∈ edges, e.1 ≠ e.2 := by
  refine ⟨rfl, by decide, ?_⟩
  have h : edges.all (fun e => decide (e.1 ≠ e.2)) = true := by decide
  exact fun e he => of_decide_eq_true (List.all_eq_true.mp h e he)

def neighbors (u : Vertex) : List Vertex :=
  edges.filterMap fun (a, b) =>
    if u = a then some b else if u = b then some a else none

def tableAdj (u v : Vertex) : Prop :=
  (u, v) ∈ edges ∨ (v, u) ∈ edges

def G : SimpleGraph Vertex where
  Adj := tableAdj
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

theorem edge_count : G.edgeFinset.card = 192 := by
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

theorem neighbor_count_le_six : ∀ u : Vertex, (neighbors u).length ≤ 6 := by
  decide

theorem degree_le_six (u : Vertex) : G.degree u ≤ 6 := by
  have hEq : G.neighborFinset u = (neighbors u).toFinset := by
    ext v
    simp [mem_neighbors_iff]
  rw [← G.card_neighborFinset_eq_degree, hEq]
  exact (List.toFinset_card_le _).trans (neighbor_count_le_six u)

def withinTwo (u v : Vertex) : Prop :=
  u = v ∨ tableAdj u v ∨ ∃ w, tableAdj u w ∧ tableAdj w v

def near (u : Vertex) : List Vertex :=
  u :: (neighbors u ++ (neighbors u).flatMap neighbors)

theorem mem_near_iff {u v : Vertex} : v ∈ near u ↔ withinTwo u v := by
  change v ∈ near u ↔ u = v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v
  simp [near, mem_neighbors_iff, eq_comm]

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

theorem list_spec :
    edges.length = 192 ∧ undirectedEdges.Nodup ∧
      (∀ e ∈ edges, e.1 ≠ e.2) ∧
      (∀ u : Vertex, (neighbors u).length ≤ 6) ∧
      ∀ e ∈ edges, ∀ f ∈ edges,
        withinTwo e.1 f.1 ∨ withinTwo e.1 f.2 ∨
          withinTwo e.2 f.1 ∨ withinTwo e.2 f.2 := by
  exact ⟨table_spec.1, table_spec.2.1, table_spec.2.2, neighbor_count_le_six,
    fun _ he _ hf => table_pair he hf⟩

private theorem lineGraph_step {e f : G.edgeSet} {u : Vertex}
    (he : u ∈ (e : Sym2 Vertex)) (hf : u ∈ (f : Sym2 Vertex)) :
    G.lineGraph.edist e f ≤ 1 := by
  apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
  by_cases h : e = f
  · exact Or.inr h
  · exact Or.inl (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h, u, he, hf⟩)

theorem lineGraph_ediam_le_three : G.lineGraph.ediam ≤ 3 := by
  apply SimpleGraph.ediam_le_of_edist_le
  intro e f
  obtain ⟨u, hu, v, hv, h⟩ := edge_endpoints_within_two e.property f.property
  rcases h with rfl | huv | ⟨w, huw, hwv⟩
  · exact (lineGraph_step hu hv).trans (by decide)
  · let m : G.edgeSet := ⟨s(u, v), huv⟩
    calc
      G.lineGraph.edist e f ≤ G.lineGraph.edist e m + G.lineGraph.edist m f :=
        G.lineGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add (lineGraph_step hu (Sym2.mem_mk_left u v))
        (lineGraph_step (Sym2.mem_mk_right u v) hv)
      _ ≤ 3 := by decide
  · let m : G.edgeSet := ⟨s(u, w), huw⟩
    let n : G.edgeSet := ⟨s(w, v), hwv⟩
    have hem : G.lineGraph.edist e m ≤ 1 := lineGraph_step hu (Sym2.mem_mk_left u w)
    have hmn : G.lineGraph.edist m n ≤ 1 :=
      lineGraph_step (Sym2.mem_mk_right u w) (Sym2.mem_mk_left w v)
    have hnf : G.lineGraph.edist n f ≤ 1 := lineGraph_step (Sym2.mem_mk_right w v) hv
    calc
      G.lineGraph.edist e f ≤ G.lineGraph.edist e m + G.lineGraph.edist m f :=
        G.lineGraph.edist_triangle
      _ ≤ G.lineGraph.edist e m + (G.lineGraph.edist m n + G.lineGraph.edist n f) :=
        add_le_add le_rfl G.lineGraph.edist_triangle
      _ ≤ 1 + (1 + 1) := add_le_add hem (add_le_add hmn hnf)
      _ ≤ 3 := by decide

#print axioms list_spec
#print axioms table_spec
#print axioms edge_count
#print axioms neighbor_count_le_six
#print axioms degree_le_six
#print axioms table_pair
#print axioms edge_endpoints_within_two
#print axioms lineGraph_ediam_le_three

end G192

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

theorem G192.edge_endpoints_edist_le_two {e f : Sym2 Vertex}
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) :
    ∃ u ∈ e, ∃ v ∈ f, G.edist u v ≤ 2 := by
  obtain ⟨a, ha, b, hb, hnear⟩ := edge_endpoints_within_two he hf
  refine ⟨a, ha, b, hb, ?_⟩
  rcases hnear with rfl | hab | ⟨c, hac, hcb⟩
  · simp
  · rw [SimpleGraph.edist_eq_one_iff_adj.mpr (show G.Adj a b from hab)]
    decide
  · calc
      G.edist a b ≤ G.edist a c + G.edist c b := G.edist_triangle
      _ = 2 := by
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr (show G.Adj a c from hac),
          SimpleGraph.edist_eq_one_iff_adj.mpr (show G.Adj c b from hcb)]
        decide

theorem G192.no_far_edges : ¬ Erdos934.HasFarEdges G 3 := by
  rintro ⟨u, v, w, x, huv, hwx, hfar⟩
  obtain ⟨a, ha, b, hb, hle⟩ :=
    edge_endpoints_edist_le_two (e := s(u, v)) (f := s(w, x)) huv hwx
  have hthree := hfar a (by simpa [Sym2.mem_iff] using ha)
    b (by simpa [Sym2.mem_iff] using hb)
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) (hthree.trans hle)

namespace Erdos934

/-- The set of thresholds in the definition of `h 3 6`. -/
def thresholds36 : Set ℕ :=
  {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ 6) → m ≤ G.edgeSet.ncard → HasFarEdges G 3}

theorem small_threshold_not_mem (m : ℕ) (hm : m ≤ 192) : m ∉ thresholds36 := by
  intro h
  apply G192.no_far_edges
  apply h 64 G192.G
  · intro v
    rw [SimpleGraph.ncard_neighborSet]
    exact G192.degree_le_six v
  · have hcard : G192.G.edgeSet.ncard = 192 := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, G192.edge_count]
    exact hcard ▸ hm

theorem h_three_six_ge_of_nonempty (hs : thresholds36.Nonempty) : 193 ≤ h 3 6 := by
  change 193 ≤ sInf thresholds36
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

private theorem card_ball (hdegree : ∀ v, (G.neighborSet v).ncard ≤ 6)
    (k : ℕ) (v : Fin n) : (ball G k v).card ≤ 7 ^ k := by
  classical
  induction k generalizing v with
  | zero => simp [ball]
  | succ k ih =>
    have hc : (closedNeighbors G v).card ≤ 7 := by
      have hd := hdegree v
      rw [SimpleGraph.ncard_neighborSet] at hd
      exact (card_insert_le _ _).trans (Nat.succ_le_succ hd)
    calc
      (ball G (k + 1) v).card ≤ (closedNeighbors G v).card * 7 ^ k :=
        card_biUnion_le_card_mul _ _ _ (fun w _ ↦ ih w)
      _ ≤ 7 ^ (k + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hc

private theorem has_far_edges_of_large (hdegree : ∀ v, (G.neighborSet v).ncard ≤ 6)
    (hlarge : 589 ≤ G.edgeSet.ncard) : Erdos934.HasFarEdges G 3 := by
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
    have hnear : near.card ≤ 98 :=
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
    have hbound : G.edgeFinset.card ≤ 588 := calc
      G.edgeFinset.card ≤ (near.biUnion incident).card := card_le_card hcover
      _ ≤ near.card * 6 := by
        apply card_biUnion_le_card_mul
        intro a _
        exact card_image_le.trans (by simpa [SimpleGraph.ncard_neighborSet] using hdegree a)
      _ ≤ 588 := Nat.mul_le_mul_right 6 hnear
    omega

end ThresholdNonempty

theorem Erdos934.thresholds36_nonempty : Erdos934.thresholds36.Nonempty :=
  ⟨589, fun _ G ↦ has_far_edges_of_large G⟩

theorem h_three_six_ge : 193 ≤ Erdos934.h 3 6 :=
  Erdos934.h_three_six_ge_of_nonempty Erdos934.thresholds36_nonempty

#print axioms G192.edge_endpoints_edist_le_two
#print axioms G192.no_far_edges
#print axioms Erdos934.small_threshold_not_mem
#print axioms Erdos934.thresholds36_nonempty
#print axioms h_three_six_ge
