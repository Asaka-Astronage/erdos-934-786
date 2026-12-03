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

namespace G162

abbrev Vertex := Fin 81

def edges : List (Vertex × Vertex) :=
  [
    (0, 40),
    (4, 40),
    (5, 40),
    (6, 40),
    (13, 41),
    (14, 41),
    (15, 41),
    (0, 42),
    (24, 42),
    (22, 42),
    (23, 42),
    (0, 43),
    (33, 43),
    (32, 43),
    (31, 43),
    (1, 44),
    (10, 44),
    (7, 44),
    (16, 45),
    (1, 45),
    (19, 45),
    (13, 45),
    (1, 46),
    (28, 46),
    (22, 46),
    (25, 46),
    (1, 47),
    (34, 47),
    (37, 47),
    (31, 47),
    (8, 48),
    (2, 48),
    (4, 48),
    (12, 48),
    (17, 49),
    (2, 49),
    (21, 49),
    (13, 49),
    (2, 50),
    (26, 50),
    (22, 50),
    (30, 50),
    (2, 51),
    (35, 51),
    (39, 51),
    (31, 51),
    (11, 52),
    (9, 52),
    (3, 52),
    (4, 52),
    (18, 53),
    (3, 53),
    (20, 53),
    (13, 53),
    (27, 54),
    (3, 54),
    (29, 54),
    (22, 54),
    (3, 55),
    (36, 55),
    (38, 55),
    (31, 55),
    (29, 56),
    (19, 56),
    (5, 56),
    (39, 56),
    (37, 57),
    (20, 57),
    (5, 57),
    (30, 57),
    (5, 58),
    (28, 58),
    (21, 58),
    (38, 58),
    (16, 59),
    (35, 59),
    (27, 59),
    (6, 59),
    (17, 60),
    (36, 60),
    (6, 60),
    (25, 60),
    (18, 61),
    (26, 61),
    (34, 61),
    (6, 61),
    (38, 62),
    (26, 62),
    (14, 62),
    (7, 62),
    (32, 63),
    (17, 63),
    (29, 63),
    (7, 63),
    (35, 64),
    (20, 64),
    (23, 64),
    (7, 64),
    (8, 65),
    (27, 65),
    (37, 65),
    (14, 65),
    (8, 66),
    (18, 66),
    (32, 66),
    (28, 66),
    (8, 67),
    (19, 67),
    (36, 67),
    (23, 67),
    (9, 68),
    (39, 68),
    (14, 68),
    (25, 68),
    (16, 69),
    (9, 69),
    (32, 69),
    (30, 69),
    (9, 70),
    (34, 70),
    (21, 70),
    (23, 70),
    (10, 71),
    (36, 71),
    (30, 71),
    (15, 71),
    (24, 72),
    (18, 72),
    (10, 72),
    (39, 72),
    (33, 73),
    (10, 73),
    (27, 73),
    (21, 73),
    (35, 74),
    (11, 74),
    (28, 74),
    (15, 74),
    (24, 75),
    (17, 75),
    (11, 75),
    (37, 75),
    (11, 76),
    (33, 76),
    (26, 76),
    (19, 76),
    (34, 77),
    (12, 77),
    (29, 77),
    (15, 77),
    (16, 78),
    (24, 78),
    (12, 78),
    (38, 78),
    (25, 79),
    (20, 79),
    (12, 79),
    (33, 79),
    (0, 80),
    (4, 80),
    (41, 80),
    (44, 80)
  ]

def undirectedEdges : List (Sym2 Vertex) :=
  edges.map fun e => s(e.1, e.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem table_spec :
    edges.length = 162 ∧ undirectedEdges.Nodup ∧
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

theorem edge_count : G.edgeFinset.card = 162 := by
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

theorem neighbor_count_le_four : ∀ u : Vertex, (neighbors u).length ≤ 4 := by
  decide

theorem degree_le_four (u : Vertex) : G.degree u ≤ 4 := by
  have hEq : G.neighborFinset u = (neighbors u).toFinset := by
    ext v
    simp [mem_neighbors_iff]
  rw [← G.card_neighborFinset_eq_degree, hEq]
  exact (List.toFinset_card_le _).trans (neighbor_count_le_four u)

theorem edgeSet_ncard : G.edgeSet.ncard = 162 := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, edge_count]

theorem neighborSet_ncard_le_four (v : Vertex) : (G.neighborSet v).ncard ≤ 4 := by
  rw [SimpleGraph.ncard_neighborSet]
  exact degree_le_four v

/-- A walk of length at most two, expressed in terms of its vertices. -/
def withinTwo (u v : Vertex) : Prop :=
  u = v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v

def nearTwo (u : Vertex) : List Vertex :=
  u :: (neighbors u ++ (neighbors u).flatMap neighbors)

theorem mem_nearTwo_iff {u v : Vertex} : v ∈ nearTwo u ↔ withinTwo u v := by
  simp [nearTwo, withinTwo, mem_neighbors_iff, eq_comm]

def withinThree (u v : Vertex) : Prop :=
  withinTwo u v ∨ ∃ w, G.Adj u w ∧ withinTwo w v

def near (u : Vertex) : List Vertex :=
  nearTwo u ++ (neighbors u).flatMap nearTwo

theorem mem_near_iff {u v : Vertex} : v ∈ near u ↔ withinThree u v := by
  simp [near, withinThree, mem_nearTwo_iff, mem_neighbors_iff]

/-- Encode vertex membership by bits indexed by vertex labels. -/
private def vertexMask : List Vertex → Nat
  | [] => 0
  | u :: us => (2 ^ u.val) ||| vertexMask us

private theorem testBit_vertexMask (us : List Vertex) (v : Vertex) :
    (vertexMask us).testBit v.val = true ↔ v ∈ us := by
  induction us with
  | nil => simp [vertexMask]
  | cons u us ih =>
    simp only [vertexMask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, Fin.val_inj, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

/-- Each row stores the radius-three neighborhood of the two endpoints of its edge. -/
private def coverageRows : List ((Vertex × Vertex) × Nat) :=
  edges.zip [
    2245148599919837519544319, 2401291074490794994827263, 2417851639229258349353853, 2417851639229258349353853,
    2417851639229243287666591, 2417851639229243287666591, 2417851639229243287666591, 2245148599919837519544319,
    2417851639229258349355007, 2417851639229258349355007, 2417851639229258349355007, 2245148599919837519544319,
    2417851639229258349355007, 2417851639229258349355007, 2417851639229258349355007, 2417851639229258349405331,
    2417851639229258349405331, 2417851639229258349405331, 2417851639229258349412334, 2417851634443084233703423,
    2417851639229258349412334, 2417851639214964698251263, 2417851634443084233703423, 2417851639229258349412335,
    2417851639227059326156783, 2417851639229258349412335, 2417851634443084233703423, 2417851639229258349412335,
    2417851639229258349412335, 2417851639227059326156783, 2417851639229258349411197, 2417851639229258349411197,
    2401291074490794994827263, 2417851639229258349411197, 2417851639229258349412350, 2417851639211666163367934,
    2417851639229258349412350, 2417851639214964698251263, 2417851639211666163367935, 1208925819614629174706175,
    2417851639227059326156799, 1208925819614629174706175, 2417851639211666163367935, 1208925819614629174706175,
    1208925819614629174706175, 2417851639227059326156799, 2417851639229258349411197, 2417851639229258349411197,
    2417851639229258349411197, 2401291074490794994827263, 2417851639229258349412350, 2417851639211666163367934,
    2417851639229258349412350, 2417851639214964698251263, 1208925819614629174706175, 2417851639211666163367935,
    1208925819614629174706175, 2417851639227059326156799, 2417851639211666163367935, 1208925819614629174706175,
    1208925819614629174706175, 2417851639227059326156799, 1208925819614629174706175, 1208925819614629174706175,
    2417851639209467140112383, 1208925819614629174706175, 1208925819614629174706175, 1208925819614629174706175,
    2417851639209467140112383, 1208925819614629174706175, 2417851639209467140112383, 1208925819614629174706175,
    1208925819614629174706175, 1208925819614629174706175, 1208925819614629174706175, 1208925819614629174706175,
    1208925819614629174706175, 2417851639209467140112383, 1208925819614629174706175, 1208925819614629174706175,
    2417851639209467140112383, 1208925819614629174706175, 1208925819614629174706175, 1208925819614629174706175,
    1208925819614629174706175, 2417851639209467140112383, 2417851639229258349412334, 2417851639229258349412334,
    2417851639214964698251263, 2417851634443084233703423, 2417851639227059326156783, 2417851639229258349412335,
    2417851639229258349412335, 2417851634443084233703423, 2417851639229258349412335, 2417851639229258349412335,
    2417851639227059326156783, 2417851634443084233703423, 2417851639211666163367934, 2417851639229258349412350,
    2417851639229258349412350, 2417851639214964698251263, 2417851639211666163367935, 1208925819614629174706175,
    2417851639227059326156799, 1208925819614629174706175, 2417851639211666163367935, 1208925819614629174706175,
    1208925819614629174706175, 2417851639227059326156799, 2417851639211666163367934, 2417851639229258349412350,
    2417851639214964698251263, 2417851639229258349412350, 1208925819614629174706175, 2417851639211666163367935,
    2417851639227059326156799, 1208925819614629174706175, 2417851639211666163367935, 1208925819614629174706175,
    1208925819614629174706175, 2417851639227059326156799, 2417851634443084233703423, 2417851639229258349412334,
    2417851639229258349412334, 2417851639214964698251263, 2417851639227059326156783, 2417851639229258349412335,
    2417851634443084233703423, 2417851639229258349412335, 2417851639227059326156783, 2417851634443084233703423,
    2417851639229258349412335, 2417851639229258349412335, 2417851639229258349412350, 2417851639211666163367934,
    2417851639229258349412350, 2417851639214964698251263, 2417851639227059326156799, 1208925819614629174706175,
    2417851639211666163367935, 1208925819614629174706175, 2417851639211666163367935, 2417851639227059326156799,
    1208925819614629174706175, 1208925819614629174706175, 2417851639229258349412350, 2417851639211666163367934,
    2417851639229258349412350, 2417851639214964698251263, 1208925819614629174706175, 2417851639227059326156799,
    2417851639211666163367935, 1208925819614629174706175, 1208925819614629174706175, 1208925819614629174706175,
    2417851639211666163367935, 2417851639227059326156799, 2417851639228173899595775, 2417851639228173899595775,
    1395823633520134713245695, 1395823633520134713245695
  ]

set_option maxRecDepth 10000 in
private theorem coverageRows_edges : coverageRows.map Prod.fst = edges := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coverageRows_correct :
    coverageRows.all (fun (e, mask) =>
      decide (vertexMask (near e.1 ++ near e.2) = mask)) = true := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coverage_check :
    coverageRows.all (fun (_, mask) =>
      edges.all (fun f => mask.testBit f.1.val || mask.testBit f.2.val)) = true := by
  decide

theorem table_pair {e f : Vertex × Vertex} (he : e ∈ edges) (hf : f ∈ edges) :
    withinThree e.1 f.1 ∨ withinThree e.1 f.2 ∨
      withinThree e.2 f.1 ∨ withinThree e.2 f.2 := by
  rw [← coverageRows_edges] at he
  obtain ⟨⟨g, mask⟩, hrow, rfl⟩ := List.mem_map.mp he
  have hmask : vertexMask (near g.1 ++ near g.2) = mask :=
    of_decide_eq_true (List.all_eq_true.mp coverageRows_correct _ hrow)
  have h := List.all_eq_true.mp (List.all_eq_true.mp coverage_check _ hrow) f hf
  simp only [← hmask, Bool.or_eq_true, testBit_vertexMask, List.mem_append, mem_near_iff] at h
  tauto

theorem edge_endpoints_within_three {e f : Sym2 Vertex}
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) :
    ∃ u ∈ e, ∃ v ∈ f, withinThree u v := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ x y =>
      have lift (p q : Vertex × Vertex) (hp : p ∈ edges) (hq : q ∈ edges) :
          ∃ u ∈ s(p.1, p.2), ∃ v ∈ s(q.1, q.2), withinThree u v := by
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

private theorem lineGraph_step {e f : G.edgeSet} {u : Vertex}
    (he : u ∈ (e : Sym2 Vertex)) (hf : u ∈ (f : Sym2 Vertex)) :
    G.lineGraph.edist e f ≤ 1 := by
  apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
  by_cases h : e = f
  · exact Or.inr h
  · exact Or.inl (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h, u, he, hf⟩)

private theorem withinTwo_walk {u v : Vertex} (h : withinTwo u v) :
    ∃ p : G.Walk u v, p.length ≤ 2 := by
  rcases h with rfl | huv | ⟨w, huw, hwv⟩
  · exact ⟨.nil, by change 0 ≤ 2; decide⟩
  · exact ⟨.cons huv .nil, by change 1 ≤ 2; decide⟩
  · exact ⟨.cons huw (.cons hwv .nil), le_rfl⟩

private theorem withinThree_walk {u v : Vertex} (h : withinThree u v) :
    ∃ p : G.Walk u v, p.length ≤ 3 := by
  rcases h with h | ⟨w, huw, hwv⟩
  · obtain ⟨p, hp⟩ := withinTwo_walk h
    exact ⟨p, hp.trans (by decide)⟩
  · obtain ⟨p, hp⟩ := withinTwo_walk hwv
    exact ⟨.cons huw p, Nat.succ_le_succ hp⟩

private theorem lineGraph_edist_le_walk {u v : Vertex} (p : G.Walk u v)
    {e f : G.edgeSet} (he : u ∈ (e : Sym2 Vertex)) (hf : v ∈ (f : Sym2 Vertex)) :
    G.lineGraph.edist e f ≤ (p.length : ℕ∞) + 1 := by
  induction p generalizing e with
  | nil => exact lineGraph_step he hf
  | @cons u w v huw p ih =>
    let m : G.edgeSet := ⟨s(u, w), huw⟩
    calc
      G.lineGraph.edist e f ≤ G.lineGraph.edist e m + G.lineGraph.edist m f :=
        G.lineGraph.edist_triangle
      _ ≤ 1 + ((p.length : ℕ∞) + 1) :=
        add_le_add (lineGraph_step he (Sym2.mem_mk_left u w))
          (ih (e := m) (Sym2.mem_mk_right u w) hf)
      _ = (((SimpleGraph.Walk.cons huw p).length : ℕ) : ℕ∞) + 1 := by
        simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        exact add_comm _ _

theorem lineGraph_ediam_le_four : G.lineGraph.ediam ≤ 4 := by
  apply SimpleGraph.ediam_le_of_edist_le
  intro e f
  obtain ⟨u, hu, v, hv, h⟩ := edge_endpoints_within_three e.property f.property
  obtain ⟨p, hp⟩ := withinThree_walk h
  have hp' : (p.length : ℕ∞) ≤ 3 := by exact_mod_cast hp
  exact (lineGraph_edist_le_walk p hu hv).trans ((add_le_add hp' (le_refl (1 : ℕ∞))).trans
    (by decide : (3 : ℕ∞) + 1 ≤ 4))

end G162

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

theorem G162.edge_endpoints_edist_le_three {e f : Sym2 Vertex}
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) :
    ∃ u ∈ e, ∃ v ∈ f, G.edist u v ≤ 3 := by
  obtain ⟨u, hu, v, hv, h⟩ := edge_endpoints_within_three he hf
  obtain ⟨p, hp⟩ := withinThree_walk h
  exact ⟨u, hu, v, hv, p.edist_le.trans (by exact_mod_cast hp)⟩

theorem G162.no_far_edges : ¬ Erdos934.HasFarEdges G 4 := by
  rintro ⟨u, v, w, x, huv, hwx, hfar⟩
  obtain ⟨a, ha, b, hb, hle⟩ :=
    edge_endpoints_edist_le_three (e := s(u, v)) (f := s(w, x)) huv hwx
  have hfour := hfar a (by simpa [Sym2.mem_iff] using ha)
    b (by simpa [Sym2.mem_iff] using hb)
  exact (by decide : ¬ (4 : ℕ∞) ≤ 3) (hfour.trans hle)

namespace Erdos934

/-- The set of thresholds in the definition of `h 4 4`. -/
def thresholds44 : Set ℕ :=
  {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ 4) → m ≤ G.edgeSet.ncard → HasFarEdges G 4}

theorem small_threshold_not_mem (m : ℕ) (hm : m ≤ 162) : m ∉ thresholds44 := by
  intro h
  apply G162.no_far_edges
  exact h 81 G162.G G162.neighborSet_ncard_le_four (G162.edgeSet_ncard ▸ hm)

theorem h_four_four_ge_of_nonempty (hs : thresholds44.Nonempty) : 163 ≤ h 4 4 := by
  change 163 ≤ sInf thresholds44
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

private theorem mem_ball_three {u v : Fin n} (h : G.edist u v < 4) : v ∈ ball G 3 u := by
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top (h.trans_le le_top).ne
  apply mem_ball_of_walk G p
  have hlen : (p.length : ℕ∞) < (↑(4 : ℕ) : ℕ∞) := hp ▸ h
  exact Nat.le_of_lt_succ (by exact_mod_cast hlen)

private theorem card_ball (hdegree : ∀ v, (G.neighborSet v).ncard ≤ 4)
    (k : ℕ) (v : Fin n) : (ball G k v).card ≤ 5 ^ k := by
  classical
  induction k generalizing v with
  | zero => simp [ball]
  | succ k ih =>
    have hc : (closedNeighbors G v).card ≤ 5 := by
      have hd := hdegree v
      rw [SimpleGraph.ncard_neighborSet] at hd
      exact (card_insert_le _ _).trans (Nat.succ_le_succ hd)
    calc
      (ball G (k + 1) v).card ≤ (closedNeighbors G v).card * 5 ^ k :=
        card_biUnion_le_card_mul _ _ _ (fun w _ ↦ ih w)
      _ ≤ 5 ^ (k + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hc

private theorem has_far_edges_of_large (hdegree : ∀ v, (G.neighborSet v).ncard ≤ 4)
    (hlarge : 1001 ≤ G.edgeSet.ncard) : Erdos934.HasFarEdges G 4 := by
  classical
  have hcard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hcard] at hlarge
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < G.edgeFinset.card)
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    by_contra hfar
    let near := ball G 3 u ∪ ball G 3 v
    let incident (a : Fin n) := (G.neighborFinset a).image (fun b ↦ s(a, b))
    have hnear : near.card ≤ 250 :=
      (card_union_le _ _).trans (Nat.add_le_add (card_ball G hdegree 3 u)
        (card_ball G hdegree 3 v))
    have hcover : G.edgeFinset ⊆ near.biUnion incident := by
      intro f hf
      induction f using Sym2.inductionOn with
      | _ w x =>
        have hwx : G.Adj w x := SimpleGraph.mem_edgeFinset.mp hf
        have hn : ¬ ∀ a ∈ ({u, v} : Set (Fin n)), ∀ b ∈ ({w, x} : Set (Fin n)),
            (4 : ℕ∞) ≤ G.edist a b :=
          fun hh ↦ hfar ⟨u, v, w, x, huv, hwx, hh⟩
        push Not at hn
        obtain ⟨a, ha, b, hb, hab⟩ := hn
        have hbnear : b ∈ near := by
          rcases Set.mem_insert_iff.mp ha with rfl | ha
          · exact mem_union_left _ (mem_ball_three G hab)
          · obtain rfl := Set.mem_singleton_iff.mp ha
            exact mem_union_right _ (mem_ball_three G hab)
        apply mem_biUnion.mpr
        refine ⟨b, hbnear, ?_⟩
        rcases Set.mem_insert_iff.mp hb with rfl | hb
        · exact mem_image.mpr ⟨x, (SimpleGraph.mem_neighborFinset _ _ _).mpr hwx, rfl⟩
        · obtain rfl := Set.mem_singleton_iff.mp hb
          exact mem_image.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hwx.symm,
            Sym2.eq_swap⟩
    have hbound : G.edgeFinset.card ≤ 1000 := calc
      G.edgeFinset.card ≤ (near.biUnion incident).card := card_le_card hcover
      _ ≤ near.card * 4 := by
        apply card_biUnion_le_card_mul
        intro a _
        exact card_image_le.trans (by simpa [SimpleGraph.ncard_neighborSet] using hdegree a)
      _ ≤ 1000 := Nat.mul_le_mul_right 4 hnear
    omega

end ThresholdNonempty

theorem Erdos934.thresholds44_nonempty : Erdos934.thresholds44.Nonempty :=
  ⟨1001, fun _ G ↦ has_far_edges_of_large G⟩

theorem h_four_four_ge : 163 ≤ Erdos934.h 4 4 :=
  Erdos934.h_four_four_ge_of_nonempty Erdos934.thresholds44_nonempty

#print axioms G162.edge_endpoints_edist_le_three
#print axioms G162.no_far_edges
#print axioms Erdos934.small_threshold_not_mem
#print axioms Erdos934.thresholds44_nonempty
#print axioms h_four_four_ge
#print axioms G162.edge_count
#print axioms G162.degree_le_four
#print axioms G162.edgeSet_ncard
#print axioms G162.neighborSet_ncard_le_four
#print axioms G162.lineGraph_ediam_le_four
