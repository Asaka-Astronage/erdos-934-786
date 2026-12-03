import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.LineGraph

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

#print axioms table_spec
#print axioms edge_count
#print axioms neighbor_count_le_five
#print axioms degree_le_five
#print axioms table_pair
#print axioms edge_endpoints_within_two
#print axioms lineGraph_ediam_le_three

end G107
