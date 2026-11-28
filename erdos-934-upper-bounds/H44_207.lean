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

namespace H44

open Finset SimpleGraph
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
private lemma close_edges (hf : ¬ Erdos934.HasFarEdges G 4)
    {u v x y : V} (huv : G.Adj u v) (hxy : G.Adj x y) :
    ∃ a ∈ ({u,v} : Finset V), ∃ b ∈ ({x,y} : Finset V), G.edist a b < 4 := by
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


-- Directed edges reached after exactly k extensions without immediate reversal.
private def edgeStage (u v : V) : ℕ → Finset (V × V)
  | 0 => {(u,v), (v,u)}
  | k + 1 => (edgeStage u v k).biUnion (next G)

private def edgeBall (u v : V) : ℕ → Finset (V × V)
  | 0 => edgeStage G u v 0
  | k + 1 => edgeBall u v k ∪ edgeStage G u v (k + 1)

private lemma stage_subset (u v : V) (k : ℕ) :
    edgeStage G u v k ⊆ edgeBall G u v k := by
  cases k with
  | zero => exact Subset.rfl
  | succ k => exact subset_union_right

private lemma ball_mono (u v : V) {i j : ℕ} (h : i ≤ j) :
    edgeBall G u v i ⊆ edgeBall G u v j := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans subset_union_left

private lemma ball_next {u v : V} {k : ℕ} {e f : V × V}
    (he : e ∈ edgeBall G u v k) (hf : f ∈ next G e) :
    f ∈ edgeBall G u v (k + 1) := by
  induction k with
  | zero =>
    exact stage_subset G u v 1 (mem_biUnion.mpr ⟨e, he, hf⟩)
  | succ k ih =>
    rcases mem_union.mp he with he | he
    · exact mem_union_left _ (ih he)
    · exact stage_subset G u v (k + 2) (mem_biUnion.mpr ⟨e, he, hf⟩)

private lemma walk_ball {u v a b : V} (p : G.Walk a b)
    {k : ℕ} {c : V} (hc : (c,a) ∈ edgeBall G u v k) :
    ∃ d, (d,b) ∈ edgeBall G u v (k + p.length) := by
  induction p generalizing k c with
  | nil => exact ⟨c, hc⟩
  | @cons a z b haz p ih =>
    have hz : ∃ d, (d,z) ∈ edgeBall G u v (k + 1) := by
      by_cases h : z = c
      · subst z
        have prev {i : ℕ} (hi : (c,a) ∈ edgeStage G u v i) :
            ∃ d, (d,c) ∈ edgeBall G u v i := by
          cases i with
          | zero =>
            refine ⟨a, ?_⟩
            change (a,c) ∈ ({(u,v), (v,u)} : Finset (V × V))
            simp only [edgeStage, mem_insert, mem_singleton, Prod.mk.injEq] at hi ⊢
            tauto
          | succ i =>
            obtain ⟨⟨d,e⟩, hd, hn⟩ := mem_biUnion.mp hi
            have hce := ((mem_next G).mp hn).1
            subst e
            exact ⟨d, ball_mono G u v (Nat.le_succ i) (stage_subset G u v i hd)⟩
        have aux (i : ℕ) (hi : (c,a) ∈ edgeBall G u v i) :
            ∃ d, (d,c) ∈ edgeBall G u v i := by
          induction i with
          | zero => exact prev hi
          | succ i ih =>
            rcases mem_union.mp hi with hh | hh
            · obtain ⟨d, hd⟩ := ih hh
              exact ⟨d, mem_union_left _ hd⟩
            · exact prev hh
        obtain ⟨d, hd⟩ := aux k hc
        exact ⟨d, ball_mono G u v (Nat.le_succ k) hd⟩
      · exact ⟨a, ball_next G hc ((mem_next G).mpr ⟨rfl, haz, h⟩)⟩
    obtain ⟨d, hd⟩ := hz
    simpa [Walk.length_cons, Nat.add_assoc, Nat.add_comm 1] using ih hd

private lemma root_bound (hf : ¬ Erdos934.HasFarEdges G 4) {u v : V}
    (huv : G.Adj u v) (hd : ∀ x, G.degree x ≤ 4) :
    G.edgeFinset.card ≤ 1 + (G.degree u - 1 + (G.degree v - 1)) * 40 := by
  let s := G.degree u - 1 + (G.degree v - 1)
  let edge : V × V → Sym2 V := fun e => s(e.1,e.2)
  have adj (k : ℕ) (e) (he : e ∈ edgeStage G u v k) : G.Adj e.1 e.2 := by
    cases k with
    | zero =>
      rcases mem_insert.mp he with rfl | he
      · exact huv
      · rw [mem_singleton.mp he]
        exact huv.symm
    | succ k =>
      obtain ⟨⟨a,b⟩, _, hh⟩ := mem_biUnion.mp he
      obtain ⟨c,d⟩ := e
      obtain ⟨rfl, hh, _⟩ := (mem_next G).mp hh
      exact hh
  have stage1 : (edgeStage G u v 1).card ≤ s := by
    change (({(u,v),(v,u)} : Finset (V × V)).biUnion (next G)).card ≤ s
    simp only [biUnion_insert, singleton_biUnion]
    exact (card_union_le _ _).trans_eq (by simp [s, next_card G huv, next_card G huv.symm, Nat.add_comm])
  have step (k : ℕ) : (edgeStage G u v (k+1)).card ≤ (edgeStage G u v k).card * 3 := by
    apply cover_card
    rintro ⟨a,b⟩ he
    rw [next_card G (adj k (a,b) he)]
    change G.degree b - 1 ≤ 3
    have := hd b
    omega
  have hcover : G.edgeFinset ⊆ (edgeBall G u v 4).image edge := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      have hxy : G.Adj x y := by simpa using he
      have cover {a b c d : V} (ha : (a,b) ∈ edgeBall G u v 0)
          (hc : G.edist b c < 4) (hcd : G.Adj c d) :
          s(c,d) ∈ (edgeBall G u v 4).image edge := by
        obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (hc.trans_le le_top).ne
        have hl : (p.length : ℕ∞) < (↑(4 : ℕ) : ℕ∞) := hp ▸ hc
        have hn : p.length < 4 := by exact_mod_cast hl
        obtain ⟨z, hz⟩ := walk_ball G p ha
        simp only [zero_add] at hz
        by_cases h : d = z
        · subst d
          rw [Sym2.eq_swap]
          exact mem_image_of_mem edge (ball_mono G u v (by omega) hz)
        · exact mem_image_of_mem edge (ball_mono G u v (by omega)
            (ball_next G hz ((mem_next G).mpr ⟨rfl, hcd, h⟩)))
      obtain ⟨a, ha, b, hb, hn⟩ := close_edges G hf huv hxy
      simp only [mem_insert, mem_singleton] at ha hb
      have h₁ : (u,v) ∈ edgeBall G u v 0 := mem_insert_self _ _
      have h₂ : (v,u) ∈ edgeBall G u v 0 := mem_insert_of_mem (mem_singleton_self _)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact cover h₂ hn hxy
      · rw [Sym2.eq_swap]
        exact cover h₂ hn hxy.symm
      · exact cover h₁ hn hxy
      · rw [Sym2.eq_swap]
        exact cover h₁ hn hxy.symm
  have base : ((edgeBall G u v 0).image edge).card = 1 := by
    change (({(u,v),(v,u)} : Finset (V × V)).image edge).card = 1
    simp [edge, Sym2.eq_swap]
  have addStage (k : ℕ) : ((edgeBall G u v (k+1)).image edge).card ≤
      ((edgeBall G u v k).image edge).card + (edgeStage G u v (k+1)).card := by
    rw [edgeBall, image_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have := card_le_card hcover
  have := step 1
  have := step 2
  have := step 3
  have := addStage 0
  have := addStage 1
  have := addStage 2
  have := addStage 3
  norm_num at *
  omega

private lemma active_regular (hf : ¬ Erdos934.HasFarEdges G 4)
    (hd : ∀ x, G.degree x ≤ 4) (hm : 202 ≤ G.edgeFinset.card) :
    ∀ x ∈ active G, G.degree x = 4 := by
  intro x hx
  obtain ⟨y, hy⟩ := card_pos.mp ((active_mem G).mp hx)
  have hxy : G.Adj x y := by simpa using hy
  have := root_bound G hf hxy hd
  have := hd x
  have := hd y
  omega

/-! ## Counting from a root vertex -/

private def layer (u : V) (i : ℕ) : Finset V :=
  (active G).filter (fun x => G.edist u x = (i : ℕ∞))

private def outer (u : V) : Finset V :=
  (active G).filter (fun x => (4 : ℕ∞) ≤ G.edist u x)

omit [DecidableEq V] in
private lemma mem_layer {u x : V} {i : ℕ} :
    x ∈ layer G u i ↔ x ∈ active G ∧ G.edist u x = (i : ℕ∞) := mem_filter

omit [DecidableEq V] in
private lemma mem_outer {u x : V} :
    x ∈ outer G u ↔ x ∈ active G ∧ (4 : ℕ∞) ≤ G.edist u x := mem_filter

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma distance_step {u x y : V} (hxy : G.Adj x y) :
    G.edist u y ≤ G.edist u x + 1 := by
  simpa only [edist_eq_one_iff_adj.mpr hxy] using
    (SimpleGraph.edist_triangle (G := G) (u := u) (v := x) (w := y))

omit [DecidableEq V] in
private lemma adj_layer_bounds {u x y : V} {i : ℕ}
    (hx : x ∈ layer G u i) (hxy : G.Adj x y) :
    ∃ j : ℕ, y ∈ layer G u j ∧ j ≤ i + 1 ∧ i ≤ j + 1 := by
  have h₁ := distance_step G (u := u) hxy
  rw [(mem_layer G).mp hx |>.2] at h₁
  have hc : (i : ℕ∞) + 1 = ((i+1 : ℕ) : ℕ∞) := by norm_cast
  rw [hc] at h₁
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp
    ((h₁.trans_lt (ENat.natCast_lt_top _)).ne)
  have h₂ := distance_step G (u := u) hxy.symm
  rw [(mem_layer G).mp hx |>.2, ← hj] at h₂
  exact ⟨j, (mem_layer G).mpr ⟨adj_active G hxy.symm, hj.symm⟩,
    ENat.natCast_le_natCast.mp (hj ▸ h₁),
    ENat.natCast_le_natCast.mp (by push_cast; exact h₂)⟩

omit [DecidableEq V] in
private lemma layer_zero {u : V} (hu : u ∈ active G) :
    layer G u 0 = {u} := by
  ext x
  simp only [mem_layer, Nat.cast_zero, edist_eq_zero_iff, mem_singleton]
  exact ⟨fun h => h.2.symm, fun h => by subst x; exact ⟨hu,rfl⟩⟩

omit [DecidableEq V] in
private lemma layer_one (u : V) : layer G u 1 = G.neighborFinset u := by
  ext x
  simp only [mem_layer, Nat.cast_one, edist_eq_one_iff_adj, mem_neighborFinset]
  exact ⟨And.right, fun h => ⟨adj_active G h.symm, h⟩⟩

omit [DecidableEq V] in
private lemma parent {u x : V} {i : ℕ} (hx : x ∈ layer G u (i + 1)) :
    ∃ y, y ∈ nbr G (layer G u i) x := by
  have hx' := (mem_layer G).mp hx |>.2
  rw [edist_comm] at hx'
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hx'
  cases p with
  | nil => simp at hp
  | @cons x y _ hxy p =>
    have hy : G.edist u y ≤ (i : ℕ∞) := by
      rw [edist_comm]
      have hlen : p.length = i := by simp at hp; omega
      rw [← hlen]
      exact p.edist_le
    obtain ⟨j, hj, hj₁, hj₂⟩ := adj_layer_bounds G hx hxy
    rw [(mem_layer G).mp hj |>.2, ENat.natCast_le_natCast] at hy
    have : j = i := by omega
    subst j
    exact ⟨y, (mem_nbr G).mpr ⟨hj,hxy⟩⟩

private def paths (u : V) : ℕ → V → ℕ
  | 0 => fun _ => 1
  | i + 1 => fun x => ∑ y ∈ nbr G (layer G u i) x, paths u i y

private def pathTotal (u : V) (i : ℕ) : ℕ :=
  ∑ x ∈ layer G u i, paths G u i x

omit [DecidableEq V] in
private lemma paths_pos {u x : V} {i : ℕ} (hx : x ∈ layer G u i) :
    1 ≤ paths G u i x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    obtain ⟨y, hy⟩ := parent G hx
    exact (ih ((mem_nbr G).mp hy).1).trans (single_le_sum (fun _ _ => Nat.zero_le _) hy)

omit [DecidableEq V] in
private lemma parents_le_paths (u x : V) (i : ℕ) :
    (nbr G (layer G u i) x).card ≤ paths G u (i+1) x := by
  rw [card_eq_sum_ones]
  exact sum_le_sum (fun y hy => paths_pos G ((mem_nbr G).mp hy).1)

omit [DecidableEq V] in
private lemma pathTotal_succ (u : V) (i : ℕ) :
    pathTotal G u (i+1) =
      ∑ x ∈ layer G u i, (nbr G (layer G u (i+1)) x).card * paths G u i x := by
  exact weighted_swap G _ _ _

private lemma nbr_degree_partition {u x : V} {i : ℕ} (hx : x ∈ layer G u (i+1)) :
    (nbr G (layer G u i) x).card +
    (nbr G (layer G u (i+1)) x).card +
    (nbr G (layer G u (i+2)) x).card = G.degree x := by
  let A := nbr G (layer G u i) x
  let B := nbr G (layer G u (i+1)) x
  let C := nbr G (layer G u (i+2)) x
  have dis {j k : ℕ} (h : j ≠ k) :
      Disjoint (nbr G (layer G u j) x) (nbr G (layer G u k) x) := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    apply h
    exact ENat.natCast_inj.mp (((mem_layer G).mp ((mem_nbr G).mp hy).1).2.symm.trans
      ((mem_layer G).mp ((mem_nbr G).mp hz).1).2)
  have hAB : Disjoint A B := dis (by omega)
  have hAC : Disjoint A C := dis (by omega)
  have hBC : Disjoint B C := dis (by omega)
  change A.card + B.card + C.card = _
  rw [← card_union_of_disjoint hAB, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨hAC,hBC⟩),
    ← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp only [A, B, C, mem_union, mem_nbr, mem_neighborFinset]
  constructor
  · rintro ((⟨_,h⟩ | ⟨_,h⟩) | ⟨_,h⟩) <;> exact h
  · intro hy
    obtain ⟨j, hj, h₁, h₂⟩ := adj_layer_bounds G hx hy
    have : j = i ∨ j = i+1 ∨ j = i+2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨hj,hy⟩)
    · exact Or.inl (Or.inr ⟨hj,hy⟩)
    · exact Or.inr ⟨hj,hy⟩

-- Branch paths distinguish the first step away from the root.
private def branch (u v : V) : ℕ → V → ℕ
  | 0 => fun x => if x = v then 1 else 0
  | i + 1 => fun x => ∑ y ∈ nbr G (layer G u (i+1)) x, branch u v i y

private def directions (u x : V) : Finset V :=
  (layer G u 1).filter (fun v => 0 < branch G u v 3 x ∧ x ∈ layer G u 4)

private def outerPaths (u x : V) : ℕ :=
  if x ∈ layer G u 4 then paths G u 4 x else 0

omit [DecidableEq V] in
private lemma paths_one {u x : V} (hu : u ∈ active G) (hx : x ∈ layer G u 1) :
    paths G u 1 x = 1 := by
  have hh : G.Adj x u := by rw [layer_one] at hx; exact (show G.Adj u x by simpa using hx).symm
  simp [paths, layer_zero G hu, nbr, filter_singleton, hh]

private lemma branch_sum {u : V} (hu : u ∈ active G) {x : V} {i : ℕ}
    (hx : x ∈ layer G u (i+1)) :
    (∑ v ∈ layer G u 1, branch G u v i x) = paths G u (i+1) x := by
  induction i generalizing x with
  | zero => rw [paths_one G hu hx]; simp [branch, hx]
  | succ i ih =>
    simp only [branch, paths]
    rw [sum_comm]
    exact sum_congr rfl (fun y hy => ih ((mem_nbr G).mp hy).1)

private lemma directions_le {u x : V} (hu : u ∈ active G) :
    (directions G u x).card ≤ outerPaths G u x := by
  by_cases hx : x ∈ layer G u 4
  · rw [outerPaths, ite_eq_left hx, ← branch_sum G hu (i := 3) hx]
    simp only [directions, hx, and_true, card_eq_sum_ones, sum_filter]
    exact sum_le_sum (fun v _ => by split <;> omega)
  · simp [directions, outerPaths, hx]

private lemma branch_walk {u v : V} (hv : v ∈ layer G u 1) {x : V}
    (p : G.Walk x v) (hx : x ∈ layer G u (p.length+1)) :
    0 < branch G u v p.length x := by
  induction p with
  | nil => simp [branch]
  | @cons x y v hxy p ih =>
    have hbound : G.edist u y ≤ ((p.length+1 : ℕ) : ℕ∞) := by
      have ht := SimpleGraph.edist_triangle (G := G) (u := u) (v := v) (w := y)
      rw [(mem_layer G).mp hv |>.2, edist_comm (u := v)] at ht
      calc
        _ ≤ (↑(1 : ℕ) : ℕ∞) + G.edist y v := ht
        _ ≤ (↑(1 : ℕ) : ℕ∞) + ↑p.length := add_le_add_right p.edist_le _
        _ = _ := by norm_cast; omega
    obtain ⟨j, hj, _, h₂⟩ := adj_layer_bounds G hx hxy
    rw [(mem_layer G).mp hj |>.2, ENat.natCast_le_natCast] at hbound
    simp only [Walk.length_cons] at h₂
    have he : j = p.length+1 := by omega
    subst j
    have hp := ih hv hj
    exact hp.trans_le (single_le_sum (fun _ _ => Nat.zero_le _)
      ((mem_nbr G).mpr ⟨hj,hxy⟩))

private lemma direction_of_near {u v x : V} (hv : v ∈ layer G u 1)
    (hx : x ∈ outer G u) (hn : G.edist v x < 4) :
    v ∈ directions G u x := by
  rw [edist_comm] at hn
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (hn.trans_le le_top).ne
  have hp' : p.length < 4 := ENat.natCast_lt_natCast.mp (hp ▸ hn)
  have hbound : G.edist u x ≤ ((p.length+1 : ℕ) : ℕ∞) := by
    have ht := SimpleGraph.edist_triangle (G := G) (u := u) (v := v) (w := x)
    rw [(mem_layer G).mp hv |>.2, edist_comm (u := v), ← hp] at ht
    simpa [Nat.cast_add, add_comm] using ht
  have hl : p.length = 3 := by
    have hh : 4 ≤ p.length + 1 := ENat.natCast_le_natCast.mp (((mem_outer G).mp hx).2.trans hbound)
    omega
  have hx' : x ∈ layer G u (p.length+1) := (mem_layer G).mpr
    ⟨((mem_outer G).mp hx).1, le_antisymm hbound (by rw [hl]; exact ((mem_outer G).mp hx).2)⟩
  have hb := branch_walk G hv p hx'
  rw [hl] at hb hx'
  exact mem_filter.mpr ⟨hv,hb,hx'⟩

private lemma outer_cover (hf : ¬ Erdos934.HasFarEdges G 4) {u x y : V}
    (hx : x ∈ outer G u) (hy : y ∈ outer G u) (hxy : G.Adj x y) :
    layer G u 1 ⊆ directions G u x ∪ directions G u y := by
  intro v hv
  have huv : G.Adj u v := by rw [layer_one] at hv; simpa using hv
  obtain ⟨a,ha,b,hb,hn⟩ := close_edges G hf huv hxy
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (not_lt_of_ge ((mem_outer G).mp hx).2 hn).elim
  · exact (not_lt_of_ge ((mem_outer G).mp hy).2 hn).elim
  · exact mem_union_left _ (direction_of_near G hv hx hn)
  · exact mem_union_right _ (direction_of_near G hv hy hn)

private lemma outer_degree {u x : V} (hx : x ∈ outer G u) :
    (nbr G (layer G u 3) x).card + (nbr G (outer G u) x).card = G.degree x := by
  have hd : Disjoint (nbr G (layer G u 3) x) (nbr G (outer G u) x) := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    have h := ((mem_outer G).mp ((mem_nbr G).mp hz).1).2
    rw [((mem_layer G).mp ((mem_nbr G).mp hy).1).2] at h
    exact (by decide : ¬ (4 : ℕ∞) ≤ (↑(3 : ℕ) : ℕ∞)) h
  rw [← card_union_of_disjoint hd, ← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp only [mem_union, mem_nbr, mem_neighborFinset]
  constructor
  · rintro (⟨_,h⟩ | ⟨_,h⟩) <;> exact h
  · intro hy
    by_cases hh : (4 : ℕ∞) ≤ G.edist u y
    · exact Or.inr ⟨(mem_outer G).mpr ⟨adj_active G hy.symm, hh⟩,hy⟩
    · obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp ((lt_of_not_ge hh).trans_le le_top).ne
      have hj₁ : j < 4 := ENat.natCast_lt_natCast.mp (hj ▸ lt_of_not_ge hh)
      have ht := ((mem_outer G).mp hx).2.trans (distance_step G (u := u) hy.symm)
      rw [← hj] at ht
      have hj₂ : 4 ≤ j+1 := ENat.natCast_le_natCast.mp (by push_cast; exact ht)
      have he : j = 3 := by omega
      exact Or.inl ⟨(mem_layer G).mpr ⟨adj_active G hy.symm, he ▸ hj.symm⟩,hy⟩

private lemma outerPaths_parent {u x : V} (ho : x ∈ outer G u) :
    (nbr G (layer G u 3) x).card ≤ outerPaths G u x := by
  by_cases hx : x ∈ layer G u 4
  · simpa [outerPaths, hx] using parents_le_paths G u x 3
  · rw [outerPaths, ite_eq_right hx]
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨z,hz,_,_⟩ := adj_layer_bounds G ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy).2.symm
    have hh := ((mem_outer G).mp ho).2
    rw [((mem_layer G).mp hz).2] at hh
    have hh' : 4 ≤ z := ENat.natCast_le_natCast.mp hh
    have : z = 4 := by omega
    exact hx (this ▸ hz)

-- Six times the fractional charge assigned to an endpoint of an outer edge.
private def outerWeight (a w : ℕ) : ℕ :=
  if w = 0 then 0 else if w = 1 then 1 else if w = 2 then (if a = 1 then 4 else 3) else 6

private lemma outerWeight_vertex {a b w : ℕ}
    (hab : a + b = 4) (haw : a ≤ w) :
    6*a + outerWeight a w * b ≤ 9*w := by
  unfold outerWeight
  repeat
    first | split | omega

private lemma outerWeight_edge {a b w z : ℕ} (h : 4 ≤ w+z) :
    6 ≤ outerWeight a w + outerWeight b z := by
  unfold outerWeight
  repeat
    first | split | omega

private lemma sum_outerPaths (u : V) :
    (∑ x ∈ outer G u, outerPaths G u x) = pathTotal G u 4 := by
  unfold pathTotal outerPaths
  rw [← sum_filter]
  congr 1
  ext x
  simp only [mem_filter]
  exact ⟨And.right, fun h => ⟨(mem_outer G).mpr ⟨((mem_layer G).mp h).1,
    by rw [((mem_layer G).mp h).2]; rfl⟩,h⟩⟩

private lemma outer_area (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) {u : V} (hu : u ∈ active G) :
    2*(∑ x ∈ outer G u, (nbr G (layer G u 3) x).card) +
      (∑ x ∈ outer G u, (nbr G (outer G u) x).card) ≤ 3*pathTotal G u 4 := by
  let U := outer G u
  let a := fun x => (nbr G (layer G u 3) x).card
  let b := fun x => (nbr G U x).card
  let w := outerPaths G u
  let f := fun x => outerWeight (a x) (w x)
  have huv : (layer G u 1).card = 4 := by
    rw [layer_one, card_neighborFinset_eq_degree, reg u hu]
  have hab (x) (hx : x ∈ U) : a x + b x = 4 :=
    (outer_degree G hx).trans (reg x ((mem_outer G).mp hx).1)
  have hvertex (x) (hx : x ∈ U) : 6*a x + f x * b x ≤ 9*w x := by
    exact outerWeight_vertex (hab x hx) (outerPaths_parent G hx)
  have hcover (x y) (hx : x ∈ U) (hy : y ∈ nbr G U x) : 6 ≤ f x + f y := by
    apply outerWeight_edge
    have h := card_le_card (outer_cover G hf hx ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy).2)
    rw [huv] at h
    exact h.trans ((card_union_le _ _).trans (Nat.add_le_add (directions_le G hu) (directions_le G hu)))
  have hs : 6*(∑ x ∈ U, b x) ≤ 2*(∑ x ∈ U, f x * b x) := by
    calc
      _ = ∑ x ∈ U, ∑ _y ∈ nbr G U x, 6 := by rw [mul_sum]; simp [b, Nat.mul_comm 6]
      _ ≤ ∑ x ∈ U, ∑ y ∈ nbr G U x, (f x + f y) :=
        sum_le_sum (fun x hx => sum_le_sum (hcover x · hx ·))
      _ = _ := by
        simp only [sum_add_distrib]
        rw [weighted_swap G]
        simp only [sum_const, Nat.nsmul_eq_mul, two_mul]
        simp [b, Nat.mul_comm]
  have ht := sum_le_sum hvertex
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_outerPaths G] at ht
  change 2*(∑ x ∈ U, a x) + (∑ x ∈ U, b x) ≤ _
  omega

private def crossing (u : V) (i : ℕ) : ℕ :=
  ∑ x ∈ layer G u (i+1), (nbr G (layer G u i) x).card

-- Each edge within a layer contributes two orientations.
private def within (u : V) (i : ℕ) : ℕ :=
  ∑ x ∈ layer G u i, (nbr G (layer G u i) x).card

private def parentExcess (u : V) (i : ℕ) : ℕ :=
  ∑ x ∈ layer G u (i+1),
    paths G u (i+1) x * ((nbr G (layer G u i) x).card - 1)

private lemma path_loss (reg : ∀ x ∈ active G, G.degree x = 4) (u : V) (i : ℕ) :
    pathTotal G u (i+2) + within G u (i+1) + parentExcess G u i ≤
      3 * pathTotal G u (i+1) := by
  rw [pathTotal_succ G u (i+1)]
  simp only [within, parentExcess, pathTotal, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro x hx
  let a := (nbr G (layer G u i) x).card
  let b := (nbr G (layer G u (i+1)) x).card
  let c := (nbr G (layer G u (i+2)) x).card
  let w := paths G u (i+1) x
  have hdeg : a+b+c = 4 := (nbr_degree_partition G hx).trans (reg x ((mem_layer G).mp hx).1)
  obtain ⟨y, hy⟩ := parent G hx
  have ha : 1 ≤ a := card_pos.mpr ⟨y,hy⟩
  have hb : b ≤ w*b := by simpa using Nat.mul_le_mul_right b (paths_pos G hx)
  change c*w + b + w*(a-1) ≤ 3*w
  calc
    _ ≤ w*(c+b+(a-1)) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm w c]; omega
    _ = _ := by rw [show c+b+(a-1) = 3 by omega, Nat.mul_comm]

omit [DecidableEq V] in
private lemma pathTotal_one {u : V} (hu : u ∈ active G) :
    pathTotal G u 1 = G.degree u := by
  unfold pathTotal
  rw [sum_congr rfl (fun x hx => paths_one G hu hx)]
  simp [layer_one]

omit [DecidableEq V] in
private lemma crossing_le (u : V) (i : ℕ) :
    crossing G u i ≤ pathTotal G u (i+1) :=
  sum_le_sum (fun x _ => parents_le_paths G u x i)

omit [DecidableEq V] in
private lemma cross_layer (u : V) (i : ℕ) :
    (∑ x ∈ layer G u i, (nbr G (layer G u (i+1)) x).card) = crossing G u i :=
  cross_swap G _ _

omit [DecidableEq V] in
private lemma crossing_zero {u : V} (hu : u ∈ active G) :
    crossing G u 0 = G.degree u := by
  rw [← cross_layer, layer_zero G hu, sum_singleton, layer_one]
  congr 1
  ext x
  simp [mem_nbr]

omit [DecidableEq V] in
private lemma layer_disjoint (u : V) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (layer G u i) (layer G u j) := by
  apply Finset.disjoint_left.mpr
  intro x hi hj
  exact hij (ENat.natCast_inj.mp (((mem_layer G).mp hi).2.symm.trans ((mem_layer G).mp hj).2))

private lemma sum_partition (u : V) (f : V → ℕ) :
    (∑ x ∈ active G, f x) =
      (∑ x ∈ layer G u 0, f x) + (∑ x ∈ layer G u 1, f x) +
      (∑ x ∈ layer G u 2, f x) + (∑ x ∈ layer G u 3, f x) +
      (∑ x ∈ outer G u, f x) := by
  let I := (range 4).biUnion (layer G u)
  have hIU : Disjoint I (outer G u) := by
    apply Finset.disjoint_left.mpr
    intro x hx hh
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
    have h := ((mem_outer G).mp hh).2
    rw [((mem_layer G).mp hx).2] at h
    exact (not_le_of_gt (mem_range.mp hi)) (ENat.natCast_le_natCast.mp h)
  have hAll : active G = I ∪ outer G u := by
    ext x
    simp only [I, mem_union, mem_biUnion, mem_range, mem_outer, mem_layer]
    constructor
    · intro hx
      by_cases h : (4 : ℕ∞) ≤ G.edist u x
      · exact Or.inr ⟨hx,h⟩
      · have hl := lt_of_not_ge h
        obtain ⟨i, hi⟩ := ENat.ne_top_iff_exists.mp (hl.trans_le le_top).ne
        exact Or.inl ⟨i, ENat.natCast_lt_natCast.mp (hi ▸ hl), hx, hi.symm⟩
    · rintro (⟨_,_,hx,_⟩ | ⟨hx,_⟩) <;> exact hx
  rw [hAll, sum_union hIU]
  have hp : (↑(range 4) : Set ℕ).PairwiseDisjoint (layer G u) :=
    fun _ _ _ _ h => layer_disjoint G u h
  rw [show (∑ x ∈ I, f x) = ∑ i ∈ range 4, ∑ x ∈ layer G u i, f x from sum_biUnion hp]
  simp [sum_range_succ]

omit [DecidableEq V] in
private lemma outer_crossing (u : V) :
    (∑ x ∈ outer G u, (nbr G (layer G u 3) x).card) = crossing G u 3 := by
  rw [cross_swap G, ← cross_layer]
  apply sum_congr rfl
  intro x hx
  congr 1
  ext y
  simp only [mem_nbr]
  constructor
  · rintro ⟨hy, hxy⟩
    obtain ⟨i, hi, hle, _⟩ := adj_layer_bounds G hx hxy
    have hh := ((mem_outer G).mp hy).2
    rw [((mem_layer G).mp hi).2] at hh
    have hge : 4 ≤ i := ENat.natCast_le_natCast.mp hh
    have : i = 4 := by omega
    rw [this] at hi
    exact ⟨hi,hxy⟩
  · rintro ⟨hy, hxy⟩
    exact ⟨(mem_outer G).mpr ⟨((mem_layer G).mp hy).1,
      by rw [((mem_layer G).mp hy).2]; rfl⟩, hxy⟩

private lemma layer_degree_sum (u : V) (i : ℕ) :
    (∑ x ∈ layer G u (i+1), G.degree x) =
      crossing G u i + within G u (i+1) + crossing G u (i+1) := by
  rw [← cross_layer G u (i+1)]
  simp only [crossing, within, ← sum_add_distrib]
  exact sum_congr rfl (fun x hx => (nbr_degree_partition G hx).symm)

private lemma total_edges {u : V} (hu : u ∈ active G) :
    2*G.edgeFinset.card =
      2*(crossing G u 0 + crossing G u 1 + crossing G u 2 + crossing G u 3) +
      (within G u 1 + within G u 2 + within G u 3) +
      (∑ x ∈ outer G u, (nbr G (outer G u) x).card) := by
  rw [← active_sum G, sum_partition G u, layer_degree_sum G u 0,
    layer_degree_sum G u 1, layer_degree_sum G u 2, layer_zero G hu,
    sum_singleton, ← crossing_zero G hu]
  have h := sum_congr rfl (fun x hx => (outer_degree G (u := u) (x := x) hx).symm)
  rw [sum_add_distrib, outer_crossing G u] at h
  rw [h]
  norm_num
  omega

omit [DecidableEq V] in
private lemma active_card (reg : ∀ x ∈ active G, G.degree x = 4) :
    G.edgeFinset.card = 2*(active G).card := by
  have h := active_sum G
  rw [sum_congr rfl reg] at h
  simp at h
  omega

-- The coefficients follow by propagating the losses in path counts to depth four.
private lemma local_budget (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) {u : V} (hu : u ∈ active G) :
    2*G.edgeFinset.card + 26*within G u 1 + 8*within G u 2 + 2*within G u 3
      + 27*parentExcess G u 0 + 9*parentExcess G u 1 + 3*parentExcess G u 2 ≤ 428 := by
  have h₁ := path_loss G reg u 0
  have h₂ := path_loss G reg u 1
  have h₃ := path_loss G reg u 2
  have hC₀ := crossing_zero G hu
  have hC₁ := crossing_le G u 1
  have hC₂ := crossing_le G u 2
  have hW := pathTotal_one G hu
  have hdeg := reg u hu
  have hout := outer_area G hf reg hu
  rw [outer_crossing G u] at hout
  have ht := total_edges G hu
  norm_num at h₁ h₂ h₃ hC₁ hC₂
  omega

private lemma small_layers (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) (hm : 212 ≤ G.edgeFinset.card)
    {u : V} (hu : u ∈ active G) :
    within G u 1 = 0 ∧ within G u 2 = 0 ∧ within G u 3 ≤ 2 ∧
    ∀ i < 3, ∀ x ∈ layer G u (i+1), (nbr G (layer G u i) x).card = 1 := by
  have h := local_budget G hf reg hu
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro i hi x hx
  let p := (nbr G (layer G u i) x).card
  have hle : p ≤ paths G u (i+1) x := parents_le_paths G u x i
  obtain ⟨y, hy⟩ := parent G hx
  have hp : 1 ≤ p := card_pos.mpr ⟨y,hy⟩
  by_contra! hn
  have ht : 2 ≤ paths G u (i+1) x * (p-1) := calc
    2 = 2*1 := by decide
    _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
  have he : 2 ≤ parentExcess G u i :=
    ht.trans (single_le_sum (f := fun z => paths G u (i+1) z * ((nbr G (layer G u i) z).card - 1)) (fun _ _ => Nat.zero_le _) hx)
  interval_cases i <;> omega

omit [DecidableEq V] in
private lemma crossing_eq_card {u : V} {i : ℕ}
    (unique : ∀ x ∈ layer G u (i+1), (nbr G (layer G u i) x).card = 1) :
    crossing G u i = (layer G u (i+1)).card := by
  unfold crossing
  simp [sum_congr rfl unique]

private lemma inner_counts (reg : ∀ x ∈ active G, G.degree x = 4) {u : V}
    (hu : u ∈ active G) (h₁ : within G u 1 = 0) (h₂ : within G u 2 = 0)
    (unique : ∀ i < 3, ∀ x ∈ layer G u (i+1), (nbr G (layer G u i) x).card = 1) :
    crossing G u 0 = 4 ∧ crossing G u 1 = 12 ∧ crossing G u 2 = 36 ∧
    crossing G u 3 + within G u 3 = 108 ∧ (active G).card = 53 + (outer G u).card := by
  have hc₀ := crossing_eq_card G (unique 0 (by decide))
  have hc₁ := crossing_eq_card G (unique 1 (by decide))
  have hc₂ := crossing_eq_card G (unique 2 (by decide))
  have hv₀ := (crossing_zero G hu).trans (reg u hu)
  have hd (i : ℕ) : 4*(layer G u (i+1)).card =
      crossing G u i + within G u (i+1) + crossing G u (i+1) := by
    rw [← layer_degree_sum G u i]
    simp [sum_congr rfl (fun x hx => reg x ((mem_layer G).mp hx).1), Nat.mul_comm]
  have ha := sum_partition G u (fun _ => 1)
  simp only [sum_const, Nat.nsmul_eq_mul, mul_one, layer_zero G hu, card_singleton] at ha
  have hd₀ := hd 0
  have hd₁ := hd 1
  have hd₂ := hd 2
  norm_num at hd₀ hd₁ hd₂ hc₀ hc₁ hc₂
  exact ⟨hv₀, by omega, by omega, by omega, by omega⟩

private lemma within_ne_one (u : V) (i : ℕ) : within G u i ≠ 1 := by
  intro he
  have hp : ∃ x ∈ layer G u i, (nbr G (layer G u i) x).card ≠ 0 := by
    by_contra! h
    simp [within, sum_congr rfl h] at he
  obtain ⟨x,hx,h⟩ := hp
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hy',hxy⟩ := (mem_nbr G).mp hy
  have hx' : x ∈ nbr G (layer G u i) y := (mem_nbr G).mpr ⟨hx,hxy.symm⟩
  have ht := add_sum_erase (layer G u i) (fun z => (nbr G (layer G u i) z).card) hx
  have hyt := single_le_sum (f := fun z => (nbr G (layer G u i) z).card)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hxy.ne.symm,hy'⟩)
  have := card_pos.mpr ⟨x,hx'⟩
  change (∑ z ∈ layer G u i, _) = 1 at he
  omega

private def aCount (u x : V) : ℕ := (nbr G (layer G u 3) x).card
private def bCount (u x : V) : ℕ := (nbr G (outer G u) x).card

omit [DecidableEq V] in
private lemma paths_unique
    (unique : ∀ i < 3, ∀ x ∈ layer G u (i+1), (nbr G (layer G u i) x).card = 1)
    {i : ℕ} (hi : i ≤ 3) {x : V} (hx : x ∈ layer G u i) :
    paths G u i x = 1 := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    simp only [paths]
    rw [sum_congr rfl (fun y hy => ih (by omega) ((mem_nbr G).mp hy).1)]
    simpa using unique i (by omega) x hx

private lemma aCount_eq_outerPaths {u x : V}
    (unique : ∀ i < 3, ∀ z ∈ layer G u (i+1), (nbr G (layer G u i) z).card = 1)
    (hx : x ∈ outer G u) :
    aCount G u x = outerPaths G u x := by
  by_cases h : x ∈ layer G u 4
  · rw [outerPaths, ite_eq_left h]
    change _ = ∑ y ∈ nbr G (layer G u 3) x, paths G u 3 y
    rw [sum_congr rfl (fun y hy => paths_unique G unique (by decide) ((mem_nbr G).mp hy).1)]
    simp [aCount]
  · have hle := outerPaths_parent G hx
    simp only [outerPaths, ite_eq_right h] at hle ⊢
    exact Nat.eq_zero_of_le_zero hle

private lemma branch_layer {u v x : V} {i : ℕ} (hv : v ∈ layer G u 1)
    (hx : x ∈ layer G u (i+1)) (hb : 0 < branch G u v i x) :
    x ∈ layer G v i := by
  induction i generalizing x with
  | zero =>
    by_cases h : x = v
    · subst x
      exact (mem_layer G).mpr ⟨((mem_layer G).mp hv).1, edist_self⟩
    · simp [branch, h] at hb
  | succ i ih =>
    have hex : ∃ y ∈ nbr G (layer G u (i+1)) x, 0 < branch G u v i y := by
      by_contra! h
      have he := sum_eq_zero (s := nbr G (layer G u (i+1)) x)
        (f := branch G u v i) (fun y hy => Nat.eq_zero_of_le_zero (h y hy))
      simp [branch, he] at hb
    obtain ⟨y, hy, hp⟩ := hex
    obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
    obtain ⟨j,hj,hj₁,_⟩ := adj_layer_bounds G (ih hy hp) hxy.symm
    have ht := SimpleGraph.edist_triangle (G := G) (u := u) (v := v) (w := x)
    rw [((mem_layer G).mp hx).2, ((mem_layer G).mp hv).2, ((mem_layer G).mp hj).2,
      ← Nat.cast_add, ENat.natCast_le_natCast] at ht
    have : j = i+1 := by omega
    exact this ▸ hj

private lemma branch_le_one {u v x : V}
    (unique : ∀ r ∈ active G, ∀ i < 3, ∀ z ∈ layer G r (i+1),
      (nbr G (layer G r i) z).card = 1)
    {i : ℕ} (hi : i ≤ 3) (hv : v ∈ layer G u 1) (hx : x ∈ layer G u (i+1)) :
    branch G u v i x ≤ 1 := by
  induction i generalizing x with
  | zero => simp [branch]; split <;> omega
  | succ i ih =>
    by_cases hp : 0 < branch G u v (i+1) x
    · have hxl := branch_layer G hv hx hp
      have hone := unique v ((mem_layer G).mp hv).1 i (by omega) x hxl
      calc
        branch G u v (i+1) x = ∑ y ∈ (nbr G (layer G u (i+1)) x).filter
            (fun y => 0 < branch G u v i y), branch G u v i y := by
          simp only [branch, sum_filter]
          apply sum_congr rfl
          intro y _
          split <;> omega
        _ ≤ ((nbr G (layer G u (i+1)) x).filter
            (fun y => 0 < branch G u v i y)).card := by
          rw [card_eq_sum_ones]
          exact sum_le_sum (fun y hy => ih (by omega) ((mem_nbr G).mp (mem_filter.mp hy).1).1)
        _ ≤ 1 := by
          refine (card_le_card ?_).trans_eq hone
          intro y hy
          obtain ⟨hy,hp⟩ := mem_filter.mp hy
          obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
          exact (mem_nbr G).mpr ⟨branch_layer G hv hy hp,hxy⟩
    · omega

private lemma directions_eq_aCount {u x : V} (hu : u ∈ active G)
    (unique : ∀ r ∈ active G, ∀ i < 3, ∀ z ∈ layer G r (i+1),
      (nbr G (layer G r i) z).card = 1) (hx : x ∈ outer G u) :
    (directions G u x).card = aCount G u x := by
  rw [aCount_eq_outerPaths G (unique u hu) hx]
  by_cases h : x ∈ layer G u 4
  · rw [outerPaths, ite_eq_left h, ← branch_sum G hu (i := 3) h]
    simp only [directions, h, and_true, card_eq_sum_ones, sum_filter]
    exact sum_congr rfl (fun v hv => by have := branch_le_one G unique (by decide) hv h; split <;> omega)
  · simp [directions, outerPaths, h]

private lemma direction_disjoint (noWithin : ∀ v ∈ active G, within G v 3 = 0)
    {u x y : V} (hxy : G.Adj x y) :
    Disjoint (directions G u x) (directions G u y) := by
  apply Finset.disjoint_left.mpr
  intro v hx hy
  obtain ⟨hv, hbx, hxl⟩ := mem_filter.mp hx
  obtain ⟨_, hby, hyl⟩ := mem_filter.mp hy
  have hx' := branch_layer G hv hxl hbx
  have hy' := branch_layer G hv hyl hby
  have h := sum_eq_zero_iff.mp (noWithin v ((mem_layer G).mp hv).1) x hx'
  have hp := card_pos.mpr ⟨y, (mem_nbr G).mpr ⟨hy', hxy⟩⟩
  omega

omit [Fintype V] [DecidableEq V] in
private lemma sum_double_cover (U : Finset V) (a : V → ℕ) :
    (∑ x ∈ U, ∑ y ∈ nbr G U x, (a x + a y)) =
      2 * (∑ x ∈ U, a x * (nbr G U x).card) := by
  simp only [sum_add_distrib]
  rw [weighted_swap G]
  simp only [sum_const, Nat.nsmul_eq_mul, two_mul]
  simp [Nat.mul_comm]

private lemma outer_stats (reg : ∀ x ∈ active G, G.degree x = 4) {u : V}
    (hu : u ∈ active G) (h₁ : within G u 1 = 0) (h₂ : within G u 2 = 0)
    (unique : ∀ i < 3, ∀ x ∈ layer G u (i+1), (nbr G (layer G u i) x).card = 1) :
    (active G).card = 53 + (outer G u).card ∧
    (∑ x ∈ outer G u, aCount G u x) + within G u 3 = 108 ∧
    2*G.edgeFinset.card + within G u 3 =
      320 + ∑ x ∈ outer G u, bCount G u x := by
  obtain ⟨hc₀,hc₁,hc₂,hc₃,hN⟩ := inner_counts G reg hu h₁ h₂ unique
  have h := total_edges G hu
  have hcross := outer_crossing G u
  change (∑ x ∈ outer G u, aCount G u x) = _ at hcross
  change _ = _ + _ + (∑ x ∈ outer G u, bCount G u x) at h
  exact ⟨hN,by omega,by omega⟩

private lemma outer_ab (reg : ∀ x ∈ active G, G.degree x = 4)
    {u x : V} (hx : x ∈ outer G u) : aCount G u x + bCount G u x = 4 :=
  (outer_degree G hx).trans (reg x ((mem_outer G).mp hx).1)

private lemma outer_counts_cover (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) {u x y : V} (hu : u ∈ active G)
    (unique : ∀ r ∈ active G, ∀ i < 3, ∀ z ∈ layer G r (i+1),
      (nbr G (layer G r i) z).card = 1)
    (hx : x ∈ outer G u) (hy : y ∈ outer G u) (hxy : G.Adj x y) :
    4 ≤ aCount G u x + aCount G u y := by
  have h := (card_le_card (outer_cover G hf hx hy hxy)).trans (card_union_le _ _)
  rw [layer_one, card_neighborFinset_eq_degree, reg u hu, directions_eq_aCount G hu unique hx,
    directions_eq_aCount G hu unique hy] at h
  exact h

private lemma outer_product_eq_four {a b : ℕ} (h : a+b = 4) : a*b ≤ 4 ∧ (a*b = 4 → a = 2) := by
  have ha : a ≤ 4 := by omega
  interval_cases a <;> simp_all <;> omega

private lemma outer_equality (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) {u : V} (hu : u ∈ active G)
    (unique : ∀ r ∈ active G, ∀ i < 3, ∀ z ∈ layer G r (i+1),
      (nbr G (layer G r i) z).card = 1)
    (hL : ∑ x ∈ outer G u, bCount G u x = 2*(outer G u).card) :
    ∀ x ∈ outer G u, aCount G u x = 2 := by
  let U := outer G u
  let a := aCount G u
  let b := bCount G u
  have hprod (x) (hx : x ∈ U) := outer_product_eq_four (outer_ab G reg hx)
  have hsum : 4*(∑ x ∈ U, b x) ≤ 2*(∑ x ∈ U, a x * b x) := by
    calc
      _ = ∑ x ∈ U, ∑ _y ∈ nbr G U x, 4 := by rw [mul_sum]; simp [b,bCount,U,Nat.mul_comm 4]
      _ ≤ ∑ x ∈ U, ∑ y ∈ nbr G U x, (a x + a y) := by
        exact sum_le_sum (fun x hx => sum_le_sum (fun y hy => outer_counts_cover
          G hf reg hu unique hx ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy).2))
      _ = _ := sum_double_cover G U a
  have hz : (∑ x ∈ U, (4-a x*b x)) = 0 := by
    have he : (∑ x ∈ U, (4-a x*b x)) + (∑ x ∈ U, a x*b x) = 4*U.card := by
      rw [← sum_add_distrib]
      rw [sum_congr rfl (fun x hx => Nat.sub_add_cancel (hprod x hx).1)]
      simp [Nat.mul_comm]
    change (∑ x ∈ U, b x) = 2*U.card at hL
    omega
  intro x hx
  exact (hprod x hx).2 (by
    have hh := sum_eq_zero_iff.mp hz x hx
    change 4 - aCount G u x * bCount G u x = 0 at hh
    have := (hprod x hx).1
    omega)

private lemma outer_card_even (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) {u : V} (hu : u ∈ active G)
    (unique : ∀ r ∈ active G, ∀ i < 3, ∀ z ∈ layer G r (i+1),
      (nbr G (layer G r i) z).card = 1)
    (ha : ∀ x ∈ outer G u, aCount G u x = 2) :
    2 ∣ (outer G u).card := by
  let U := outer G u
  have hc : (layer G u 1).card = 4 := by rw [layer_one, card_neighborFinset_eq_degree, reg u hu]
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (layer G u 1).card by omega)
  let S := U.filter (fun x => v ∈ directions G u x)
  let T := U.filter (fun x => v ∉ directions G u x)
  have opposite {x y : V} (hx : x ∈ U) (hy : y ∈ U) (hxy : G.Adj x y) :
      v ∈ directions G u x ↔ v ∉ directions G u y := by
    have h := card_le_card (outer_cover G hf hx hy hxy)
    rw [hc] at h
    have hcard := card_union_add_card_inter (directions G u x) (directions G u y)
    rw [directions_eq_aCount G hu unique hx, directions_eq_aCount G hu unique hy, ha x hx, ha y hy] at hcard
    have hempty : (directions G u x ∩ directions G u y).card = 0 := by omega
    have hv' := mem_union.mp (outer_cover G hf hx hy hxy hv)
    constructor
    · intro h₁ h₂
      have := card_pos.mpr ⟨v, mem_inter.mpr ⟨h₁,h₂⟩⟩
      omega
    · tauto
  have hST (x) (hx : x ∈ S) : nbr G T x = nbr G U x := by
    ext y
    simp only [T, mem_nbr, mem_filter]
    exact ⟨fun ⟨⟨hy,_⟩,hxy⟩ => ⟨hy,hxy⟩, fun ⟨hy,hxy⟩ =>
      ⟨⟨hy,(opposite (mem_filter.mp hx).1 hy hxy).mp (mem_filter.mp hx).2⟩,hxy⟩⟩
  have hTS (x) (hx : x ∈ T) : nbr G S x = nbr G U x := by
    ext y
    simp only [S, mem_nbr, mem_filter]
    exact ⟨fun ⟨⟨hy,_⟩,hxy⟩ => ⟨hy,hxy⟩, fun ⟨hy,hxy⟩ =>
      ⟨⟨hy,(opposite hy (mem_filter.mp hx).1 hxy.symm).mpr (mem_filter.mp hx).2⟩,hxy⟩⟩
  have hb (x) (hx : x ∈ U) : bCount G u x = 2 := by
    have := outer_ab G reg hx
    have := ha x hx
    omega
  have he := cross_swap G S T
  rw [sum_congr rfl (fun x hx => (congrArg card (hST x hx)).trans (hb x (mem_filter.mp hx).1)),
    sum_congr rfl (fun x hx => (congrArg card (hTS x hx)).trans (hb x (mem_filter.mp hx).1))] at he
  simp at he
  have hcard : S.card + T.card = U.card := card_filter_add_card_filter_not _
  change 2 ∣ U.card
  omega

private lemma noWithin_large (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) (hm : 212 ≤ G.edgeFinset.card) :
    ∀ u ∈ active G, within G u 3 = 0 := by
  intro u hu
  have hmu := active_card G reg
  have hbudget := local_budget G hf reg hu
  obtain ⟨h₁,h₂,h₃,hp⟩ := small_layers G hf reg hm hu
  have hn := within_ne_one G u 3
  by_contra h
  have he : within G u 3 = 2 := by omega
  have hm' : G.edgeFinset.card = 212 := by omega
  have unique := fun (r : V) (hr : r ∈ active G) => (small_layers G hf reg hm hr).2.2.2
  obtain ⟨hN,hP,hL⟩ := outer_stats G reg hu h₁ h₂ hp
  have hU : (outer G u).card = 53 := by omega
  have ha := outer_equality G hf reg hu unique (by omega : (∑ x ∈ outer G u, bCount G u x) = 2*(outer G u).card)
  have hpar := outer_card_even G hf reg hu unique ha
  rw [hU] at hpar
  omega

omit [DecidableEq V] in
private lemma parent_ident {u x y z : V} {i : ℕ}
    (hcard : (nbr G (layer G u i) x).card = 1)
    (hy : y ∈ layer G u i) (hz : z ∈ layer G u i)
    (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z := by
  obtain ⟨a,ha⟩ := card_eq_one.mp hcard
  have hy' : y ∈ nbr G (layer G u i) x := (mem_nbr G).mpr ⟨hy,hxy⟩
  have hz' : z ∈ nbr G (layer G u i) x := (mem_nbr G).mpr ⟨hz,hxz⟩
  rw [ha, mem_singleton] at hy' hz'
  exact hy'.trans hz'.symm

private lemma next_layer {u a b c : V} {i : ℕ}
    (ha : a ∈ layer G u i) (hb : b ∈ layer G u (i+1))
    (hab : G.Adj a b) (hbc : G.Adj b c) (hne : a ≠ c)
    (hp : (nbr G (layer G u i) b).card = 1) (hw : within G u (i+1) = 0) :
    c ∈ layer G u (i+2) := by
  obtain ⟨j,hj,h₁,h₂⟩ := adj_layer_bounds G hb hbc
  have : j = i ∨ j = i+1 ∨ j = i+2 := by omega
  rcases this with rfl | rfl | rfl
  · exact (hne (parent_ident G hp ha hj hab.symm hbc)).elim
  · have hz := sum_eq_zero_iff.mp hw b hb
    have hpos := card_pos.mpr ⟨c, (mem_nbr G).mpr ⟨hj,hbc⟩⟩
    omega
  · exact hj

private lemma four_steps {u a b c d : V}
    (unique : ∀ i < 3, ∀ x ∈ layer G u (i+1), (nbr G (layer G u i) x).card = 1)
    (within0 : ∀ i, 1 ≤ i → i ≤ 3 → within G u i = 0)
    (h₀ : G.Adj u a) (h₁ : G.Adj a b) (h₂ : G.Adj b c) (h₃ : G.Adj c d)
    (hub : u ≠ b) (hac : a ≠ c) (hbd : b ≠ d) :
    a ∈ layer G u 1 ∧ b ∈ layer G u 2 ∧ c ∈ layer G u 3 ∧ d ∈ layer G u 4 := by
  have hu : u ∈ layer G u 0 := (mem_layer G).mpr ⟨adj_active G h₀, edist_self⟩
  have ha : a ∈ layer G u 1 := by rw [layer_one]; simpa using h₀
  have hb := next_layer G hu ha h₀ h₁ hub (unique 0 (by decide) a ha) (within0 1 (by decide) (by decide))
  have hc := next_layer G ha hb h₁ h₂ hac (unique 1 (by decide) b hb) (within0 2 (by decide) (by decide))
  have hd := next_layer G hb hc h₂ h₃ hbd (unique 2 (by decide) c hc) (within0 3 (by decide) (by decide))
  exact ⟨ha,hb,hc,hd⟩

private lemma three_steps {u a b c : V}
    (unique : ∀ i < 3, ∀ x ∈ layer G u (i+1), (nbr G (layer G u i) x).card = 1)
    (within0 : ∀ i, 1 ≤ i → i ≤ 3 → within G u i = 0)
    (h₀ : G.Adj u a) (h₁ : G.Adj a b) (h₂ : G.Adj b c)
    (hub : u ≠ b) (hac : a ≠ c) :
    b ∈ layer G u 2 ∧ c ∈ layer G u 3 := by
  have hu : u ∈ layer G u 0 := (mem_layer G).mpr ⟨adj_active G h₀, edist_self⟩
  have ha : a ∈ layer G u 1 := by rw [layer_one]; simpa using h₀
  have hb := next_layer G hu ha h₀ h₁ hub (unique 0 (by decide) a ha) (within0 1 (by decide) (by decide))
  have hc := next_layer G ha hb h₁ h₂ hac (unique 1 (by decide) b hb) (within0 2 (by decide) (by decide))
  exact ⟨hb,hc⟩

omit [DecidableEq V] in
private lemma layer4_outer {u x : V} (hx : x ∈ layer G u 4) : x ∈ outer G u :=
  (mem_outer G).mpr ⟨((mem_layer G).mp hx).1, by rw [((mem_layer G).mp hx).2]; rfl⟩

omit [DecidableEq V] in
private lemma outer_four {u x y : V} (hx : x ∈ outer G u) (hy : y ∈ layer G u 3)
    (hxy : G.Adj x y) : x ∈ layer G u 4 := by
  obtain ⟨z,hz,h₁,_⟩ := adj_layer_bounds G hy hxy.symm
  have h := ((mem_outer G).mp hx).2
  rw [((mem_layer G).mp hz).2] at h
  have h₂ : 4 ≤ z := ENat.natCast_le_natCast.mp h
  have he : z = 4 := by omega
  exact he ▸ hz

-- Each outer edge has endpoints whose direction sets partition the first layer.
-- Summing their contributions gives the number of ordered parent pairs.
private lemma pair_sum (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) {u : V} (hu : u ∈ active G)
    (unique : ∀ r ∈ active G, ∀ i < 3, ∀ z ∈ layer G r (i+1),
      (nbr G (layer G r i) z).card = 1)
    (noWithin : ∀ r ∈ active G, within G r 3 = 0) :
    (∑ x ∈ outer G u, aCount G u x * (aCount G u x - 1)) +
      2*(∑ x ∈ outer G u, bCount G u x) =
      3*(∑ x ∈ outer G u, aCount G u x) := by
  let U := outer G u
  let a := aCount G u
  let b := bCount G u
  have hfour : (layer G u 1).card = 4 := by rw [layer_one, card_neighborFinset_eq_degree, reg u hu]
  have he (x y) (hx : x ∈ U) (hy : y ∈ nbr G U x) : a x+a y = 4 := by
    obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
    have hunion : directions G u x ∪ directions G u y = layer G u 1 :=
      Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _)) (outer_cover G hf hx hy hxy)
    have hc := card_union_of_disjoint (direction_disjoint G noWithin (u := u) hxy)
    rw [hunion, hfour, directions_eq_aCount G hu unique hx, directions_eq_aCount G hu unique hy] at hc
    exact hc.symm
  have hs : (∑ x ∈ U, a x*b x) = 2*(∑ x ∈ U, b x) := by
    have h := sum_double_cover G U a
    have hr : (∑ x ∈ U, ∑ y ∈ nbr G U x, (a x + a y)) = 4*(∑ x ∈ U, b x) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      rw [sum_congr rfl (fun y hy => he x y hx hy)]
      simp [b,bCount,U,Nat.mul_comm]
    rw [hr] at h
    change 4*(∑ x ∈ U, b x) = 2*(∑ x ∈ U, a x*b x) at h
    omega
  change (∑ x ∈ U, a x * (a x - 1)) + 2*(∑ x ∈ U, b x) = 3*(∑ x ∈ U, a x)
  rw [← hs, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro x hx
  have h₁ : a x+b x = 4 := outer_ab G reg hx
  have h₂ : a x ≤ 4 := by omega
  interval_cases a x <;> simp_all <;> omega

/-! ## Counting eight-cycles with a specified root and orientation -/

private abbrev RootPairs :=
  Σ u : (active G), Σ x : (outer G u.1), ↥(nbr G (layer G u.1 3) x.1).offDiag

omit [DecidableEq V] in
private lemma card_rootPairs :
    Fintype.card (RootPairs G) =
      ∑ u ∈ active G, ∑ x ∈ outer G u, aCount G u x * (aCount G u x - 1) := by
  simp only [RootPairs, Fintype.card_sigma, Fintype.card_coe, offDiag_card, ← Nat.mul_sub_one, aCount]
  let f := fun u x => (nbr G (layer G u 3) x).card * ((nbr G (layer G u 3) x).card - 1)
  calc
    _ = ∑ u : active G, ∑ x ∈ outer G u.1, f u.1 x :=
      sum_congr rfl (fun u _ => (sum_subtype (outer G u.1) (fun _ => Iff.rfl) (f u.1)).symm)
    _ = _ := (sum_subtype (active G) (fun _ => Iff.rfl) (fun u => ∑ x ∈ outer G u, f u x)).symm

private abbrev IndexedCycle (n : ℕ) :=
  {c : ZMod n → V // Function.Injective c ∧ ∀ i, G.Adj (c i) (c (i+1))}

variable {n : ℕ} [NeZero n]

private noncomputable instance indexedCycleFintype : Fintype (IndexedCycle G n) := Fintype.ofFinite _

private def indexedCycleIndex (t : ZMod n × Bool) (i : ZMod n) : ZMod n :=
  t.1 + (if t.2 then -i else i)

private def indexedCycleReindex (c : IndexedCycle G n) (t : ZMod n × Bool) : IndexedCycle G n := by
  refine ⟨fun i => c.1 (indexedCycleIndex t i), ?_, ?_⟩
  · intro i j hij
    have he := c.2.1 hij
    obtain ⟨a, b⟩ := t
    cases b <;> simpa [indexedCycleIndex] using he
  · intro i
    obtain ⟨a,b⟩ := t
    cases b
    · simpa [indexedCycleIndex, add_assoc] using c.2.2 (a+i)
    · have h : a + -(i+1) + 1 = a + -i := by abel
      change G.Adj (c.1 (a + -i)) (c.1 (a + -(i+1)))
      rw [← h]
      exact (c.2.2 _).symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [NeZero n] in
private lemma indexedCycleReindex_injective (hne : (1 : ZMod n) ≠ -1) (c : IndexedCycle G n) :
    Function.Injective (indexedCycleReindex G c) := by
  rintro ⟨a,b⟩ ⟨d,e⟩ h
  have he (i : ZMod n) : indexedCycleIndex (a,b) i = indexedCycleIndex (d,e) i :=
    c.2.1 (congrArg (fun z : IndexedCycle G n => z.1 i) h)
  have ha : a = d := by simpa [indexedCycleIndex] using he 0
  subst d
  have hb := add_left_cancel (he 1)
  cases b <;> cases e <;> simp only [Bool.false_eq_true, ite_false,
    ite_true] at hb ⊢
  all_goals exact hne (by first | exact hb | exact hb.symm) |>.elim

-- The initial vertex and direction uniquely index each orbit.
private def indexedCycleOrbit (c : IndexedCycle G n) : Finset (IndexedCycle G n) :=
  open Classical in univ.image (indexedCycleReindex G c)

omit [Fintype V] [DecidableRel G.Adj] in
private lemma indexedCycleOrbit_card (hne : (1 : ZMod n) ≠ -1) (c : IndexedCycle G n) :
    (indexedCycleOrbit G c).card = n * 2 := by
  classical
  rw [indexedCycleOrbit, card_image_of_injective _ (indexedCycleReindex_injective G hne c),
    card_univ, Fintype.card_prod, ZMod.card]
  simp

omit [Fintype V] [DecidableRel G.Adj] in
private lemma indexedCycleOrbit_reindex (c : IndexedCycle G n) (t : ZMod n × Bool) :
    indexedCycleOrbit G (indexedCycleReindex G c t) = indexedCycleOrbit G c := by
  classical
  have compose (p q : ZMod n × Bool) :
      indexedCycleReindex G (indexedCycleReindex G c p) q =
        indexedCycleReindex G c (indexedCycleIndex p q.1, Bool.xor p.2 q.2) := by
    apply Subtype.ext
    funext i
    change c.1 (indexedCycleIndex p (indexedCycleIndex q i)) =
      c.1 (indexedCycleIndex (indexedCycleIndex p q.1, Bool.xor p.2 q.2) i)
    obtain ⟨a,b⟩ := p
    obtain ⟨d,e⟩ := q
    cases b <;> cases e <;> simp [indexedCycleIndex, Bool.xor] <;> abel_nf
  apply Finset.Subset.antisymm
  · intro d hd
    obtain ⟨q,_,rfl⟩ := mem_image.mp hd
    rw [compose]
    exact mem_image_of_mem _ (mem_univ _)
  · intro d hd
    obtain ⟨q,_,rfl⟩ := mem_image.mp hd
    let r : ZMod n × Bool := (if t.2 then t.1 - q.1 else q.1 - t.1, Bool.xor t.2 q.2)
    have hr : (indexedCycleIndex t r.1, Bool.xor t.2 r.2) = q := by
      obtain ⟨a,b⟩ := t
      obtain ⟨d,e⟩ := q
      cases b <;> cases e <;> simp [r, indexedCycleIndex, Bool.xor]
    exact mem_image.mpr ⟨r, mem_univ _, by rw [compose, hr]⟩

omit [Fintype V] [DecidableRel G.Adj] in
private lemma indexedCycle_mem_own_orbit (c : IndexedCycle G n) : c ∈ indexedCycleOrbit G c := by
  classical
  refine mem_image.mpr ⟨(0,false), mem_univ _, ?_⟩
  apply Subtype.ext
  funext i
  change c.1 (indexedCycleIndex (0,false) i) = c.1 i
  simp [indexedCycleIndex]

omit [DecidableRel G.Adj] in
private lemma card_indexedCycles_dvd (hne : (1 : ZMod n) ≠ -1) : n * 2 ∣ Fintype.card (IndexedCycle G n) := by
  classical
  let T := (univ : Finset (IndexedCycle G n)).image (indexedCycleOrbit G)
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (IndexedCycle G n))) (t := T)
    (f := indexedCycleOrbit G) (fun x _ => mem_image_of_mem _ (mem_univ x))
  have hh (S : Finset (IndexedCycle G n)) (hS : S ∈ T) :
      ((univ : Finset (IndexedCycle G n)).filter (fun c => indexedCycleOrbit G c = S)).card = n * 2 := by
    obtain ⟨c,_,rfl⟩ := mem_image.mp hS
    rw [← indexedCycleOrbit_card G hne c]
    congr 1
    ext d
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hd
      rw [← hd]
      exact indexedCycle_mem_own_orbit G d
    · intro hd
      obtain ⟨q,_,rfl⟩ := mem_image.mp hd
      exact indexedCycleOrbit_reindex G c q
  rw [card_univ, sum_congr rfl hh] at h
  simp at h
  exact ⟨T.card, h.trans (Nat.mul_comm _ _)⟩

private abbrev Cycle8 := IndexedCycle G 8

omit [DecidableRel G.Adj] in
private lemma card_cycles_dvd : 16 ∣ Fintype.card (Cycle8 G) :=
  card_indexedCycles_dvd G (by decide : (1 : ZMod 8) ≠ -1)

omit [DecidableRel G.Adj] in
private lemma card_nine_cycles_dvd : 18 ∣ Fintype.card (IndexedCycle G 9) :=
  card_indexedCycles_dvd G (by decide : (1 : ZMod 9) ≠ -1)

private structure ShortLayers : Prop where
  unique : ∀ r ∈ active G, ∀ i < 3, ∀ x ∈ layer G r (i+1),
    (nbr G (layer G r i) x).card = 1
  independent : ∀ r ∈ active G, ∀ i, 1 ≤ i → i ≤ 3 → within G r i = 0

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma cycle_ne (c : Cycle8 G) {i j : ZMod 8} (h : i ≠ j) : c.1 i ≠ c.1 j :=
  c.2.1.ne h

private lemma cycle_layers (tree : ShortLayers G) (c : Cycle8 G) :
    c.1 1 ∈ layer G (c.1 0) 1 ∧ c.1 2 ∈ layer G (c.1 0) 2 ∧
    c.1 3 ∈ layer G (c.1 0) 3 ∧ c.1 4 ∈ layer G (c.1 0) 4 ∧
    c.1 5 ∈ layer G (c.1 0) 3 ∧ c.1 6 ∈ layer G (c.1 0) 2 ∧
    c.1 7 ∈ layer G (c.1 0) 1 := by
  have h0 := adj_active G (c.2.2 0)
  have ⟨h1,h2,h3,h4⟩ := four_steps G (tree.unique _ h0) (tree.independent _ h0)
    (c.2.2 0) (c.2.2 1) (c.2.2 2) (c.2.2 3)
    (cycle_ne G c (by decide : (0 : ZMod 8) ≠ 2)) (cycle_ne G c (by decide : (1 : ZMod 8) ≠ 3))
    (cycle_ne G c (by decide : (2 : ZMod 8) ≠ 4))
  have ⟨h7,h6,h5,_⟩ := four_steps G (tree.unique _ h0) (tree.independent _ h0)
    (c.2.2 7).symm (c.2.2 6).symm (c.2.2 5).symm (c.2.2 4).symm
    (cycle_ne G c (by decide : (0 : ZMod 8) ≠ 6)) (cycle_ne G c (by decide : (7 : ZMod 8) ≠ 5))
    (cycle_ne G c (by decide : (6 : ZMod 8) ≠ 4))
  exact ⟨h1,h2,h3,h4,h5,h6,h7⟩

private def cycleToPair (tree : ShortLayers G) (c : Cycle8 G) : RootPairs G := by
  obtain ⟨_,_,h3,h4,h5,_,_⟩ := cycle_layers G tree c
  exact ⟨⟨c.1 0, adj_active G (c.2.2 0)⟩, ⟨c.1 4, layer4_outer G h4⟩,
    ⟨(c.1 3,c.1 5), mem_offDiag.mpr
      ⟨(mem_nbr G).mpr ⟨h3,(c.2.2 3).symm⟩, (mem_nbr G).mpr ⟨h5,c.2.2 4⟩,
        cycle_ne G c (by decide : (3 : ZMod 8) ≠ 5)⟩⟩⟩

private lemma cycleToPair_injective (tree : ShortLayers G) :
    Function.Injective (cycleToPair G tree) := by
  intro c d h
  have h0 := congrArg (fun p : RootPairs G => p.1.1) h
  have h4 := congrArg (fun p : RootPairs G => p.2.1.1) h
  have h3 := congrArg (fun p : RootPairs G => p.2.2.1.1) h
  have h5 := congrArg (fun p : RootPairs G => p.2.2.1.2) h
  change c.1 0 = d.1 0 at h0
  change c.1 4 = d.1 4 at h4
  change c.1 3 = d.1 3 at h3
  change c.1 5 = d.1 5 at h5
  obtain ⟨hc1,hc2,hc3,_,hc5,hc6,hc7⟩ := cycle_layers G tree c
  obtain ⟨hd1,hd2,_,_,_,hd6,hd7⟩ := cycle_layers G tree d
  rw [← h0] at hd1 hd2 hd6 hd7
  have hu := adj_active G (c.2.2 0)
  have h2 : c.1 2 = d.1 2 := parent_ident G (tree.unique _ hu 2 (by decide) _ hc3) hc2 hd2
    (c.2.2 2).symm (h3 ▸ (d.2.2 2).symm)
  have h1 : c.1 1 = d.1 1 := parent_ident G (tree.unique _ hu 1 (by decide) _ hc2) hc1 hd1
    (c.2.2 1).symm (h2 ▸ (d.2.2 1).symm)
  have h6 : c.1 6 = d.1 6 := parent_ident G (tree.unique _ hu 2 (by decide) _ hc5) hc6 hd6
    (c.2.2 5) (h5 ▸ d.2.2 5)
  have h7 : c.1 7 = d.1 7 := parent_ident G (tree.unique _ hu 1 (by decide) _ hc6) hc7 hd7
    (c.2.2 6) (h6 ▸ d.2.2 6)
  apply Subtype.ext
  funext i
  fin_cases i <;> assumption

omit [DecidableEq V] in
private lemma layer_ne {u x y : V} {i j : ℕ} (h : i ≠ j)
    (hx : x ∈ layer G u i) (hy : y ∈ layer G u j) : x ≠ y := by
  intro he
  subst y
  exact Finset.disjoint_left.mp (layer_disjoint G u h) hx hy

private lemma cycleToPair_surjective (tree : ShortLayers G) :
    Function.Surjective (cycleToPair G tree) := by
  rintro ⟨⟨u,hu⟩,⟨x,hx⟩,⟨⟨c,d⟩,hp⟩⟩
  obtain ⟨hc,hd,hcd⟩ := mem_offDiag.mp hp
  obtain ⟨hc,hxc⟩ := (mem_nbr G).mp hc
  obtain ⟨hd,hxd⟩ := (mem_nbr G).mp hd
  have hx4 := outer_four G hx hc hxc
  obtain ⟨b, hb⟩ := parent G hc
  obtain ⟨e, he⟩ := parent G hd
  obtain ⟨hb,hcb⟩ := (mem_nbr G).mp hb
  obtain ⟨he,hde⟩ := (mem_nbr G).mp he
  obtain ⟨a, ha⟩ := parent G hb
  obtain ⟨f, hf⟩ := parent G he
  obtain ⟨ha,hba⟩ := (mem_nbr G).mp ha
  obtain ⟨hf,hef⟩ := (mem_nbr G).mp hf
  have hua : G.Adj u a := by rw [layer_one] at ha; simpa using ha
  have huf : G.Adj u f := by rw [layer_one] at hf; simpa using hf
  have haf : a ≠ f := by
    intro h
    subst f
    have hva := adj_active G hua.symm
    obtain ⟨hc₂,hx₃⟩ := three_steps G (tree.unique a hva) (tree.independent a hva)
      hba.symm hcb.symm hxc.symm (layer_ne G (by decide) ha hc) (layer_ne G (by decide) hb hx4)
    obtain ⟨hd₂,_⟩ := three_steps G (tree.unique a hva) (tree.independent a hva)
      hef.symm hde.symm hxd.symm (layer_ne G (by decide) ha hd) (layer_ne G (by decide) he hx4)
    exact hcd (parent_ident G (tree.unique a hva 2 (by decide) x hx₃) hc₂ hd₂ hxc hxd)
  have hbe : b ≠ e := by
    intro h
    rw [← h] at hef
    exact haf (parent_ident G (tree.unique u hu 1 (by decide) b hb) ha hf hba hef)
  let q : ZMod 8 → V := ![u,a,b,c,x,d,e,f]
  let depth : ZMod 8 → ℕ := ![0,1,2,3,4,3,2,1]
  have hlevel (i : ZMod 8) : q i ∈ layer G u (depth i) := by
    have h0 : u ∈ layer G u 0 := (mem_layer G).mpr ⟨hu,edist_self⟩
    fin_cases i <;> assumption
  have hinj : Function.Injective q := by
    intro i j hij
    have hdepth : depth i = depth j := by
      by_contra h
      exact layer_ne G h (hlevel i) (hlevel j) hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals try solve | exfalso; exact haf hij | exfalso; exact haf hij.symm
    all_goals try solve | exfalso; exact hbe hij | exfalso; exact hbe hij.symm
    all_goals try solve | exfalso; exact hcd hij | exfalso; exact hcd hij.symm
    all_goals exfalso; revert hdepth; decide
  have hadj (i : ZMod 8) : G.Adj (q i) (q (i+1)) := by
    have h₁ := hba.symm
    have h₂ := hcb.symm
    have h₃ := hxc.symm
    have h₇ := huf.symm
    fin_cases i <;> assumption
  refine ⟨⟨q,hinj,hadj⟩, ?_⟩
  rfl

private lemma rootPairs_dvd (tree : ShortLayers G) : 16 ∣ Fintype.card (RootPairs G) := by
  rw [← Fintype.card_congr (Equiv.ofBijective (cycleToPair G tree)
    ⟨cycleToPair_injective G tree,cycleToPair_surjective G tree⟩)]
  exact card_cycles_dvd G

private lemma edge_bound (hf : ¬ Erdos934.HasFarEdges G 4)
    (hd : ∀ x, G.degree x ≤ 4) : G.edgeFinset.card ≤ 210 := by
  by_contra! hm
  have reg := active_regular G hf hd (by omega)
  have hM := active_card G reg
  have hm' : 212 ≤ G.edgeFinset.card := by omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (active G).card by omega)
  have hub := local_budget G hf reg hu
  have hw := noWithin_large G hf reg hm'
  have tree : ShortLayers G := by
    constructor
    · exact fun r hr => (small_layers G hf reg hm' hr).2.2.2
    · intro r hr i hi hj
      obtain ⟨h₁,h₂,_,_⟩ := small_layers G hf reg hm' hr
      have h₃ := hw r hr
      interval_cases i <;> assumption
  have hin := rootPairs_dvd G tree
  rw [card_rootPairs G] at hin
  have hc (r : V) (hr : r ∈ active G) :
      (∑ x ∈ outer G r, aCount G r x * (aCount G r x - 1)) =
        964 - 4*G.edgeFinset.card := by
    obtain ⟨h₁,h₂,_,hp⟩ := small_layers G hf reg hm' hr
    obtain ⟨_,hP,hL⟩ := outer_stats G reg hr h₁ h₂ hp
    have hR := pair_sum G hf reg hr tree.unique hw
    have hzero := hw r hr
    omega
  have hcases : G.edgeFinset.card = 212 ∨ G.edgeFinset.card = 214 := by omega
  rcases hcases with h | h
  · have ha : (active G).card = 106 := by omega
    simp [sum_congr rfl hc, h, ha] at hin
  · have ha : (active G).card = 107 := by omega
    simp [sum_congr rfl hc, h, ha] at hin

-- The local budget for the one edge count left by edge_bound.
private lemma shallow_layers (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) (hm : 208 ≤ G.edgeFinset.card)
    {u : V} (hu : u ∈ active G) :
    within G u 1 = 0 ∧ within G u 2 = 0 ∧
    (∀ i < 2, ∀ x ∈ layer G u (i+1), (nbr G (layer G u i) x).card = 1) ∧
    2 * G.edgeFinset.card + 2 * within G u 3 + 3 * parentExcess G u 2 ≤ 428 := by
  have hb := local_budget G hf reg hu
  have hn₂ := within_ne_one G u 2
  refine ⟨by omega, by omega, ?_, by omega⟩
  intro i hi x hx
  obtain ⟨y, hy⟩ := parent G hx
  let p := (nbr G (layer G u i) x).card
  have hp : 1 ≤ p := card_pos.mpr ⟨y,hy⟩
  have hw : p ≤ paths G u (i+1) x := parents_le_paths G u x i
  by_contra! hn
  have h₂ : 2 ≤ paths G u (i+1) x * (p-1) :=
    Nat.mul_le_mul (show 2 ≤ paths G u (i+1) x by omega) (show 1 ≤ p-1 by omega)
  have he : 2 ≤ parentExcess G u i :=
    h₂.trans (single_le_sum (f := fun z => paths G u (i+1) z *
      ((nbr G (layer G u i) z).card - 1)) (fun _ _ => Nat.zero_le _) hx)
  interval_cases i <;> omega

private lemma layers_210 (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) (hm : G.edgeFinset.card = 210)
    {u : V} (hu : u ∈ active G) :
    within G u 1 = 0 ∧ within G u 2 = 0 ∧
    (∀ i < 2, ∀ x ∈ layer G u (i+1), (nbr G (layer G u i) x).card = 1) ∧
    2 * within G u 3 + 3 * parentExcess G u 2 ≤ 8 := by
  obtain ⟨h₁,h₂,huq,hb⟩ := shallow_layers G hf reg (by omega) hu
  exact ⟨h₁,h₂,huq,by omega⟩

private lemma two_steps_of_edge_count (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) (hm : 208 ≤ G.edgeFinset.card)
    {u a b : V} (hua : G.Adj u a) (hab : G.Adj a b) (hne : u ≠ b) :
    b ∈ layer G u 2 := by
  have hu := adj_active G hua
  obtain ⟨h₁,_,unique,_⟩ := shallow_layers G hf reg hm hu
  have h₀ : u ∈ layer G u 0 := (mem_layer G).mpr ⟨hu,edist_self⟩
  have ha : a ∈ layer G u 1 := by rw [layer_one]; simpa using hua
  exact next_layer G h₀ ha hua hab hne (unique 0 (by decide) a ha) h₁

private lemma no_short_cycles_of_edge_count (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) (hm : 208 ≤ G.edgeFinset.card) :
    IsEmpty (IndexedCycle G 3) ∧ IsEmpty (IndexedCycle G 4) ∧
      IsEmpty (IndexedCycle G 5) := by
  have edge {k : ℕ} (c : IndexedCycle G k) (i j : ZMod k) (h : i+1 = j) :
      G.Adj (c.1 i) (c.1 j) := h ▸ c.2.2 i
  have ne {k : ℕ} (c : IndexedCycle G k) (i j : ZMod k) (h : i ≠ j) :
      c.1 i ≠ c.1 j := fun e => h (c.2.1 e)
  have l₁ {u x : V} (h : G.Adj u x) : x ∈ layer G u 1 := by rw [layer_one]; simpa using h
  have internal {u x y : V} {i : ℕ} (h : within G u i = 0)
      (hx : x ∈ layer G u i) (hy : y ∈ layer G u i) (hxy : G.Adj x y) : False := by
    have hz := sum_eq_zero_iff.mp h x hx
    have hp := card_pos.mpr ⟨y, (mem_nbr G).mpr ⟨hy,hxy⟩⟩
    omega
  refine ⟨⟨?_⟩,⟨?_⟩,⟨?_⟩⟩
  · intro c
    have e₀₁ := edge c 0 1 (by decide)
    have e₁₂ := edge c 1 2 (by decide)
    have e₂₀ := edge c 2 0 (by decide)
    exact internal (shallow_layers G hf reg hm (adj_active G e₀₁)).1 (l₁ e₀₁) (l₁ e₂₀.symm) e₁₂
  · intro c
    have e₀₁ := edge c 0 1 (by decide)
    have e₁₂ := edge c 1 2 (by decide)
    have e₂₃ := edge c 2 3 (by decide)
    have e₃₀ := edge c 3 0 (by decide)
    have h₂ := two_steps_of_edge_count G hf reg hm e₀₁ e₁₂ (ne c 0 2 (by decide))
    have un := (shallow_layers G hf reg hm (adj_active G e₀₁)).2.2.1 1 (by decide) _ h₂
    exact ne c 1 3 (by decide) (parent_ident G un (l₁ e₀₁) (l₁ e₃₀.symm) e₁₂.symm e₂₃)
  · intro c
    have e₀₁ := edge c 0 1 (by decide)
    have e₁₂ := edge c 1 2 (by decide)
    have e₂₃ := edge c 2 3 (by decide)
    have e₃₄ := edge c 3 4 (by decide)
    have e₄₀ := edge c 4 0 (by decide)
    have h₂ := two_steps_of_edge_count G hf reg hm e₀₁ e₁₂ (ne c 0 2 (by decide))
    have h₃ := two_steps_of_edge_count G hf reg hm e₄₀.symm e₃₄.symm (ne c 0 3 (by decide))
    exact internal (shallow_layers G hf reg hm (adj_active G e₀₁)).2.1 h₂ h₃ e₂₃

private lemma two_steps_210 (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) (hm : G.edgeFinset.card = 210)
    {u a b : V} (hua : G.Adj u a) (hab : G.Adj a b) (hne : u ≠ b) :
    b ∈ layer G u 2 :=
  two_steps_of_edge_count G hf reg (by omega) hua hab hne

private lemma no_short_cycles_210 (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) (hm : G.edgeFinset.card = 210) :
    IsEmpty (IndexedCycle G 3) ∧ IsEmpty (IndexedCycle G 4) ∧
      IsEmpty (IndexedCycle G 5) :=
  no_short_cycles_of_edge_count G hf reg (by omega)

private lemma third_layer_210 (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) (hm : G.edgeFinset.card = 210)
    {u : V} (hu : u ∈ active G) :
    let P := fun x => (nbr G (layer G u 2) x).card
    (∀ x ∈ layer G u 3, P x = 1 ∨ P x = 2) ∧
    ((layer G u 3).filter (fun x => P x = 2)).card ≤ 1 ∧
    (((layer G u 3).filter (fun x => P x = 2)).Nonempty → within G u 3 = 0) := by
  classical
  dsimp only
  obtain ⟨_, _, _, hb⟩ := layers_210 G hf reg hm hu
  let P := fun x => (nbr G (layer G u 2) x).card
  let f := fun x => paths G u 3 x * (P x - 1)
  have hsum : (∑ x ∈ layer G u 3, f x) = parentExcess G u 2 := rfl
  have hp (x) : P x ≤ paths G u 3 x := parents_le_paths G u x 2
  have hterm (x) (k : ℕ) (h : k ≤ P x) :
      k * (k-1) ≤ f x :=
    Nat.mul_le_mul (h.trans (hp x)) (Nat.sub_le_sub_right h 1)
  change (∀ x ∈ layer G u 3, P x = 1 ∨ P x = 2) ∧
    ((layer G u 3).filter (fun x => P x = 2)).card ≤ 1 ∧
    (((layer G u 3).filter (fun x => P x = 2)).Nonempty → within G u 3 = 0)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := parent G hx
    have hpos : 1 ≤ P x := card_pos.mpr ⟨y,hy⟩
    have hle : f x ≤ parentExcess G u 2 :=
      (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hx).trans_eq hsum
    have ht (h : 3 ≤ P x) : 6 ≤ f x := hterm x 3 h
    by_cases h : 3 ≤ P x
    · have := ht h
      omega
    · omega
  · have hc : 2 * ((layer G u 3).filter (fun x => P x = 2)).card ≤
        parentExcess G u 2 := by
      rw [← hsum]
      calc
        _ = ∑ _x ∈ (layer G u 3).filter (fun x => P x = 2), 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ x ∈ (layer G u 3).filter (fun x => P x = 2), f x :=
          sum_le_sum (fun x hx => hterm x 2 (by rw [(mem_filter.mp hx).2]))
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    omega
  · rintro ⟨x, hx⟩
    obtain ⟨hx, hpx⟩ := mem_filter.mp hx
    have hle : f x ≤ parentExcess G u 2 :=
      (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hx).trans_eq hsum
    have ht := hterm x 2 hpx.ge
    have hn := within_ne_one G u 3
    omega

private lemma outer_stats_210 (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) (hm : G.edgeFinset.card = 210)
    {u : V} (hu : u ∈ active G) :
    let k := ((layer G u 3).filter (fun x => (nbr G (layer G u 2) x).card = 2)).card
    (outer G u).card = 52 + k ∧
    (∑ x ∈ outer G u, aCount G u x) + 4*k + within G u 3 = 108 ∧
    (∑ x ∈ outer G u, bCount G u x) = 100 + 8*k + within G u 3 := by
  classical
  dsimp only
  let P := fun x => (nbr G (layer G u 2) x).card
  let k := ((layer G u 3).filter (fun x => P x = 2)).card
  obtain ⟨h₁,h₂,unique,_⟩ := layers_210 G hf reg hm hu
  obtain ⟨hp,_,_⟩ := third_layer_210 G hf reg hm hu
  have hc₀ := crossing_eq_card G (unique 0 (by decide))
  have hc₁ := crossing_eq_card G (unique 1 (by decide))
  have hv₀ := (crossing_zero G hu).trans (reg u hu)
  have hd (i : ℕ) : 4*(layer G u (i+1)).card =
      crossing G u i + within G u (i+1) + crossing G u (i+1) := by
    rw [← layer_degree_sum G u i]
    simp [sum_congr rfl (fun x hx => reg x ((mem_layer G).mp hx).1), Nat.mul_comm]
  have hd₀ := hd 0
  have hd₁ := hd 1
  have hd₂ := hd 2
  norm_num at hd₀ hd₁ hd₂ hc₀ hc₁
  have hc₂ : crossing G u 2 = (layer G u 3).card + k := by
    unfold crossing
    change (∑ x ∈ layer G u 3, P x) = _
    have he (x) (hx : x ∈ layer G u 3) : P x = 1 + (if P x = 2 then 1 else 0) := by
      have hp' : P x = 1 ∨ P x = 2 := hp x hx
      rcases hp' with h | h <;> simp [h]
    rw [sum_congr rfl he, sum_add_distrib]
    simp [k]
  have ha := sum_partition G u (fun _ => 1)
  simp only [sum_const, Nat.nsmul_eq_mul, mul_one, layer_zero G hu, card_singleton] at ha
  have hN := active_card G reg
  have houter := outer_crossing G u
  have ht := total_edges G hu
  change (∑ x ∈ outer G u, aCount G u x) = _ at houter
  change _ = _ + _ + (∑ x ∈ outer G u, bCount G u x) at ht
  change (outer G u).card = 52 + k ∧
    (∑ x ∈ outer G u, aCount G u x) + 4*k + within G u 3 = 108 ∧
    (∑ x ∈ outer G u, bCount G u x) = 100 + 8*k + within G u 3
  exact ⟨by omega, by omega, by omega⟩

-- Each outer edge is counted in both orientations in the overlap sum.
private lemma outer_defect (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) {u : V} (hu : u ∈ active G)
    (hw : ∀ x ∈ outer G u, outerPaths G u x = aCount G u x) :
    let U := outer G u
    let a := aCount G u
    let b := bCount G u
    let A := directions G u
    (∑ x ∈ U, ((4 - a x * b x) + (a x - (A x).card)*b x)) +
      2*(∑ x ∈ U, b x) +
      (∑ x ∈ U, ∑ y ∈ nbr G U x, ((A x) ∩ (A y)).card)/2 = 4*U.card := by
  classical
  dsimp only
  let U := outer G u
  let a := aCount G u
  let b := bCount G u
  let A := directions G u
  have hv (x) (hx : x ∈ U) : (A x).card ≤ a x :=
    (directions_le G hu).trans_eq (hw x hx)
  have he (x y) (hx : x ∈ U) (hy : y ∈ nbr G U x) :
      (A x).card + (A y).card = 4 + ((A x) ∩ (A y)).card := by
    obtain ⟨hy', hxy⟩ := (mem_nbr G).mp hy
    have hc := outer_cover G hf hx hy' hxy
    have hs : A x ∪ A y = layer G u 1 :=
      Finset.Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _)) hc
    rw [← card_union_add_card_inter, hs, layer_one, card_neighborFinset_eq_degree, reg u hu]
  have hsum := sum_double_cover G U (fun x => (A x).card)
  rw [sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => he x y hx hy))] at hsum
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, ← sum_mul] at hsum
  change (∑ x ∈ U, b x) * 4 +
    (∑ x ∈ U, ∑ y ∈ nbr G U x, ((A x) ∩ (A y)).card) =
    2*(∑ x ∈ U, (A x).card*b x) at hsum
  have hdef :
      (∑ x ∈ U, ((4 - a x*b x) + (a x - (A x).card)*b x)) +
        (∑ x ∈ U, (A x).card*b x) = 4*U.card := by
    rw [← sum_add_distrib]
    apply (sum_congr (g := fun _ => 4) rfl ?_).trans
    · simp [Nat.mul_comm]
    intro x hx
    have hprod := (outer_product_eq_four (outer_ab G reg hx)).1
    rw [add_assoc, ← Nat.add_mul, Nat.sub_add_cancel (hv x hx), Nat.sub_add_cancel hprod]
  change (∑ x ∈ U, ((4 - a x*b x) + (a x - (A x).card)*b x)) +
      2*(∑ x ∈ U, b x) +
      (∑ x ∈ U, ∑ y ∈ nbr G U x, ((A x) ∩ (A y)).card)/2 = 4*U.card
  omega

omit [DecidableEq V] in
private lemma paths_three_eq_parents {u x : V} (hu : u ∈ active G)
    (unique : ∀ i < 2, ∀ z ∈ layer G u (i+1), (nbr G (layer G u i) z).card = 1) :
    paths G u 3 x = (nbr G (layer G u 2) x).card := by
  change (∑ z ∈ nbr G (layer G u 2) x, paths G u 2 z) = _
  rw [card_eq_sum_ones]
  apply sum_congr rfl
  intro z hz
  have hz₂ := ((mem_nbr G).mp hz).1
  change (∑ y ∈ nbr G (layer G u 1) z, paths G u 1 y) = 1
  rw [sum_congr rfl (fun y hy => paths_one G hu
    ((mem_nbr G).mp hy).1)]
  simpa using unique 1 (by decide) z hz₂

private lemma outer_paths_210 {u x : V} (hu : u ∈ active G) (hx : x ∈ outer G u)
    (unique : ∀ i < 2, ∀ z ∈ layer G u (i+1), (nbr G (layer G u i) z).card = 1) :
    outerPaths G u x =
      ∑ z ∈ nbr G (layer G u 3) x, (nbr G (layer G u 2) z).card := by
  by_cases h₄ : x ∈ layer G u 4
  · rw [outerPaths, ite_eq_left h₄]
    exact sum_congr rfl (fun _ _ => paths_three_eq_parents G hu unique)
  · have he : nbr G (layer G u 3) x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact h₄ (outer_four G hx ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy).2)
    simp [outerPaths, h₄, he]

private lemma outer_paths_profile_210 (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) (hm : G.edgeFinset.card = 210)
    {u : V} (hu : u ∈ active G) :
    let D := (layer G u 3).filter (fun z => (nbr G (layer G u 2) z).card = 2)
    (∀ x ∈ outer G u, outerPaths G u x = aCount G u x + (nbr G D x).card) ∧
    (∀ z ∈ D, bCount G u z = 2) ∧
    (∑ x ∈ outer G u, (nbr G D x).card) = 2*D.card := by
  classical
  let P := fun z => (nbr G (layer G u 2) z).card
  let D := (layer G u 3).filter (fun z => P z = 2)
  obtain ⟨_,_,unique,_⟩ := layers_210 G hf reg hm hu
  obtain ⟨hp,_,hz⟩ := third_layer_210 G hf reg hm hu
  change (∀ x ∈ outer G u, outerPaths G u x = aCount G u x + (nbr G D x).card) ∧
    (∀ z ∈ D, bCount G u z = 2) ∧ _ = 2*D.card
  have h₁ (x) (hx : x ∈ outer G u) :
      outerPaths G u x = aCount G u x + (nbr G D x).card := by
    rw [outer_paths_210 G hu hx unique]
    change (∑ z ∈ nbr G (layer G u 3) x, P z) = _
    have hsplit (z) (hz : z ∈ nbr G (layer G u 3) x) :
        P z = 1 + (if P z = 2 then 1 else 0) := by
      have hh : P z = 1 ∨ P z = 2 := hp z (mem_nbr G |>.mp hz).1
      rcases hh with h | h <;> simp [h]
    have he : (nbr G (layer G u 3) x).filter (fun z => P z = 2) = nbr G D x := by
      ext z
      simp [D, mem_nbr, and_assoc, and_left_comm, and_comm]
    rw [sum_congr rfl hsplit, sum_add_distrib, ← sum_filter, he]
    simp [aCount]
  have h₂ (z) (hz' : z ∈ D) : bCount G u z = 2 := by
    obtain ⟨hz₃,hpz⟩ := mem_filter.mp hz'
    have hzero := hz ⟨z,hz'⟩
    have hb : (nbr G (layer G u 3) z).card = 0 :=
      sum_eq_zero_iff.mp hzero z hz₃
    have hd := (nbr_degree_partition G hz₃).trans (reg z ((mem_layer G).mp hz₃).1)
    have he : nbr G (layer G u 4) z = nbr G (outer G u) z := by
      ext x
      simp only [mem_nbr]
      constructor
      · rintro ⟨hx,hzx⟩
        exact ⟨layer4_outer G hx,hzx⟩
      · rintro ⟨hx,hzx⟩
        exact ⟨outer_four G hx hz₃ hzx.symm,hzx⟩
    rw [he, hb] at hd
    change P z + 0 + bCount G u z = 4 at hd
    change P z = 2 at hpz
    omega
  refine ⟨h₁,h₂,?_⟩
  rw [cross_swap G]
  change (∑ z ∈ D, bCount G u z) = _
  rw [sum_congr rfl h₂]
  simp [Nat.mul_comm]

-- The last count in the handwritten proof cannot be a sum of nine incidences per cycle.
private lemma nine_cycle_arithmetic (c : ℕ) :
    ¬ 9 ∣ (200*(105 - 6*c) + 4*(12*c) + 216*(6*c))
    ∨ 105 < 6*c := by
  by_cases h : 105 < 6*c
  · exact Or.inr h
  · left
    rintro ⟨q,hq⟩
    omega

private lemma two_parent_root_outer_paths (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) (hm : G.edgeFinset.card = 210)
    {u : V} (hu : u ∈ active G)
    (hD : ((layer G u 3).filter (fun z => (nbr G (layer G u 2) z).card = 2)).card = 1) :
    ∀ x ∈ outer G u, outerPaths G u x = 2 := by
  classical
  let U := outer G u
  let D := (layer G u 3).filter (fun z => (nbr G (layer G u 2) z).card = 2)
  let a := aCount G u
  let b := bCount G u
  let q := fun x => (nbr G D x).card
  let d := fun x => 4 - a x*b x
  change D.card = 1 at hD
  obtain ⟨hN,hA,hB⟩ := outer_stats_210 G hf reg hm hu
  obtain ⟨_,_,hzero⟩ := third_layer_210 G hf reg hm hu
  obtain ⟨hw,_,hQ⟩ := outer_paths_profile_210 G hf reg hm hu
  have hH := hzero (card_pos.mp (show 0 < D.card by omega))
  change U.card = 52 + D.card at hN
  change (∑ x ∈ U, a x) + 4*D.card + within G u 3 = 108 at hA
  change (∑ x ∈ U, b x) = 100 + 8*D.card + within G u 3 at hB
  change (∑ x ∈ U, q x) = 2*D.card at hQ
  have hq (x) : q x ≤ 1 :=
    (card_le_card (show nbr G D x ⊆ D from fun _ hz => ((mem_nbr G).mp hz).1)).trans (le_of_eq hD)
  have hqa (x) : q x ≤ a x := by
    apply card_le_card
    intro z hz
    obtain ⟨hz,hxz⟩ := (mem_nbr G).mp hz
    exact (mem_nbr G).mpr ⟨(mem_filter.mp hz).1,hxz⟩
  have hprod (x) (hx : x ∈ U) : d x + a x*b x = 4 :=
    Nat.sub_add_cancel (outer_product_eq_four (outer_ab G reg hx)).1
  have hprodSum : (∑ x ∈ U, d x) + (∑ x ∈ U, a x*b x) = 4*U.card := by
    rw [← sum_add_distrib, sum_congr rfl hprod]
    simp [Nat.mul_comm]
  have hqB (x) (hx : x ∈ U) : q x*b x ≤ 3*q x := by
    have hab := outer_ab G reg hx
    change a x + b x = 4 at hab
    have hqx := hq x
    have hqax := hqa x
    interval_cases h : q x <;> simp
    omega
  have hqBSum : (∑ x ∈ U, q x*b x) ≤ 6 := by
    calc
      _ ≤ ∑ x ∈ U, 3*q x := sum_le_sum hqB
      _ = 6 := by rw [← mul_sum, hQ, hD]; decide
  have lower (x) (hx : x ∈ U) : 2 ≤ a x + d x := by
    have hab := outer_ab G reg hx
    change a x + b x = 4 at hab
    have hax : a x ≤ 4 := by omega
    interval_cases h : a x <;> simp [d,h] <;> omega
  have lowerSum := sum_le_sum lower
  rw [sum_add_distrib] at lowerSum
  simp [Nat.mul_comm] at lowerSum
  have hcover : 4*(∑ x ∈ U, b x) ≤ 2*(∑ x ∈ U, (a x+q x)*b x) := by
    calc
      _ = ∑ x ∈ U, ∑ _y ∈ nbr G U x, 4 := by rw [mul_sum]; simp [b,bCount,U,Nat.mul_comm]
      _ ≤ ∑ x ∈ U, ∑ y ∈ nbr G U x, ((a x+q x)+(a y+q y)) := by
        apply sum_le_sum
        intro x hx
        apply sum_le_sum
        intro y hy
        obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
        have hc := (card_le_card (outer_cover G hf hx hy hxy)).trans (card_union_le _ _)
        rw [layer_one, card_neighborFinset_eq_degree, reg u hu] at hc
        exact hc.trans (Nat.add_le_add
          ((directions_le G hu).trans_eq (hw x hx))
          ((directions_le G hu).trans_eq (hw y hy)))
      _ = _ := sum_double_cover G U (fun x => a x+q x)
  simp only [Nat.add_mul, sum_add_distrib] at hcover
  have hqBSumEq : (∑ x ∈ U, q x*b x) = 6 := by omega
  have hdSum : (∑ x ∈ U, d x) = 2 := by omega
  have hpoint (x) (hx : x ∈ U) : q x*b x = 3*q x := by
    have he : (∑ x ∈ U, q x*b x) = ∑ x ∈ U, 3*q x := by
      rw [← mul_sum, hQ, hD, hqBSumEq]
      decide
    exact (sum_eq_sum_iff_of_le hqB).mp he x hx
  have hpos (x) (hx : x ∈ U) (hq' : q x = 1) : a x = 1 := by
    have h' := hpoint x hx
    have hab := outer_ab G reg hx
    change a x + b x = 4 at hab
    simp [hq'] at h'
    omega
  have hdQ (x) (hx : x ∈ U) : q x ≤ d x := by
    have hqx := hq x
    interval_cases h : q x
    · exact Nat.zero_le _
    · have ha := hpos x hx h
      have hab := outer_ab G reg hx
      change a x + b x = 4 at hab
      have hb : b x = 3 := by omega
      simp [d,ha,hb]
  have hde (x) (hx : x ∈ U) : d x = q x :=
    ((sum_eq_sum_iff_of_le hdQ).mp (show (∑ x ∈ U,q x) = ∑ x ∈ U,d x by omega) x hx).symm
  intro x hx
  have hqx := hq x
  have hp := hw x hx
  change outerPaths G u x = a x + q x at hp
  interval_cases h : q x
  · have he := hprod x hx
    have hdx := hde x hx
    have ha := (outer_product_eq_four (outer_ab G reg hx)).2 (by
      change a x*b x = 4
      omega)
    change a x = 2 at ha
    omega
  · have ha := hpos x hx h
    omega

private lemma two_parent_root_directions (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) (hm : G.edgeFinset.card = 210)
    {u : V} (hu : u ∈ active G)
    (hD : ((layer G u 3).filter (fun z => (nbr G (layer G u 2) z).card = 2)).card = 1) :
    (∀ x ∈ outer G u, (directions G u x).card = 2) ∧
    (∀ x ∈ outer G u, ∀ y ∈ outer G u, G.Adj x y →
      Disjoint (directions G u x) (directions G u y)) := by
  classical
  let A := directions G u
  have hw := two_parent_root_outer_paths G hf reg hm hu hD
  have ha (x) (hx : x ∈ outer G u) : (A x).card ≤ 2 :=
    (directions_le G hu).trans_eq (hw x hx)
  have he (x y) (hx : x ∈ outer G u) (hy : y ∈ outer G u) (hxy : G.Adj x y) :
      (A x).card = 2 ∧ Disjoint (A x) (A y) := by
    have hc := card_le_card (outer_cover G hf hx hy hxy)
    rw [layer_one, card_neighborFinset_eq_degree, reg u hu] at hc
    change 4 ≤ (A x ∪ A y).card at hc
    have hcard := card_union_add_card_inter (A x) (A y)
    have hax := ha x hx
    have hay := ha y hy
    refine ⟨by omega, ?_⟩
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    have hpos : 0 < (A x ∩ A y).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hv,hv'⟩⟩
    omega
  constructor
  · intro x hx
    have hb := outer_ab G reg hx
    have ha' : aCount G u x ≤ 2 := (outerPaths_parent G hx).trans_eq (hw x hx)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < bCount G u x by omega)
    exact (he x y hx ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy).2).1
  · intro x hx y hy hxy
    exact (he x y hx hy hxy).2

-- The directed version of the weighted count is twice the count over outer edges.
private lemma two_parent_root_weighted_count (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) (hm : G.edgeFinset.card = 210)
    {u : V} (hu : u ∈ active G)
    (hD : ((layer G u 3).filter (fun z => (nbr G (layer G u 2) z).card = 2)).card = 1) :
    (∑ x ∈ outer G u, ∑ y ∈ nbr G (outer G u) x,
      outerPaths G u x * outerPaths G u y) = 432 := by
  obtain ⟨_,_,hb⟩ := outer_stats_210 G hf reg hm hu
  obtain ⟨_,_,hzero⟩ := third_layer_210 G hf reg hm hu
  have hH := hzero (card_pos.mp (show 0 <
    ((layer G u 3).filter (fun z => (nbr G (layer G u 2) z).card = 2)).card by omega))
  rw [hD, hH] at hb
  have hw := two_parent_root_outer_paths G hf reg hm hu hD
  rw [sum_congr rfl (fun x hx => sum_congr rfl (fun y hy =>
    show outerPaths G u x * outerPaths G u y = 4 by
      rw [hw x hx, hw y ((mem_nbr G).mp hy).1]))]
  simp only [sum_const, Nat.nsmul_eq_mul, ← sum_mul]
  change (∑ x ∈ outer G u, bCount G u x) * 4 = 432
  omega

-- The quotient in the seven-cycle case would have this degree sequence.
omit [DecidableEq V] in
private lemma no_quotient_15_7 (hV : Fintype.card V = 15)
    (hdeg : ∀ v, G.degree v = 7) : False := by
  have he := G.sum_degrees_eq_twice_card_edges
  rw [sum_congr rfl (fun v _ => hdeg v)] at he
  simp [hV] at he
  omega

private lemma outer_defect_210 (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) (hm : G.edgeFinset.card = 210)
    {u : V} (hu : u ∈ active G)
    (hD : ((layer G u 3).filter (fun z => (nbr G (layer G u 2) z).card = 2)).card = 0) :
    let U := outer G u
    let a := aCount G u
    let b := bCount G u
    let A := directions G u
    (∑ x ∈ U, ((4 - a x*b x) + (a x - (A x).card)*b x)) +
      (∑ x ∈ U, ∑ y ∈ nbr G U x, ((A x) ∩ (A y)).card)/2 +
      2*within G u 3 = 8 := by
  classical
  obtain ⟨hn,_,hb⟩ := outer_stats_210 G hf reg hm hu
  obtain ⟨hw,_,_⟩ := outer_paths_profile_210 G hf reg hm hu
  have hw' (x) (hx : x ∈ outer G u) : outerPaths G u x = aCount G u x := by
    have he := hw x hx
    rw [card_eq_zero.mp hD] at he
    simpa [nbr] using he
  have he := outer_defect G hf reg hu hw'
  dsimp only at hn hb he ⊢
  rw [hD] at hn hb
  omega

/-! ## The 210-edge case and the geometry of six-cycles -/

private def doubleThird (u : V) : Finset V :=
  (layer G u 3).filter (fun z => (nbr G (layer G u 2) z).card = 2)

private structure Model210 : Prop where
  close : ¬ Erdos934.HasFarEdges G 4
  regular : ∀ x ∈ active G, G.degree x = 4
  size : G.edgeFinset.card = 210

omit [DecidableEq V] in
private lemma layer_one_adj {u x : V} : x ∈ layer G u 1 ↔ G.Adj u x := by
  rw [layer_one]
  exact mem_neighborFinset _ _ _

omit [DecidableEq V] in
private lemma within_zero_adj {u x y : V} {i : ℕ} (h : within G u i = 0)
    (hx : x ∈ layer G u i) (hy : y ∈ layer G u i) (hxy : G.Adj x y) : False := by
  have hz := sum_eq_zero_iff.mp h x hx
  have hp := card_pos.mpr ⟨y, (mem_nbr G).mpr ⟨hy,hxy⟩⟩
  omega

omit [DecidableEq V] in
private lemma layer_root_active {u x : V} {i : ℕ} (hx : x ∈ layer G u i)
    (hi : i ≠ 0) : u ∈ active G := by
  have h := ((mem_layer G).mp hx).2
  obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top (h.trans_ne (by simp))
  have hlen : p.length = i := ENat.natCast_inj.mp (hp.trans h)
  cases p with
  | nil => exact (hi hlen.symm).elim
  | cons e _ => exact adj_active G e

private lemma Model210.three (C : Model210 G) {u a b x : V}
    (e₀ : G.Adj u a) (e₁ : G.Adj a b) (e₂ : G.Adj b x)
    (h₀ : u ≠ b) (h₁ : a ≠ x) :
    a ∈ layer G u 1 ∧ b ∈ layer G u 2 ∧ x ∈ layer G u 3 := by
  have ha := (layer_one_adj G).mpr e₀
  have hb := two_steps_210 G C.close C.regular C.size e₀ e₁ h₀
  obtain ⟨_,hi,hu,_⟩ := layers_210 G C.close C.regular C.size (adj_active G e₀)
  exact ⟨ha,hb,next_layer G ha hb e₁ e₂ h₁ (hu 1 (by decide) b hb) hi⟩

private lemma Model210.shallow (C : Model210 G) {u : V} (hu : u ∈ active G) :
    ∀ i < 2, ∀ z ∈ layer G u (i+1), (nbr G (layer G u i) z).card = 1 :=
  (layers_210 G C.close C.regular C.size hu).2.2.1

private lemma Model210.double_le (C : Model210 G) {u : V} (hu : u ∈ active G) :
    (doubleThird G u).card ≤ 1 :=
  (third_layer_210 G C.close C.regular C.size hu).2.1

private lemma Model210.double_independent (C : Model210 G) {u : V}
    (h : (doubleThird G u).Nonempty) : within G u 3 = 0 := by
  obtain ⟨z,hz⟩ := h
  have hz₃ := (mem_filter.mp hz).1
  have hu := layer_root_active G hz₃ (by decide)
  exact (third_layer_210 G C.close C.regular C.size hu).2.2 ⟨z,hz⟩

private lemma Model210.third_unique (C : Model210 G) {u z : V}
    (hz : z ∈ layer G u 3) (hn : z ∉ doubleThird G u) :
    (nbr G (layer G u 2) z).card = 1 := by
  rcases (third_layer_210 G C.close C.regular C.size (layer_root_active G hz (by decide))).1 z hz with h | h
  · exact h
  · exact (hn (mem_filter.mpr ⟨hz,h⟩)).elim

private lemma Model210.double_mem (C : Model210 G) {u a b d e z : V}
    (ua : G.Adj u a) (ab : G.Adj a b) (bz : G.Adj b z)
    (ud : G.Adj u d) (de : G.Adj d e) (ez : G.Adj e z)
    (ub : u ≠ b) (ue : u ≠ e) (az : a ≠ z) (dz : d ≠ z) (be : b ≠ e) :
    z ∈ doubleThird G u := by
  obtain ⟨_,hb,hz⟩ := C.three G ua ab bz ub az
  obtain ⟨_,he,_⟩ := C.three G ud de ez ue dz
  have h₂ := Finset.card_le_card (s := {b,e})
    (t := nbr G (layer G u 2) z) (by simp [insert_subset_iff, mem_nbr, hb,he,bz.symm,ez.symm])
  rw [Finset.card_pair be] at h₂
  have hr := (third_layer_210 G C.close C.regular C.size (adj_active G ua)).1 z hz
  dsimp only at hr
  exact mem_filter.mpr ⟨hz,by omega⟩

private lemma Model210.double_chain (C : Model210 G) {u z : V}
    (hz : z ∈ doubleThird G u) :
    ∃ a b e d : V, G.Adj u a ∧ G.Adj a b ∧ G.Adj b z ∧
      G.Adj z e ∧ G.Adj e d ∧ G.Adj d u ∧
      a ∈ layer G u 1 ∧ b ∈ layer G u 2 ∧ z ∈ layer G u 3 ∧
      e ∈ layer G u 2 ∧ d ∈ layer G u 1 ∧ a ≠ d ∧ b ≠ e := by
  obtain ⟨hz,hp⟩ := mem_filter.mp hz
  obtain ⟨b,e,hbe,hp⟩ := Finset.card_eq_two.mp hp
  have hb : b ∈ nbr G (layer G u 2) z := by simp [hp]
  have he : e ∈ nbr G (layer G u 2) z := by simp [hp]
  obtain ⟨hb,hzb⟩ := (mem_nbr G).mp hb
  obtain ⟨he,hze⟩ := (mem_nbr G).mp he
  obtain ⟨a,ha⟩ := parent G hb
  obtain ⟨d,hd⟩ := parent G he
  obtain ⟨ha,hba⟩ := (mem_nbr G).mp ha
  obtain ⟨hd,hed⟩ := (mem_nbr G).mp hd
  have had : a ≠ d := by
    intro h
    subst d
    have hz₂ := two_steps_210 G C.close C.regular C.size hba.symm hzb.symm
      (layer_ne G (by decide) ha hz)
    exact hbe (parent_ident G (C.shallow G ((mem_layer G).mp ha).1 1 (by decide) z hz₂)
      ((layer_one_adj G).mpr hba.symm) ((layer_one_adj G).mpr hed.symm) hzb hze)
  exact ⟨a,b,e,d,(layer_one_adj G).mp ha,hba.symm,hzb.symm,hze,hed,
    ((layer_one_adj G).mp hd).symm,ha,hb,hz,he,hd,had,hbe⟩

private lemma Model210.double_reverse (C : Model210 G) {u z : V}
    (hz : z ∈ doubleThird G u) : u ∈ doubleThird G z := by
  obtain ⟨a,b,e,d,e₀,e₁,e₂,e₃,e₄,e₅,ha,hb,hz,he,hd,had,_⟩ := C.double_chain G hz
  have h₀ : u ∈ layer G u 0 := (mem_layer G).mpr ⟨adj_active G e₀,edist_self⟩
  exact C.double_mem G e₂.symm e₁.symm e₀.symm e₃ e₄ e₅
    (layer_ne G (by decide) hz ha) (layer_ne G (by decide) hz hd)
    (layer_ne G (by decide) hb h₀) (layer_ne G (by decide) he h₀) had

private lemma Model210.double_outer (C : Model210 G) {u z x : V}
    (hz : z ∈ doubleThird G u) (hzx : G.Adj z x) (hx : x ∉ layer G u 2) :
    x ∈ layer G u 4 := by
  have hz₃ := (mem_filter.mp hz).1
  obtain ⟨i,hi,hl,hh⟩ := adj_layer_bounds G hz₃ hzx
  have h_cases : i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h_cases with rfl | rfl | rfl
  · exact (hx hi).elim
  · exact (within_zero_adj G (C.double_independent G ⟨z,hz⟩) hz₃ hi hzx).elim
  · exact hi

private lemma Model210.outer_no_double (C : Model210 G) {u : V}
    (hu : u ∈ active G) (hD : (doubleThird G u).card = 0) :
    ∀ x ∈ outer G u, outerPaths G u x = aCount G u x := by
  intro x hx
  have he := (outer_paths_profile_210 G C.close C.regular C.size hu).1 x hx
  change _ = _ + (nbr G (doubleThird G u) x).card at he
  rw [card_eq_zero.mp hD] at he
  simpa [nbr] using he

private lemma Model210.h_cases (C : Model210 G) {u : V} (hu : u ∈ active G) :
    within G u 3 = 0 ∨ within G u 3 = 2 ∨ within G u 3 = 4 := by
  have hb := (layers_210 G C.close C.regular C.size hu).2.2.2
  -- Pair each ordered internal incidence with its reverse.
  let S := layer G u 3
  let K := G.induce (↑S : Set V)
  have he : within G u 3 = 2 * K.edgeFinset.card := by
    rw [← K.sum_degrees_eq_twice_card_edges]
    unfold within
    rw [sum_subtype S (fun _ => Iff.rfl)]
    apply sum_congr rfl
    intro x _
    rw [← card_neighborFinset_eq_degree]
    apply card_bij (fun y hy => (⟨y, ((mem_nbr G).mp hy).1⟩ : (↑S : Set V)))
    · intro y hy
      exact (mem_neighborFinset _ _ _).mpr ((mem_nbr G).mp hy).2
    · intro a _ b _ h
      exact congrArg Subtype.val h
    · intro y hy
      exact ⟨y.1,(mem_nbr G).mpr ⟨y.2,(mem_neighborFinset K _ _).mp hy⟩,Subtype.ext rfl⟩
  omega

omit [DecidableEq V] in
private lemma layer_rev {u x : V} {i : ℕ} (hu : u ∈ active G) (hx : x ∈ layer G u i) :
    u ∈ layer G x i :=
  (mem_layer G).mpr ⟨hu, edist_comm.trans ((mem_layer G).mp hx).2⟩

omit [DecidableEq V] in
private lemma two_roots_layer {u v x : V} {i : ℕ} (huv : G.Adj u v)
    (hx : x ∈ layer G v i) :
    ∃ j, x ∈ layer G u j ∧ j ≤ i+1 ∧ i ≤ j+1 := by
  obtain ⟨j,hj,hju,huj⟩ := adj_layer_bounds G (layer_rev G (adj_active G huv.symm) hx) huv.symm
  exact ⟨j,layer_rev G ((mem_layer G).mp hx).1 hj,hju,huj⟩

private lemma branch_eq_paths {u v x : V} {i : ℕ} (hv : v ∈ layer G u 1)
    (hx : x ∈ layer G u (i+1)) (hx' : x ∈ layer G v i) :
    branch G u v i x = paths G v i x := by
  induction i generalizing x with
  | zero =>
    have he := ((mem_layer G).mp hx').2
    simp only [Nat.cast_zero, edist_eq_zero_iff] at he
    simp [he,branch,paths]
  | succ i ih =>
    change (∑ y ∈ nbr G (layer G u (i+1)) x, branch G u v i y) =
      ∑ y ∈ nbr G (layer G v i) x, paths G v i y
    have hf (y : V) (hy : y ∈ nbr G (layer G u (i+1)) x) :
        branch G u v i y =
          if y ∈ layer G v i then paths G v i y else 0 := by
      obtain ⟨hy,_⟩ := (mem_nbr G).mp hy
      split_ifs with h
      · exact ih hy h
      · exact Nat.eq_zero_of_not_pos (fun hp => h (branch_layer G hv hy hp))
    rw [sum_congr rfl hf, ← sum_filter]
    congr 1
    ext y
    simp only [mem_filter, mem_nbr]
    constructor
    · tauto
    · rintro ⟨hy,hxy⟩
      obtain ⟨j,hj,hj₁,_⟩ := two_roots_layer G ((layer_one_adj G).mp hv) hy
      obtain ⟨k,hk,_,hk₂⟩ := adj_layer_bounds G hx hxy
      have hkj : k = j := by
        have he := ((mem_layer G).mp hk).2.symm.trans ((mem_layer G).mp hj).2
        exact ENat.natCast_inj.mp he
      have he : j = i+1 := by omega
      exact ⟨⟨he ▸ hj,hxy⟩,hy⟩

private lemma mem_directions_iff {u v x : V} :
    v ∈ directions G u x ↔ v ∈ layer G u 1 ∧
      x ∈ layer G u 4 ∧ x ∈ layer G v 3 := by
  constructor
  · intro h
    obtain ⟨hv,hp,hx⟩ := mem_filter.mp h
    exact ⟨hv,hx,branch_layer G hv hx hp⟩
  · rintro ⟨hv,hx,hx'⟩
    exact mem_filter.mpr ⟨hv,by rw [branch_eq_paths G hv hx hx']; exact paths_pos G hx',hx⟩

private lemma Model210.branch_three (C : Model210 G) {u v x : V}
    (hv : v ∈ layer G u 1) (hx : x ∈ layer G u 4) :
    branch G u v 3 x = (if v ∈ directions G u x then 1 else 0) +
      (if x ∈ doubleThird G v then 1 else 0) := by
  simp only [mem_directions_iff, hv, hx, true_and]
  by_cases hx' : x ∈ layer G v 3
  · rw [ite_eq_left hx', branch_eq_paths G hv hx hx',
      paths_three_eq_parents G ((mem_layer G).mp hv).1 (C.shallow G ((mem_layer G).mp hv).1)]
    by_cases hd : x ∈ doubleThird G v
    · rw [ite_eq_left hd, (mem_filter.mp hd).2]
    · rw [ite_eq_right hd, C.third_unique G hx' hd]
  · have hn : x ∉ doubleThird G v := fun hd => hx' (mem_filter.mp hd).1
    rw [ite_eq_right hx',ite_eq_right hn]
    exact Nat.eq_zero_of_not_pos (fun h => hx' (branch_layer G hv hx h))

private lemma Model210.double_of_neighbor (C : Model210 G) {u v x : V}
    (huv : G.Adj u v) (hx : x ∈ doubleThird G v) (hu : u ∉ layer G x 2) :
    x ∈ layer G u 4 := by
  exact layer_rev G ((mem_layer G).mp (mem_filter.mp hx).1).1 (C.double_outer G (C.double_reverse G hx) huv.symm hu)

private lemma directions_card_defect (C : Model210 G) {u x : V}
    (hu : u ∈ active G) :
    outerPaths G u x = (directions G u x).card +
      ((layer G u 1).filter (fun v => x ∈ layer G u 4 ∧ x ∈ doubleThird G v)).card := by
  by_cases h₄ : x ∈ layer G u 4
  · rw [outerPaths, ite_eq_left h₄, ← branch_sum G hu h₄,
      sum_congr rfl (fun v hv => C.branch_three G hv h₄),sum_add_distrib]
    simp only [card_eq_sum_ones, sum_filter, h₄, true_and]
    congr 1
    rw [← sum_filter]
    congr 1
    ext v
    have hs : directions G u x ⊆ layer G u 1 := filter_subset _ _
    simp only [mem_filter]
    exact ⟨And.right, fun hv => ⟨hs hv,hv⟩⟩
  · simp [h₄,outerPaths,directions]

private lemma Model210.outer_pos (C : Model210 G) {u x : V}
    (hu : u ∈ active G) (hD : (doubleThird G u).card = 0) (hx : x ∈ outer G u) :
    0 < aCount G u x := by
  by_contra! h
  have hab := outer_ab G C.regular hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < bCount G u x by omega)
  obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
  have hc := (card_le_card (outer_cover G C.close hx hy hxy)).trans (card_union_le _ _)
  rw [layer_one,card_neighborFinset_eq_degree,C.regular u hu] at hc
  have hax := (directions_le G (x := x) hu).trans_eq (C.outer_no_double G hu hD x hx)
  have hay := (directions_le G (x := y) hu).trans_eq (C.outer_no_double G hu hD y hy)
  have hby := card_pos.mpr ⟨x,(mem_nbr G).mpr ⟨hx,hxy.symm⟩⟩
  change 0 < bCount G u y at hby
  have hab' := outer_ab G C.regular hy
  omega

private def sixRoots : Finset V := (active G).filter (fun u => (doubleThird G u).Nonempty)

omit [DecidableEq V] in
private lemma mem_sixRoots {u : V} : u ∈ sixRoots G ↔ (doubleThird G u).Nonempty := by
  simp only [sixRoots,mem_filter]
  exact ⟨And.right,fun ⟨x,hx⟩ => ⟨layer_root_active G (mem_filter.mp hx).1 (by decide),⟨x,hx⟩⟩⟩

private lemma Model210.cycle6_chain (C : Model210 G) (c : IndexedCycle G 6) :
    c.1 3 ∈ doubleThird G (c.1 0) :=
  C.double_mem G (c.2.2 0) (c.2.2 1) (c.2.2 2)
    (c.2.2 5).symm (c.2.2 4).symm (c.2.2 3).symm
    (c.2.1.ne (by decide)) (c.2.1.ne (by decide)) (c.2.1.ne (by decide))
    (c.2.1.ne (by decide)) (c.2.1.ne (by decide))

private abbrev Cycle6 := IndexedCycle G 6

private lemma Model210.cycle6_layers (C : Model210 G) (c : Cycle6 G) :
    c.1 1 ∈ layer G (c.1 0) 1 ∧ c.1 2 ∈ layer G (c.1 0) 2 ∧
    c.1 3 ∈ layer G (c.1 0) 3 ∧ c.1 4 ∈ layer G (c.1 0) 2 ∧
    c.1 5 ∈ layer G (c.1 0) 1 := by
  have ⟨ha,hb,hz⟩ := C.three G (c.2.2 0) (c.2.2 1) (c.2.2 2)
    (c.2.1.ne (by decide)) (c.2.1.ne (by decide))
  have ⟨hd,he,_⟩ := C.three G (c.2.2 5).symm (c.2.2 4).symm (c.2.2 3).symm
    (c.2.1.ne (by decide)) (c.2.1.ne (by decide))
  exact ⟨ha,hb,hz,he,hd⟩

private lemma Model210.cycle6_parents (C : Model210 G) (c : Cycle6 G) :
    nbr G (layer G (c.1 0) 2) (c.1 3) = {c.1 2,c.1 4} := by
  obtain ⟨_,h2,_,h4,_⟩ := C.cycle6_layers G c
  have hc := (mem_filter.mp (C.cycle6_chain G c)).2
  symm
  apply eq_of_subset_of_card_le
  · rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨(mem_nbr G).mpr ⟨h2,(c.2.2 2).symm⟩,(mem_nbr G).mpr ⟨h4,c.2.2 3⟩⟩
  · rw [hc,card_pair (c.2.1.ne (by decide))]

private lemma Model210.cycle6_mem (C : Model210 G) (c : IndexedCycle G 6) (i : ZMod 6) :
    c.1 i ∈ sixRoots G := by
  have h := C.cycle6_chain G (indexedCycleReindex G c (i,false))
  exact (mem_sixRoots G).mpr ⟨_,by simpa [indexedCycleReindex,indexedCycleIndex] using h⟩

private lemma Model210.double_cycle (C : Model210 G) {u z : V}
    (hz : z ∈ doubleThird G u) :
    ∃ c : IndexedCycle G 6, c.1 0 = u ∧ c.1 3 = z := by
  obtain ⟨a,b,e,d,e₀,e₁,e₂,e₃,e₄,e₅,ha,hb,hz,he,hd,had,hbe⟩ := C.double_chain G hz
  let q : ZMod 6 → V := ![u,a,b,z,e,d]
  let depth : ZMod 6 → ℕ := ![0,1,2,3,2,1]
  have hlevel (i : ZMod 6) : q i ∈ layer G u (depth i) := by
    have h₀ : u ∈ layer G u 0 := (mem_layer G).mpr ⟨adj_active G e₀,edist_self⟩
    fin_cases i <;> assumption
  have hinj : Function.Injective q := by
    intro i j hij
    have hdepth : depth i = depth j := by
      by_contra h
      exact layer_ne G h (hlevel i) (hlevel j) hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals try solve | exfalso; exact had hij | exfalso; exact had hij.symm
    all_goals try solve | exfalso; exact hbe hij | exfalso; exact hbe hij.symm
    all_goals exfalso; revert hdepth; decide
  have hadj (i : ZMod 6) : G.Adj (q i) (q (i+1)) := by
    fin_cases i <;> assumption
  exact ⟨⟨q,hinj,hadj⟩,rfl,rfl⟩

private lemma Model210.double_parents_six (C : Model210 G) {u z x : V}
    (hz : z ∈ doubleThird G u) (hx : x ∈ layer G u 2) (hzx : G.Adj z x) :
    x ∈ sixRoots G := by
  obtain ⟨c,rfl,rfl⟩ := C.double_cycle G hz
  have h : x ∈ ({c.1 2,c.1 4} : Finset V) :=
    C.cycle6_parents G c ▸ (mem_nbr G).mpr ⟨hx,hzx⟩
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl | rfl
  · exact C.cycle6_mem G c 2
  · exact C.cycle6_mem G c 4

private lemma Model210.six_neighbor (C : Model210 G) {u v z : V}
    (hu : u ∈ sixRoots G) (huv : G.Adj u v) (hz : z ∈ doubleThird G v) :
    u ∈ layer G z 2 := by
  by_contra h
  have hx := C.double_of_neighbor G huv hz h
  have hv := (layer_one_adj G).mpr huv
  have hu' := adj_active G huv
  have hD : (doubleThird G u).card = 1 := le_antisymm (C.double_le G hu')
    (card_pos.mpr ((mem_sixRoots G).mp hu))
  have hw := two_parent_root_outer_paths G C.close C.regular C.size hu' hD z (layer4_outer G hx)
  have hA := (two_parent_root_directions G C.close C.regular C.size hu' hD).1 z (layer4_outer G hx)
  have he := directions_card_defect G C (x := z) hu'
  have hpos : 0 < ((layer G u 1).filter (fun v =>
      z ∈ layer G u 4 ∧ z ∈ doubleThird G v)).card := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,hx,hz⟩⟩
  omega

private lemma Model210.from_six_direction (C : Model210 G) {u v z : V}
    (hu : u ∉ sixRoots G) (huv : G.Adj u v) (hz : z ∈ doubleThird G v) :
    z ∈ layer G u 4 := by
  apply C.double_of_neighbor G huv hz
  intro hu'
  exact hu (C.double_parents_six G (C.double_reverse G hz) hu' huv.symm)

private lemma Model210.six_internal_degree (C : Model210 G) {v : V}
    (hv : v ∈ sixRoots G) : (nbr G (sixRoots G) v).card = 2 := by
  obtain ⟨z,hz⟩ := (mem_sixRoots G).mp hv
  have hvz := C.double_reverse G hz
  have he : nbr G (sixRoots G) v = nbr G (layer G z 2) v := by
    ext u
    simp only [mem_nbr]
    exact ⟨fun ⟨hu,hvu⟩ => ⟨C.six_neighbor G hu hvu.symm hz,hvu⟩,
      fun ⟨hu,hvu⟩ => ⟨C.double_parents_six G hvz hu hvu,hvu⟩⟩
  rw [he, (mem_filter.mp hvz).2]

private abbrev WalkLength (x u : V) (i : ℕ) := {p : G.Walk x u // p.length = i}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private def walkLengthReverse (u x : V) (i : ℕ) : WalkLength G u x i ≃ WalkLength G x u i where
  toFun p := ⟨p.1.reverse,by simp [p.2]⟩
  invFun p := ⟨p.1.reverse,by simp [p.2]⟩
  left_inv p := Subtype.ext (by simp)
  right_inv p := Subtype.ext (by simp)

omit [DecidableEq V] in
private lemma walk_tail_layer {u x y : V} {i : ℕ}
    (hx : x ∈ layer G u (i+1)) (hxy : G.Adj x y) (p : WalkLength G y u i) :
    y ∈ layer G u i := by
  obtain ⟨j,hj,_,hj₂⟩ := adj_layer_bounds G hx hxy
  have hd := p.1.edist_le
  rw [edist_comm,((mem_layer G).mp hj).2,p.2,ENat.natCast_le_natCast] at hd
  exact (show j = i by omega) ▸ hj

private def walkLengthStep {u x : V} {i : ℕ} (hx : x ∈ layer G u (i+1)) :
    WalkLength G x u (i+1) ≃ Σ y : ↥(nbr G (layer G u i) x), WalkLength G y.1 u i where
  toFun p := by
    obtain ⟨p,hp⟩ := p
    cases p with
    | nil => simp at hp
    | @cons _ y _ hxy p =>
      have hp' : p.length = i := Nat.succ.inj hp
      exact ⟨⟨y,(mem_nbr G).mpr ⟨walk_tail_layer G hx hxy ⟨p,hp'⟩,hxy⟩⟩,⟨p,hp'⟩⟩
  invFun p := ⟨Walk.cons ((mem_nbr G).mp p.1.2).2 p.2.1, by simp [p.2.2]⟩
  left_inv p := by
    obtain ⟨p,hp⟩ := p
    cases p with
    | nil => simp at hp
    | cons h p => rfl
  right_inv p := by
    obtain ⟨⟨y,hy⟩,⟨p,hp⟩⟩ := p
    rfl

private lemma card_paths {u x : V} {i : ℕ} (hx : x ∈ layer G u i) :
    Fintype.card (WalkLength G x u i) = paths G u i x := by
  induction i generalizing x with
  | zero =>
    have he := ((mem_layer G).mp hx).2
    simp only [Nat.cast_zero,edist_eq_zero_iff] at he
    subst x
    let : Unique (WalkLength G u u 0) :=
      { default := ⟨Walk.nil,rfl⟩
        uniq := fun ⟨p,hp⟩ => Subtype.ext (Walk.length_eq_zero_iff.mp hp).eq_nil }
    exact Fintype.card_unique
  | succ i ih =>
    rw [Fintype.card_congr (walkLengthStep G hx),Fintype.card_sigma]
    change _ = ∑ y ∈ nbr G (layer G u i) x, paths G u i y
    calc
      _ = ∑ y : ↥(nbr G (layer G u i) x), paths G u i y :=
        sum_congr rfl (fun y _ => ih ((mem_nbr G).mp y.2).1)
      _ = _ := (sum_subtype (nbr G (layer G u i) x) (fun _ => Iff.rfl) (paths G u i)).symm

private lemma outerPaths_rev {u x : V} (hu : u ∈ active G) (hx : x ∈ layer G u 4) :
    outerPaths G u x = outerPaths G x u := by
  have hu' := layer_rev G hu hx
  rw [outerPaths,ite_eq_left hx,outerPaths,ite_eq_left hu',← card_paths G hx,← card_paths G hu']
  exact Fintype.card_congr (walkLengthReverse G x u 4)

private lemma Model210.six_direction_profile (C : Model210 G) {u v x : V}
    (hu : u ∉ sixRoots G) (huv : G.Adj u v) (hx : x ∈ doubleThird G v) :
    x ∈ layer G u 4 ∧ aCount G u x = 2 ∧ (directions G u x).card = 1 ∧
      v ∈ directions G u x := by
  have hu' := adj_active G huv
  have hD : (doubleThird G u).card = 0 :=
    Nat.eq_zero_of_not_pos (fun h => hu ((mem_sixRoots G).mpr (card_pos.mp h)))
  have hx₄ := C.from_six_direction G hu huv hx
  have hx' := layer4_outer G hx₄
  have hxd := C.double_reverse G hx
  have hxA := ((mem_layer G).mp (mem_filter.mp hx).1).1
  have hDx := le_antisymm (C.double_le G hxA) (card_pos.mpr ⟨v,hxd⟩)
  have hw := (outerPaths_rev G hu' hx₄).trans
    (two_parent_root_outer_paths G C.close C.regular C.size hxA
      hDx u (layer4_outer G (layer_rev G hu' hx₄)))
  have hv := (layer_one_adj G).mpr huv
  have hdir := (mem_directions_iff G).mpr ⟨hv,hx₄,(mem_filter.mp hx).1⟩
  have he := directions_card_defect G C (x := x) hu'
  have hp : 0 < ((layer G u 1).filter (fun v => x ∈ layer G u 4 ∧ x ∈ doubleThird G v)).card :=
    card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,hx₄,hx⟩⟩
  have hA := card_pos.mpr ⟨v,hdir⟩
  have ha := C.outer_no_double G hu' hD x hx'
  exact ⟨hx₄,by omega,by omega,hdir⟩

/-! ## Direction counts and the outer-layer defect -/

private def thirdDir (u v : V) : Finset V :=
  (layer G u 3).filter (fun x => 0 < branch G u v 2 x)

private def dirLoss (u v : V) : ℕ :=
  ∑ x ∈ thirdDir G u v, (nbr G (layer G u 3) x).card

private def dirOuter (u v : V) : Finset V :=
  (outer G u).filter (fun x => v ∈ directions G u x)

private def dirDouble (u v : V) : Finset V :=
  (doubleThird G v).filter (fun x => x ∈ layer G u 4)

private lemma Model210.branch_two_indicator (C : Model210 G) {u v x : V}
    (hu : u ∈ active G) (hD : (doubleThird G u).card = 0)
    (hv : v ∈ layer G u 1) (hx : x ∈ layer G u 3) :
    branch G u v 2 x = if x ∈ thirdDir G u v then 1 else 0 := by
  have hnx : x ∉ doubleThird G u := by simp [card_eq_zero.mp hD]
  have hp := C.third_unique G hx hnx
  have h := branch_sum G hu hx
  rw [paths_three_eq_parents G hu (C.shallow G hu),hp] at h
  have hb := (single_le_sum (f := fun w => branch G u w 2 x) (fun _ _ => Nat.zero_le _) hv).trans_eq h
  simp only [thirdDir,mem_filter,hx,true_and]
  split <;> omega

private lemma sum_branch_succ (u v : V) (i : ℕ) :
    (∑ x ∈ layer G u (i+2), branch G u v (i+1) x) =
      ∑ y ∈ layer G u (i+1), (nbr G (layer G u (i+2)) y).card * branch G u v i y :=
  weighted_swap G _ _ _

private lemma branch_total_shallow
    (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) (hm : 208 ≤ G.edgeFinset.card) {u v : V}
    (hv : v ∈ layer G u 1) :
    (∑ x ∈ layer G u 3, branch G u v 2 x) = 9 := by
  have hu := adj_active G ((layer_one_adj G).mp hv)
  obtain ⟨h₁,h₂,unique,_⟩ := shallow_layers G hf reg hm hu
  have hnext (i : ℕ) (hi : i < 2) (x : V) (hx : x ∈ layer G u (i+1)) :
      (nbr G (layer G u (i+2)) x).card = 3 := by
    have hw : within G u (i+1) = 0 := by interval_cases i <;> assumption
    have hd := (nbr_degree_partition G hx).trans (reg x ((mem_layer G).mp hx).1)
    rw [unique i hi x hx, sum_eq_zero_iff.mp hw x hx] at hd
    omega
  have h (i : ℕ) (hi : i < 2) :
      (∑ x ∈ layer G u (i+2), branch G u v (i+1) x) =
        3 * (∑ x ∈ layer G u (i+1), branch G u v i x) := by
    rw [sum_branch_succ G, mul_sum]
    exact sum_congr rfl (fun x hx => by rw [hnext i hi x hx])
  have hz : (∑ x ∈ layer G u 1, branch G u v 0 x) = 1 := by simp [branch,hv]
  exact (h 1 (by decide)).trans (by rw [h 0 (by decide),hz])

private lemma Model210.direction_total (C : Model210 G) {u v : V}
    (hv : v ∈ layer G u 1) (hD : (doubleThird G u).card = 0) :
    (dirOuter G u v).card + (dirDouble G u v).card + dirLoss G u v = 27 := by
  have hu := adj_active G ((layer_one_adj G).mp hv)
  have hnext (x : V) (hx : x ∈ layer G u 3) :
      (nbr G (layer G u 4) x).card + (nbr G (layer G u 3) x).card = 3 := by
    have hd := (nbr_degree_partition G hx).trans (C.regular x ((mem_layer G).mp hx).1)
    rw [C.third_unique G hx (by simp [card_eq_zero.mp hD])] at hd
    change 1 + (nbr G (layer G u 3) x).card + (nbr G (layer G u 4) x).card = 4 at hd
    omega
  have hloss : dirLoss G u v = ∑ x ∈ layer G u 3,
      (nbr G (layer G u 3) x).card * branch G u v 2 x := by
    rw [dirLoss,thirdDir,sum_filter]
    exact sum_congr rfl (fun x hx => by
      rw [C.branch_two_indicator G hu hD hv hx]
      simp only [thirdDir,mem_filter,hx,true_and]
      split <;> simp)
  have htot : (∑ x ∈ layer G u 4, branch G u v 3 x) + dirLoss G u v = 27 := by
    rw [sum_branch_succ G,hloss,← sum_add_distrib]
    calc
      _ = ∑ x ∈ layer G u 3, 3 * branch G u v 2 x := sum_congr rfl (fun x hx => by
        rw [← Nat.add_mul, hnext x hx])
      _ = _ := by rw [← mul_sum,branch_total_shallow G C.close C.regular (by have := C.size; omega) hv]; decide
  have h₁ : (layer G u 4).filter (fun x => v ∈ directions G u x) = dirOuter G u v := by
    ext x
    simp only [dirOuter,mem_filter]
    exact ⟨fun ⟨hx,hv⟩ => ⟨layer4_outer G hx,hv⟩,
      fun ⟨_,hv⟩ => ⟨((mem_directions_iff G).mp hv).2.1,hv⟩⟩
  have h₂ : (layer G u 4).filter (fun x => x ∈ doubleThird G v) = dirDouble G u v := by
    ext x
    simp [dirDouble,and_comm]
  rw [sum_congr rfl (fun x hx => C.branch_three G hv hx),sum_add_distrib,
      ← sum_filter, ← sum_filter,h₁,h₂] at htot
  simpa using htot

private lemma Model210.sum_dirLoss (C : Model210 G) {u : V} (hu : u ∈ active G)
    (hD : (doubleThird G u).card = 0) :
    (∑ v ∈ layer G u 1, dirLoss G u v) = within G u 3 := by
  simp only [dirLoss,thirdDir,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have hp : (∑ v ∈ layer G u 1, branch G u v 2 x) = 1 :=
    (branch_sum G hu hx).trans ((paths_three_eq_parents G hu (C.shallow G hu)).trans
      (C.third_unique G hx (by simp [card_eq_zero.mp hD])))
  calc
    _ = ∑ v ∈ layer G u 1, (nbr G (layer G u 3) x).card * branch G u v 2 x := by
      apply sum_congr rfl
      intro v hv
      rw [C.branch_two_indicator G hu hD hv hx]
      simp only [thirdDir,mem_filter,hx,true_and]
      split <;> simp
    _ = _ := by rw [← mul_sum,hp,mul_one]

private lemma Model210.dirLoss_le (C : Model210 G) {u v : V} (hv : v ∈ layer G u 1) :
    2 * dirLoss G u v ≤ within G u 3 := by
  let S := layer G u 3
  let T := thirdDir G u v
  have hno (x y : V) (hx : x ∈ T) (hy : y ∈ T) (hxy : G.Adj x y) : False := by
    obtain ⟨hx,hbx⟩ := mem_filter.mp hx
    obtain ⟨hy,hby⟩ := mem_filter.mp hy
    exact within_zero_adj G
      (layers_210 G C.close C.regular C.size ((mem_layer G).mp hv).1).2.1
      (branch_layer G hv hx hbx) (branch_layer G hv hy hby) hxy
  let I := fun x : V => if x ∈ T then 1 else 0
  have he : (∑ x ∈ S, I x * (nbr G S x).card) = dirLoss G u v := by
    simp only [I,ite_mul,one_mul,zero_mul,← sum_filter]
    congr 1
    ext x
    simp [T,S,thirdDir]
  calc
    _ = ∑ x ∈ S, ∑ y ∈ nbr G S x, (I x + I y) := by rw [sum_double_cover G,he]
    _ ≤ ∑ x ∈ S, ∑ _y ∈ nbr G S x, 1 := by
      apply sum_le_sum
      intro x hx
      apply sum_le_sum
      intro y hy
      unfold I
      split_ifs with hx' hy' hy' <;> try decide
      exact (hno x y hx' hy' ((mem_nbr G).mp hy).2).elim
    _ = _ := by simp [S,within]

private def internalCount (S : Finset V) : ℕ := ∑ x ∈ S, (nbr G S x).card

private def dirOverlap (u v : V) : ℕ := internalCount G (dirOuter G u v)

private lemma dir_weight (hf : ¬ Erdos934.HasFarEdges G 4) {u v : V} (hv : v ∈ layer G u 1) :
    2 * (∑ x ∈ dirOuter G u v, bCount G u x) =
      (∑ x ∈ outer G u, bCount G u x) + dirOverlap G u v := by
  let U := outer G u
  let T := dirOuter G u v
  let I := fun x : V => if v ∈ directions G u x then 1 else 0
  have ht : (∑ x ∈ U, I x*(nbr G U x).card) = ∑ x ∈ T, bCount G u x := by
    simp [I,T,dirOuter,U,bCount,ite_mul,← sum_filter]
  have ho : (∑ x ∈ U, ∑ y ∈ nbr G U x, I x*I y) = dirOverlap G u v := by
    unfold dirOverlap internalCount
    change _ = ∑ x ∈ T, (nbr G T x).card
    have he (x : V) : (∑ y ∈ nbr G U x, I x * I y) =
        if v ∈ directions G u x then (nbr G T x).card else 0 := by
      by_cases hx : v ∈ directions G u x
      · simp only [I,hx,ite_true,one_mul,← sum_filter]
        rw [sum_const,Nat.nsmul_eq_mul,mul_one]
        congr 1
        ext y
        simp [T,dirOuter,mem_nbr,U]; tauto
      · simp [I,hx]
    rw [sum_congr rfl (fun x _ => he x),← sum_filter]
    rfl
  have hterm (x y : V) (hx : x ∈ U) (hy : y ∈ nbr G U x) :
      I x + I y = 1 + I x*I y := by
    have hc := mem_union.mp (outer_cover G hf hx ((mem_nbr G).mp hy).1
      ((mem_nbr G).mp hy).2 hv)
    unfold I
    split_ifs <;> tauto
  rw [← ht,← sum_double_cover G U I, sum_congr rfl (fun x hx => sum_congr rfl (hterm x · hx ·))]
  calc
    _ = (∑ x ∈ U, (nbr G U x).card) + (∑ x ∈ U, ∑ y ∈ nbr G U x, I x * I y) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_one]
    _ = _ := by rw [ho]; rfl

private def sqDef (u x : V) : ℕ := 4 - aCount G u x * bCount G u x
private def dupDef (u x : V) : ℕ := (aCount G u x - (directions G u x).card) * bCount G u x

private lemma sum_ite_of_subset {α : Type*} [DecidableEq α] (S T : Finset α) (h : T ⊆ S)
    (f : α → ℕ) : (∑ x ∈ S, if x ∈ T then f x else 0) = ∑ x ∈ T, f x := by
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr h]

private lemma Model210.defect_budget (C : Model210 G) {u : V} (hu : u ∈ active G)
    (hD : (doubleThird G u).card = 0) :
    2*(∑ x ∈ outer G u, sqDef G u x) + 2*(∑ x ∈ outer G u, dupDef G u x) +
      (∑ v ∈ layer G u 1, dirOverlap G u v) + 4*within G u 3 = 16 := by
  let U := outer G u
  let L := layer G u 1
  have hL : L.card = 4 := by simp [L,layer_one,card_neighborFinset_eq_degree,C.regular u hu]
  have hsum := sum_congr (s₁ := L) rfl (fun v hv => dir_weight G C.close hv)
  rw [← mul_sum, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, hL] at hsum
  have h₁ : (∑ v ∈ L, ∑ x ∈ dirOuter G u v, bCount G u x) =
      ∑ x ∈ U, (directions G u x).card*bCount G u x := by
    simp only [dirOuter,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [sum_ite_of_subset L (directions G u x) (filter_subset _ _) (fun _ => bCount G u x)]
    simp
  rw [h₁] at hsum
  have hpt (x : V) (hx : x ∈ U) :
      sqDef G u x + dupDef G u x + (directions G u x).card*bCount G u x = 4 := by
    have ha := (directions_le G (x := x) hu).trans_eq (C.outer_no_double G hu hD x hx)
    unfold sqDef dupDef
    rw [add_assoc,← Nat.add_mul, Nat.sub_add_cancel ha,
      Nat.sub_add_cancel (outer_product_eq_four (outer_ab G C.regular hx)).1]
  have ht := sum_congr (s₁ := U) rfl hpt
  rw [sum_add_distrib, sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at ht
  obtain ⟨hn,_,hb⟩ := outer_stats_210 G C.close C.regular C.size hu
  change U.card = 52 + (doubleThird G u).card at hn
  change (∑ x ∈ U, bCount G u x) = 100 + 8*(doubleThird G u).card + within G u 3 at hb
  rw [hD] at hn hb
  change 2*(∑ x ∈ U, sqDef G u x) + 2*(∑ x ∈ U, dupDef G u x) +
    (∑ v ∈ L, dirOverlap G u v) + 4*within G u 3 = 16
  change 2*(∑ x ∈ U, (directions G u x).card * bCount G u x) =
    4*(∑ x ∈ U, bCount G u x) + (∑ v ∈ L, dirOverlap G u v) at hsum
  omega

private def byParents (u : V) (S : Finset V) (i : ℕ) : Finset V :=
  S.filter (fun x => aCount G u x = i)

private lemma parent_counting (reg : ∀ x ∈ active G, G.degree x = 4)
    {u : V} (pos : ∀ x ∈ outer G u, 0 < aCount G u x) {S : Finset V} (hS : S ⊆ outer G u) :
    let n := fun i => (byParents G u S i).card
    (∑ x ∈ S, aCount G u x) + n 1 = 2*S.card + n 3 + 2*n 4 ∧
    (∑ x ∈ S, sqDef G u x) = n 1 + n 3 + 4*n 4 ∧
    (∑ x ∈ S, bCount G u x) + n 3 + 2*n 4 = 2*S.card + n 1 := by
  dsimp only
  let a := aCount G u
  let b := bCount G u
  let I := fun i x => if a x = i then 1 else 0
  have ht (x : V) (hx : x ∈ S) :
      a x + I 1 x = 2 + I 3 x + 2*I 4 x ∧
      sqDef G u x = I 1 x + I 3 x + 4*I 4 x ∧
      b x + I 3 x + 2*I 4 x = 2 + I 1 x := by
    have hp := pos x (hS hx)
    have hab := outer_ab G reg (hS hx)
    change 0 < a x at hp
    change a x + b x = 4 at hab
    have ha : a x ≤ 4 := by omega
    change _ ∧ 4 - a x*b x = _ ∧ _
    interval_cases he : a x <;> simp [I,he] <;> omega
  have hs (i : ℕ) : (∑ x ∈ S, I i x) = (byParents G u S i).card := by
    simp [I,a,byParents]
  have h₁ := sum_congr (s₁ := S) rfl (fun x hx => (ht x hx).1)
  have h₂ := sum_congr (s₁ := S) rfl (fun x hx => (ht x hx).2.1)
  have h₃ := sum_congr (s₁ := S) rfl (fun x hx => (ht x hx).2.2)
  simp only [sum_add_distrib, ← mul_sum, hs, sum_const, Nat.nsmul_eq_mul] at h₁ h₂ h₃
  exact ⟨by simpa [a,Nat.mul_comm 2] using h₁,h₂,by simpa [b,Nat.mul_comm 2] using h₃⟩

private lemma Model210.parent_counting (C : Model210 G) {u : V} (hu : u ∈ active G)
    (hD : (doubleThird G u).card = 0) {S : Finset V} (hS : S ⊆ outer G u) :
    let n := fun i => (byParents G u S i).card
    (∑ x ∈ S, aCount G u x) + n 1 = 2*S.card + n 3 + 2*n 4 ∧
    (∑ x ∈ S, sqDef G u x) = n 1 + n 3 + 4*n 4 ∧
    (∑ x ∈ S, bCount G u x) + n 3 + 2*n 4 = 2*S.card + n 1 :=
  H44.parent_counting G C.regular (fun _ => C.outer_pos G hu hD) hS

private lemma Model210.dirOverlap_zero (_C : Model210 G) {u : V}
    (hz : (∑ v ∈ layer G u 1, dirOverlap G u v) = 0)
    {x y : V} (hx : x ∈ outer G u) (hy : y ∈ outer G u) (hxy : G.Adj x y) :
    Disjoint (directions G u x) (directions G u y) := by
  apply Finset.disjoint_left.mpr
  intro v hvx hvy
  have hv := (mem_filter.mp hvx).1
  have ht := sum_eq_zero_iff.mp hz v hv
  have hxt : x ∈ dirOuter G u v := mem_filter.mpr ⟨hx,hvx⟩
  have hyt : y ∈ dirOuter G u v := mem_filter.mpr ⟨hy,hvy⟩
  have he : (nbr G (dirOuter G u v) x).card = 0 := sum_eq_zero_iff.mp ht x hxt
  exact notMem_empty y (card_eq_zero.mp he ▸ (mem_nbr G).mpr ⟨hyt,hxy⟩)

private lemma Model210.outer_complement_count (C : Model210 G) {u x y : V}
    (hu : u ∈ active G) (hx : x ∈ outer G u) (hy : y ∈ outer G u) (hxy : G.Adj x y)
    (hdir : Disjoint (directions G u x) (directions G u y)) :
    (directions G u x).card + (directions G u y).card = 4 := by
  have he : directions G u x ∪ directions G u y = layer G u 1 :=
    Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
      (outer_cover G C.close hx hy hxy)
  rw [← card_union_of_disjoint hdir,he,layer_one,card_neighborFinset_eq_degree,C.regular u hu]

private def dupDirs (u x : V) : Finset V :=
  (layer G u 1).filter (fun v => x ∈ layer G u 4 ∧ x ∈ doubleThird G v)

private lemma Model210.dirDouble_card (C : Model210 G) {u v : V}
    (hu : u ∉ sixRoots G) (hv : v ∈ layer G u 1) :
    (dirDouble G u v).card = if v ∈ sixRoots G then 1 else 0 := by
  by_cases h : v ∈ sixRoots G
  · simp only [h,ite_true]
    obtain ⟨x,hx⟩ := (mem_sixRoots G).mp h
    exact le_antisymm ((card_le_card (filter_subset _ _)).trans
      (C.double_le G ((mem_layer G).mp hv).1))
      (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,C.from_six_direction G hu ((layer_one_adj G).mp hv) hx⟩⟩)
  · simp only [h,ite_false]
    apply Nat.eq_zero_of_not_pos
    rintro hc
    obtain ⟨x,hx⟩ := card_pos.mp hc
    exact h ((mem_sixRoots G).mpr ⟨x,(mem_filter.mp hx).1⟩)

private lemma Model210.dup_profile (C : Model210 G) {u x : V}
    (hu : u ∈ active G) (hD : (doubleThird G u).card = 0) (hx : x ∈ outer G u) :
    aCount G u x = (directions G u x).card + (dupDirs G u x).card ∧
    ((dupDirs G u x).Nonempty → aCount G u x = 2 ∧ (directions G u x).card = 1 ∧
      (dupDirs G u x).card = 1) := by
  have hu' : u ∉ sixRoots G := fun hs => by
    have := card_pos.mpr ((mem_sixRoots G).mp hs)
    omega
  have he := directions_card_defect G C (x := x) hu
  rw [C.outer_no_double G hu hD x hx] at he
  change aCount G u x = (directions G u x).card + (dupDirs G u x).card at he
  refine ⟨he,?_⟩
  rintro ⟨v,hv⟩
  obtain ⟨hv,_,hx'⟩ := mem_filter.mp hv
  obtain ⟨_,ha,hA,_⟩ := C.six_direction_profile G hu' ((layer_one_adj G).mp hv) hx'
  exact ⟨ha,hA,by omega⟩

private lemma Model210.dirDouble_total (C : Model210 G) {u : V} (hu : u ∉ sixRoots G) :
    (∑ v ∈ layer G u 1, (dirDouble G u v).card) = (nbr G (sixRoots G) u).card := by
  rw [sum_congr rfl (fun v hv => C.dirDouble_card G hu hv),← sum_filter,sum_const,
    Nat.nsmul_eq_mul,mul_one]
  congr 1
  ext v
  simp [mem_nbr,layer_one_adj,and_comm]

private lemma Model210.dup_card_sum (C : Model210 G) {u : V} (hu : u ∉ sixRoots G) :
    (∑ x ∈ outer G u, (dupDirs G u x).card) = (nbr G (sixRoots G) u).card := by
  have he : (∑ x ∈ outer G u, (dupDirs G u x).card) =
      ∑ v ∈ layer G u 1, (dirDouble G u v).card := by
    simp only [dupDirs,dirDouble,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [← sum_filter,← sum_filter]
    congr 1
    ext x
    simp only [mem_filter]
    exact ⟨fun ⟨_,hx,hx'⟩ => ⟨hx',hx⟩,fun ⟨hx',hx⟩ => ⟨layer4_outer G hx,hx,hx'⟩⟩
  exact he.trans (C.dirDouble_total G hu)

private lemma Model210.dup_def_sum (C : Model210 G) {u : V}
    (hu : u ∈ active G) (hD : (doubleThird G u).card = 0) :
    (∑ x ∈ outer G u, dupDef G u x) = 2*(nbr G (sixRoots G) u).card := by
  have hu' : u ∉ sixRoots G := fun hs => by
    have := card_pos.mpr ((mem_sixRoots G).mp hs)
    omega
  rw [← C.dup_card_sum G hu',mul_sum]
  apply sum_congr rfl
  intro x hx
  obtain ⟨he,h⟩ := C.dup_profile G hu hD hx
  by_cases hn : (dupDirs G u x).Nonempty
  · obtain ⟨ha,hA,hD'⟩ := h hn
    have hb := outer_ab G C.regular hx
    have hb' : bCount G u x = 2 := by omega
    simp [dupDef,ha,hA,hD',hb']
  · have hz : (dupDirs G u x).card = 0 := Nat.eq_zero_of_not_pos (hn ∘ card_pos.mp)
    simp [dupDef,hz,show aCount G u x = (directions G u x).card by omega]

private lemma Model210.h_positive_no_double (C : Model210 G) {u : V} (hH : 0 < within G u 3) :
    (doubleThird G u).card = 0 := by
  exact Nat.eq_zero_of_not_pos (fun h => Nat.ne_of_gt hH (C.double_independent G (card_pos.mp h)))

omit [DecidableEq V] in
private lemma byParents_mono {u : V} {S T : Finset V} (h : S ⊆ T) (i : ℕ) :
    (byParents G u S i).card ≤ (byParents G u T i).card :=
  card_le_card (filter_subset_filter _ h)

private lemma Model210.h_positive_no_six_neighbor (C : Model210 G) {u : V}
    (hu : u ∈ active G) (hH : 0 < within G u 3) : (nbr G (sixRoots G) u).card = 0 := by
  let k := (nbr G (sixRoots G) u).card
  let U := outer G u
  let n := fun i => (byParents G u U i).card
  have hD := C.h_positive_no_double G hH
  have hu' : u ∉ sixRoots G := fun hs => by
    have := card_pos.mpr ((mem_sixRoots G).mp hs)
    omega
  have hd := C.defect_budget G hu hD
  rw [C.dup_def_sum G hu hD] at hd
  change 2*(∑ x ∈ U, sqDef G u x) + 2*(2*k) + _ + _ = _ at hd
  have hcases := C.h_cases G hu
  change k = 0
  by_contra hk
  have hH' : within G u 3 = 2 := by omega
  obtain ⟨hN,hA,hB⟩ := outer_stats_210 G C.close C.regular C.size hu
  change U.card = 52 + (doubleThird G u).card at hN
  change (∑ x ∈ U, aCount G u x) + 4*(doubleThird G u).card + within G u 3 = 108 at hA
  change (∑ x ∈ U, bCount G u x) = 100 + 8*(doubleThird G u).card + within G u 3 at hB
  obtain ⟨hp,hsq,_⟩ := C.parent_counting G hu hD (Subset.rfl : U ⊆ U)
  change (∑ x ∈ U, aCount G u x) + n 1 = 2*U.card + n 3 + 2*n 4 at hp
  change (∑ x ∈ U, sqDef G u x) = n 1 + n 3 + 4*n 4 at hsq
  rw [hD] at hN hA hB
  have h1 : n 1 = 0 := by omega
  have h3 : n 3 = 2 := by omega
  have h4 : n 4 = 0 := by omega
  have hz : (∑ v ∈ layer G u 1, dirOverlap G u v) = 0 := by omega
  have hk' : k = 1 := by omega
  have hloss := C.sum_dirLoss G hu hD
  have hs : ∃ v ∈ layer G u 1, dirLoss G u v = 0 ∧ v ∉ sixRoots G := by
    by_contra! h
    let f := fun v => if v ∈ sixRoots G then 1 else 0
    have hf : (∑ v ∈ layer G u 1, f v) = k := by
      rw [show (∑ v ∈ layer G u 1, f v) =
          (((layer G u 1).filter (fun v => v ∈ sixRoots G))).card by simp [f,filter_mem_eq_inter]]
      congr 1
      ext v
      simp only [mem_filter,layer_one_adj,mem_nbr,and_comm]
    have hle : (∑ v ∈ layer G u 1, 1) ≤ ∑ v ∈ layer G u 1, (dirLoss G u v + f v) := by
      apply sum_le_sum
      intro v hv
      specialize h v hv
      by_cases hv' : v ∈ sixRoots G
      · simp [f,hv']
      · have hp : 1 ≤ dirLoss G u v := by by_contra! ht; exact hv' (h (by omega))
        simp [f,hv',hp]
    rw [sum_add_distrib,hloss,hf,sum_const,Nat.nsmul_eq_mul,mul_one,layer_one,
      card_neighborFinset_eq_degree,C.regular u hu] at hle
    omega
  obtain ⟨v,hv,hl,hv'⟩ := hs
  have ht := C.direction_total G hv hD
  rw [C.dirDouble_card G hu' hv,ite_eq_right hv',hl] at ht
  have hw := dir_weight G C.close hv
  rw [sum_eq_zero_iff.mp hz v hv] at hw
  obtain ⟨_,_,hv₁⟩ := C.parent_counting G hu hD (filter_subset _ _ : dirOuter G u v ⊆ U)
  have hvc (i : ℕ) : (byParents G u (dirOuter G u v) i).card ≤ n i :=
    byParents_mono G (filter_subset _ _) i
  have hv3 := hvc 3
  have hv4 := hvc 4
  change 2*(∑ x ∈ dirOuter G u v, bCount G u x) = (∑ x ∈ U, bCount G u x) + 0 at hw
  change (∑ x ∈ dirOuter G u v, bCount G u x) + (byParents G u (dirOuter G u v) 3).card +
    2*(byParents G u (dirOuter G u v) 4).card =
      2*(dirOuter G u v).card + (byParents G u (dirOuter G u v) 1).card at hv₁
  omega

private lemma Model210.h_positive_directions (C : Model210 G) {u x : V}
    (hu : u ∈ active G) (hH : 0 < within G u 3) (hx : x ∈ outer G u) :
    (directions G u x).card = aCount G u x := by
  have hd := C.h_positive_no_double G hH
  have he := (C.dup_profile G hu hd hx).1
  have hN := C.h_positive_no_six_neighbor G hu hH
  have hzero : (dupDirs G u x).card = 0 := by
    apply Nat.eq_zero_of_not_pos
    rintro h
    obtain ⟨v,hv⟩ := card_pos.mp h
    obtain ⟨hv,_,hx'⟩ := mem_filter.mp hv
    have hn : v ∈ nbr G (sixRoots G) u :=
      (mem_nbr G).mpr ⟨(mem_sixRoots G).mpr ⟨x,hx'⟩,(layer_one_adj G).mp hv⟩
    exact Nat.ne_of_gt (card_pos.mpr ⟨v,hn⟩) hN
  omega

private lemma Model210.h_positive_total (C : Model210 G) {u v : V}
    (hv : v ∈ layer G u 1) (hH : 0 < within G u 3) :
    (dirOuter G u v).card + dirLoss G u v = 27 := by
  have huv := (layer_one_adj G).mp hv
  have hN := C.h_positive_no_six_neighbor G (adj_active G huv) hH
  have hv' : v ∉ sixRoots G := fun h =>
    Nat.ne_of_gt (card_pos.mpr ⟨v,(mem_nbr G).mpr ⟨h,huv⟩⟩) hN
  have hu' : u ∉ sixRoots G := fun h =>
    Nat.ne_of_gt hH (C.double_independent G ((mem_sixRoots G).mp h))
  have ht := C.direction_total G hv (C.h_positive_no_double G hH)
  rw [C.dirDouble_card G hu' hv,ite_eq_right hv',add_zero] at ht
  exact ht

private lemma Model210.h_four_dir (C : Model210 G) {u v : V}
    (hv : v ∈ layer G u 1) (hH : within G u 3 = 4) :
    dirLoss G u v = 1 ∧ dirOverlap G u v = 0 := by
  have hu := adj_active G ((layer_one_adj G).mp hv)
  have hp : 0 < within G u 3 := by omega
  have hd := C.h_positive_no_double G hp
  have hb := C.defect_budget G hu hd
  have hs : (∑ x ∈ outer G u, sqDef G u x) = 0 := by omega
  have ho : (∑ v ∈ layer G u 1, dirOverlap G u v) = 0 := by omega
  have hvo := sum_eq_zero_iff.mp ho v hv
  have he (x : V) (hx : x ∈ outer G u) : bCount G u x = 2 := by
    have hz := sum_eq_zero_iff.mp hs x hx
    have hprod := outer_product_eq_four (outer_ab G C.regular hx)
    have ha := hprod.2 (by unfold sqDef at hz; omega)
    have h := outer_ab G C.regular hx
    omega
  obtain ⟨_,_,ht⟩ := outer_stats_210 G C.close C.regular C.size hu
  change (∑ x ∈ outer G u, bCount G u x) = 100 + 8*(doubleThird G u).card + within G u 3 at ht
  rw [hd,hH] at ht
  have hdir := dir_weight G C.close hv
  rw [hvo,ht,sum_congr rfl (fun x (hx : x ∈ dirOuter G u v) => he x (mem_filter.mp hx).1),sum_const,
    Nat.nsmul_eq_mul] at hdir
  have htot := C.h_positive_total G hv hp
  exact ⟨by omega,hvo⟩

private lemma Model210.h_two_profile (C : Model210 G) {u : V}
    (hu : u ∈ active G) (hH : within G u 3 = 2) :
    let U := outer G u
    (byParents G u U 1).card = 0 ∧ (byParents G u U 3).card = 2 ∧
      (byParents G u U 4).card = 0 := by
  dsimp only
  let U := outer G u
  let n := fun i => (byParents G u U i).card
  have hpos : 0 < within G u 3 := by omega
  have hd := C.h_positive_no_double G hpos
  have hb := C.defect_budget G hu hd
  change 2*(∑ x ∈ U, sqDef G u x) + _ + _ + _ = _ at hb
  obtain ⟨hN,hA,hB⟩ := outer_stats_210 G C.close C.regular C.size hu
  change U.card = 52 + (doubleThird G u).card at hN
  change (∑ x ∈ U, aCount G u x) + 4*(doubleThird G u).card + within G u 3 = 108 at hA
  change (∑ x ∈ U, bCount G u x) = 100 + 8*(doubleThird G u).card + within G u 3 at hB
  rw [hd,hH] at hA hB
  rw [hd] at hN
  obtain ⟨hp,hsq,_⟩ := C.parent_counting G hu hd (Subset.rfl : U ⊆ U)
  change (∑ x ∈ U, aCount G u x) + n 1 = 2*U.card + n 3 + 2*n 4 at hp
  change (∑ x ∈ U, sqDef G u x) = n 1 + n 3 + 4*n 4 at hsq
  change n 1 = 0 ∧ n 3 = 2 ∧ n 4 = 0
  have cases : (n 1 = 0 ∧ n 3 = 2 ∧ n 4 = 0) ∨
      (n 1 = 0 ∧ n 3 = 0 ∧ n 4 = 1) ∨ (n 1 = 1 ∧ n 3 = 3 ∧ n 4 = 0) := by omega
  rcases cases with h | ⟨h1,h3,h4⟩ | ⟨h1,h3,h4⟩
  · exact h
  · exfalso
    have hov : (∑ v ∈ layer G u 1, dirOverlap G u v) = 0 := by omega
    have hl : (layer G u 1).card = 4 := by rw [layer_one,card_neighborFinset_eq_degree,C.regular u hu]
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (layer G u 1).card by omega)
    have hw := dir_weight G C.close hv
    rw [sum_eq_zero_iff.mp hov v hv,hB] at hw
    obtain ⟨_,_,he⟩ := C.parent_counting G hu hd (filter_subset _ _ : dirOuter G u v ⊆ U)
    have hsub (i : ℕ) : (byParents G u (dirOuter G u v) i).card ≤ n i :=
      byParents_mono G (filter_subset _ _) i
    have ht₁ := hsub 1
    have ht₃ := hsub 3
    change (∑ x ∈ dirOuter G u v, bCount G u x) + (byParents G u (dirOuter G u v) 3).card +
      2*(byParents G u (dirOuter G u v) 4).card =
        2*(dirOuter G u v).card + (byParents G u (dirOuter G u v) 1).card at he
    omega
  · exfalso
    have hov : (∑ v ∈ layer G u 1, dirOverlap G u v) = 0 := by omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (byParents G u U 1).card by change 0 < n 1; omega)
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    change aCount G u x = 1 at ha
    have hAx := (C.h_positive_directions G hu hpos hx).trans ha
    obtain ⟨v,hvx⟩ := card_pos.mp (show 0 < (directions G u x).card by omega)
    have hv := (mem_filter.mp hvx).1
    have hby : nbr G U x = byParents G u U 3 := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
        have hdis := C.dirOverlap_zero G hov hx hy hxy
        have hC := C.outer_complement_count G hu hx hy hxy hdis
        have hAy := C.h_positive_directions G hu hpos hy
        exact mem_filter.mpr ⟨hy,show aCount G u y = 3 by omega⟩
      · have hbx := outer_ab G C.regular hx
        change n 3 ≤ bCount G u x
        omega
    have h3v : (byParents G u (dirOuter G u v) 3).card = 0 := by
      apply Nat.eq_zero_of_not_pos
      rintro h
      obtain ⟨y,hy⟩ := card_pos.mp h
      obtain ⟨hy,hay⟩ := mem_filter.mp hy
      obtain ⟨hy,hvy⟩ := mem_filter.mp hy
      have hy' : y ∈ nbr G U x := hby ▸ mem_filter.mpr ⟨hy,hay⟩
      have hdis := C.dirOverlap_zero G hov hx hy ((mem_nbr G).mp hy').2
      exact Finset.disjoint_left.mp hdis hvx hvy
    have h4v : (byParents G u (dirOuter G u v) 4).card ≤ n 4 :=
      byParents_mono G (filter_subset _ _) 4
    have hw := dir_weight G C.close hv
    rw [sum_eq_zero_iff.mp hov v hv,hB] at hw
    obtain ⟨_,_,he⟩ := C.parent_counting G hu hd (filter_subset _ _ : dirOuter G u v ⊆ U)
    change (∑ x ∈ dirOuter G u v, bCount G u x) + (byParents G u (dirOuter G u v) 3).card +
      2*(byParents G u (dirOuter G u v) 4).card =
        2*(dirOuter G u v).card + (byParents G u (dirOuter G u v) 1).card at he
    have ht := C.h_positive_total G hv hpos
    have hl := C.dirLoss_le G hv
    omega

private lemma direction_parent_sum (u : V) (i : ℕ) :
    (∑ v ∈ layer G u 1, (byParents G u (dirOuter G u v) i).card) =
      ∑ x ∈ byParents G u (outer G u) i, (directions G u x).card := by
  have he (v : V) : byParents G u (dirOuter G u v) i =
      (byParents G u (outer G u) i).filter (fun x => v ∈ directions G u x) := by
    ext x
    simp [byParents,dirOuter]; tauto
  rw [sum_congr rfl (fun v _ => congrArg card (he v))]
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_ite_of_subset _ (directions G u x) (filter_subset _ _) (fun _ => 1)]

private lemma Model210.h_two_dir (C : Model210 G) {u v : V}
    (hv : v ∈ layer G u 1) (hH : within G u 3 = 2) :
    dirLoss G u v ≤ 1 ∧ dirOverlap G u v = 2*(1-dirLoss G u v) := by
  let U := outer G u
  let L := layer G u 1
  let T := fun w => dirOuter G u w
  let c := fun w => (byParents G u (T w) 3).card
  let b := dirLoss G u
  let o := dirOverlap G u
  have hu := adj_active G ((layer_one_adj G).mp hv)
  have hpos : 0 < within G u 3 := by omega
  have hd := C.h_positive_no_double G hpos
  have ⟨h1,h3,h4⟩ := C.h_two_profile G hu hH
  obtain ⟨_,_,hB⟩ := outer_stats_210 G C.close C.regular C.size hu
  change (∑ x ∈ U, bCount G u x) = 100 + 8*(doubleThird G u).card + within G u 3 at hB
  rw [hd,hH] at hB
  have hw (w : V) (hw : w ∈ L) : o w + 4*b w + 2*c w = 6 := by
    have hg := dir_weight G C.close hw
    change 2*(∑ x ∈ T w, bCount G u x) = (∑ x ∈ U, bCount G u x) + o w at hg
    have ht := C.h_positive_total G hw hpos
    change (T w).card + b w = 27 at ht
    obtain ⟨_,_,he⟩ := C.parent_counting G hu hd (filter_subset _ _ : T w ⊆ U)
    change (∑ x ∈ T w, bCount G u x) + c w + 2*(byParents G u (T w) 4).card =
      2*(T w).card + (byParents G u (T w) 1).card at he
    have hsub (i : ℕ) : (byParents G u (T w) i).card ≤ (byParents G u U i).card :=
      byParents_mono G (filter_subset _ _) i
    have hsub₁ := (hsub 1).trans_eq h1
    have hsub₄ := (hsub 4).trans_eq h4
    omega
  have hl (w : V) (hw : w ∈ L) : b w ≤ 1 := by
    have hh := C.dirLoss_le G hw
    change 2*b w ≤ within G u 3 at hh
    omega
  have hi (w : V) (hw' : w ∈ L) : c w + b w ≤ 2 := by
    have hh := hw w hw'
    have hn := hl w hw'
    have hc : c w ≤ 2 := (byParents_mono G (filter_subset _ _ : T w ⊆ U) 3).trans_eq h3
    omega
  have hc : (∑ w ∈ L, c w) = 6 := by
    change (∑ w ∈ layer G u 1, (byParents G u (dirOuter G u w) 3).card) = 6
    rw [direction_parent_sum G]
    rw [sum_congr rfl (fun x (hx : x ∈ byParents G u (outer G u) 3) =>
      (C.h_positive_directions G hu hpos (mem_filter.mp hx).1).trans (mem_filter.mp hx).2),
      sum_const,Nat.nsmul_eq_mul,h3]
  have hb : (∑ w ∈ L, b w) = 2 := (C.sum_dirLoss G hu hd).trans hH
  have hL : L.card = 4 := by simp [L,layer_one,card_neighborFinset_eq_degree,C.regular u hu]
  have hs : (∑ w ∈ L, (c w + b w)) = ∑ _w ∈ L, 2 := by
    rw [sum_add_distrib,hc,hb,sum_const,Nat.nsmul_eq_mul,hL]
  have he := (sum_eq_sum_iff_of_le hi).mp hs v hv
  have hv' := hw v hv
  have hv'' := hl v hv
  change b v ≤ 1 ∧ o v = 2*(1-b v)
  omega

/-! ## Seven-cycles and transfer between adjacent roots -/

private lemma Model210.third_dir_of_chain (C : Model210 G) {u a b x : V}
    (e₀ : G.Adj u a) (e₁ : G.Adj a b) (e₂ : G.Adj b x)
    (h₀ : u ≠ b) (h₁ : a ≠ x) : x ∈ thirdDir G u a := by
  obtain ⟨ha,_,hx⟩ := C.three G e₀ e₁ e₂ h₀ h₁
  have hx' := two_steps_210 G C.close C.regular C.size e₁ e₂ h₁
  exact mem_filter.mpr ⟨hx,by rw [branch_eq_paths G ha hx hx']; exact paths_pos G hx'⟩

private lemma Model210.third_dir_nonempty (C : Model210 G) {u x : V}
    (hx : x ∈ layer G u 3) : ∃ v ∈ layer G u 1, x ∈ thirdDir G u v := by
  obtain ⟨b,hb⟩ := parent G hx
  obtain ⟨hb,hxb⟩ := (mem_nbr G).mp hb
  obtain ⟨a,ha⟩ := parent G hb
  obtain ⟨ha,hba⟩ := (mem_nbr G).mp ha
  have hua := (layer_one_adj G).mp ha
  have h₀ : u ∈ layer G u 0 := (mem_layer G).mpr ⟨adj_active G hua,edist_self⟩
  exact ⟨a,ha,C.third_dir_of_chain G hua hba.symm hxb.symm
    (layer_ne G (by decide) h₀ hb) (layer_ne G (by decide) ha hx)⟩

private lemma Model210.third_dir_independent (C : Model210 G) {u v x y : V}
    (hv : v ∈ layer G u 1) (hx : x ∈ thirdDir G u v) (hy : y ∈ thirdDir G u v)
    (hxy : G.Adj x y) : False :=
  within_zero_adj G (layers_210 G C.close C.regular C.size ((mem_layer G).mp hv).1).2.1
    (branch_layer G hv (mem_filter.mp hx).1 (mem_filter.mp hx).2)
    (branch_layer G hv (mem_filter.mp hy).1 (mem_filter.mp hy).2) hxy

private lemma Model210.dirLoss_at_most_one (C : Model210 G) {u v : V}
    (hv : v ∈ layer G u 1) : dirLoss G u v ≤ 1 := by
  rcases C.h_cases G (adj_active G ((layer_one_adj G).mp hv)) with h | h | h
  · have := C.dirLoss_le G hv
    omega
  · exact (C.h_two_dir G hv h).1
  · exact (C.h_four_dir G hv h).1.le

private lemma Model210.third_internal_degree_le_one (C : Model210 G) {u x : V}
    (hx : x ∈ layer G u 3) : (nbr G (layer G u 3) x).card ≤ 1 := by
  obtain ⟨v,hv,hx'⟩ := C.third_dir_nonempty G hx
  exact (single_le_sum (f := fun y => (nbr G (layer G u 3) y).card)
    (fun _ _ => Nat.zero_le _) hx').trans (C.dirLoss_at_most_one G hv)

private abbrev Cycle7 := IndexedCycle G 7

private lemma Model210.cycle7_layers (C : Model210 G) (c : Cycle7 G) :
    c.1 1 ∈ layer G (c.1 0) 1 ∧ c.1 2 ∈ layer G (c.1 0) 2 ∧
    c.1 3 ∈ layer G (c.1 0) 3 ∧ c.1 4 ∈ layer G (c.1 0) 3 ∧
    c.1 5 ∈ layer G (c.1 0) 2 ∧ c.1 6 ∈ layer G (c.1 0) 1 := by
  have ⟨ha,hb,hc⟩ := C.three G (c.2.2 0) (c.2.2 1) (c.2.2 2)
    (c.2.1.ne (by decide)) (c.2.1.ne (by decide))
  have ⟨hf,he,hd⟩ := C.three G (c.2.2 6).symm (c.2.2 5).symm (c.2.2 4).symm
    (c.2.1.ne (by decide)) (c.2.1.ne (by decide))
  exact ⟨ha,hb,hc,hd,he,hf⟩

private lemma Model210.cycle7_of_edge (C : Model210 G) {u x y : V}
    (hx : x ∈ layer G u 3) (hy : y ∈ layer G u 3) (hxy : G.Adj x y) :
    ∃ c : Cycle7 G, c.1 0 = u ∧ c.1 3 = x ∧ c.1 4 = y := by
  obtain ⟨b,hb⟩ := parent G hx
  obtain ⟨e,he⟩ := parent G hy
  obtain ⟨hb,hxb⟩ := (mem_nbr G).mp hb
  obtain ⟨he,hye⟩ := (mem_nbr G).mp he
  obtain ⟨a,ha⟩ := parent G hb
  obtain ⟨d,hd⟩ := parent G he
  obtain ⟨ha,hba⟩ := (mem_nbr G).mp ha
  obtain ⟨hd,hed⟩ := (mem_nbr G).mp hd
  have hua := (layer_one_adj G).mp ha
  have hud := (layer_one_adj G).mp hd
  have hu := adj_active G hua
  have h₀ : u ∈ layer G u 0 := (mem_layer G).mpr ⟨hu,edist_self⟩
  have hxa := C.third_dir_of_chain G hua hba.symm hxb.symm
    (layer_ne G (by decide) h₀ hb) (layer_ne G (by decide) ha hx)
  have hyd := C.third_dir_of_chain G hud hed.symm hye.symm
    (layer_ne G (by decide) h₀ he) (layer_ne G (by decide) hd hy)
  have had : a ≠ d := fun h => C.third_dir_independent G ha hxa (h ▸ hyd) hxy
  have hbe : b ≠ e := by
    intro h
    have he' : G.Adj b d := h ▸ hed
    exact had (parent_ident G (C.shallow G hu 1 (by decide) b hb) ha hd hba he')
  let q : ZMod 7 → V := ![u,a,b,x,y,e,d]
  let depth : ZMod 7 → ℕ := ![0,1,2,3,3,2,1]
  have hlevel (i : ZMod 7) : q i ∈ layer G u (depth i) := by fin_cases i <;> assumption
  have hinj : Function.Injective q := by
    intro i j hij
    have hdepth : depth i = depth j := by
      by_contra h
      exact layer_ne G h (hlevel i) (hlevel j) hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals try solve | exfalso; exact had hij | exfalso; exact had hij.symm
    all_goals try solve | exfalso; exact hbe hij | exfalso; exact hbe hij.symm
    all_goals try solve | exfalso; exact hxy.ne hij | exfalso; exact hxy.ne hij.symm
    all_goals exfalso; revert hdepth; decide
  have hax := hba.symm
  have hbx := hxb.symm
  have hdu := hud.symm
  have hadj (i : ZMod 7) : G.Adj (q i) (q (i+1)) := by fin_cases i <;> assumption
  exact ⟨⟨q,hinj,hadj⟩,rfl,rfl,rfl⟩

private lemma Model210.cycle7_loss_pos (C : Model210 G) (c : Cycle7 G) :
    0 < dirLoss G (c.1 0) (c.1 1) := by
  have h := C.third_dir_of_chain G (c.2.2 0) (c.2.2 1) (c.2.2 2)
    (c.2.1.ne (by decide)) (c.2.1.ne (by decide))
  have hy := (C.cycle7_layers G c).2.2.2.1
  exact (card_pos.mpr ⟨c.1 4,(mem_nbr G).mpr ⟨hy,c.2.2 3⟩⟩).trans_le
    (single_le_sum (f := fun x => (nbr G (layer G (c.1 0) 3) x).card)
      (fun _ _ => Nat.zero_le _) h)

private lemma Model210.dirLoss_cycle (C : Model210 G) {u v : V}
    (hv : v ∈ layer G u 1) (hl : 0 < dirLoss G u v) :
    ∃ c : Cycle7 G, c.1 0 = u ∧ c.1 1 = v := by
  have he : ∃ x ∈ thirdDir G u v, 0 < (nbr G (layer G u 3) x).card := by
    by_contra! hh
    exact Nat.ne_of_gt hl (sum_eq_zero (fun x hx => Nat.eq_zero_of_le_zero (hh x hx)))
  obtain ⟨x,hx,hp⟩ := he
  obtain ⟨y,hy⟩ := card_pos.mp hp
  obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
  obtain ⟨c,hc,hcx,hcy⟩ := C.cycle7_of_edge G (mem_filter.mp hx).1 hy hxy
  have h₁ := C.third_dir_of_chain G (c.2.2 0) (c.2.2 1) (c.2.2 2)
    (c.2.1.ne (by decide)) (c.2.1.ne (by decide))
  have hv' : c.1 1 ∈ layer G u 1 := hc ▸ (C.cycle7_layers G c).1
  have h₁' : x ∈ thirdDir G u (c.1 1) := hcx ▸ hc ▸ h₁
  have hu := adj_active G ((layer_one_adj G).mp hv)
  have hpos : 0 < within G u 3 := by
    have hh := C.dirLoss_le G hv
    omega
  have hd := C.h_positive_no_double G hpos
  have hb := branch_sum G hu (mem_filter.mp hx).1
  rw [paths_three_eq_parents G hu (C.shallow G hu),
    C.third_unique G (mem_filter.mp hx).1 (by simp [card_eq_zero.mp hd])] at hb
  have hvc : c.1 1 = v := by
    by_contra h
    have hsubset : ({c.1 1,v} : Finset V) ⊆ layer G u 1 := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨hv',hv⟩
    have hsum := sum_le_sum_of_subset_of_nonneg hsubset
      (f := fun w => branch G u w 2 x) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (notMem_singleton.mpr h),sum_singleton,hb] at hsum
    have hp₁ := (mem_filter.mp h₁').2
    have hp₂ := (mem_filter.mp hx).2
    omega
  exact ⟨c,hc,hvc⟩

private lemma Model210.dirLoss_symm (C : Model210 G) {u v : V} (huv : G.Adj u v) :
    dirLoss G u v = dirLoss G v u := by
  have hu := (layer_one_adj G).mpr huv
  have hv := (layer_one_adj G).mpr huv.symm
  have h (x y : V) (hxy : G.Adj x y) (h' : 0 < dirLoss G x y) : 0 < dirLoss G y x := by
    obtain ⟨c,h₀,h₁⟩ := C.dirLoss_cycle G ((layer_one_adj G).mpr hxy) h'
    have hp := C.cycle7_loss_pos G (indexedCycleReindex G c (1,true))
    change 0 < dirLoss G (c.1 (indexedCycleIndex (1,true) 0)) (c.1 (indexedCycleIndex (1,true) 1)) at hp
    have h₀' : indexedCycleIndex (1,true) (0 : ZMod 7) = 1 := by decide
    have h₁' : indexedCycleIndex (1,true) (1 : ZMod 7) = 0 := by decide
    rw [h₀',h₁',h₀,h₁] at hp
    exact hp
  have := C.dirLoss_at_most_one G hu
  have := C.dirLoss_at_most_one G hv
  have := h u v huv
  have := h v u huv.symm
  omega

private lemma third_dir_iff {u v x : V} (hv : v ∈ layer G u 1) :
    x ∈ thirdDir G u v ↔ x ∈ layer G u 3 ∧ x ∈ layer G v 2 := by
  constructor
  · intro h
    obtain ⟨hx,hb⟩ := mem_filter.mp h
    exact ⟨hx,branch_layer G hv hx hb⟩
  · rintro ⟨hx,hx'⟩
    exact mem_filter.mpr ⟨hx,by rw [branch_eq_paths G hv hx hx']; exact paths_pos G hx'⟩

private lemma Model210.third_edge_outer (C : Model210 G) {u v x y : V}
    (huv : G.Adj u v) (hx : x ∈ layer G v 3) (hy : y ∈ layer G v 3)
    (hx' : x ∉ thirdDir G v u) (hy' : y ∉ thirdDir G v u) (hxy : G.Adj x y) :
    y ∈ layer G u 4 := by
  have hvu := (layer_one_adj G).mpr huv.symm
  obtain ⟨i,hi,hlo,hhi⟩ := two_roots_layer G huv hy
  have cases : i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl | rfl | rfl
  · exact (hy' ((third_dir_iff G hvu).mpr ⟨hy,hi⟩)).elim
  · exfalso
    obtain ⟨b,hb⟩ := parent G hi
    obtain ⟨hb,hyb⟩ := (mem_nbr G).mp hb
    obtain ⟨a,ha⟩ := parent G hb
    obtain ⟨ha,hba⟩ := (mem_nbr G).mp ha
    have h₀ : u ∈ layer G u 0 := (mem_layer G).mpr ⟨adj_active G huv,edist_self⟩
    have hav : a ≠ v := by
      intro he
      subst a
      exact layer_ne G (by decide) hy
        (two_steps_210 G C.close C.regular C.size hba.symm hyb.symm (layer_ne G (by decide) ha hi)) rfl
    have hb' := C.third_dir_of_chain G huv.symm ((layer_one_adj G).mp ha) hba.symm
      hav.symm (layer_ne G (by decide) h₀ hb)
    have hbx : b ≠ x := fun e => hx' (e ▸ hb')
    have hn : ({b,x} : Finset V) ⊆ nbr G (layer G v 3) y := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨(mem_nbr G).mpr ⟨(mem_filter.mp hb').1,hyb⟩,(mem_nbr G).mpr ⟨hx,hxy.symm⟩⟩
    have hc := card_le_card hn
    rw [card_pair hbx] at hc
    have hh := C.third_internal_degree_le_one G hy
    omega
  · exact hi

omit [Fintype V] in
private lemma internalCount_sdiff (S T : Finset V) (hTS : T ⊆ S)
    (hT : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) :
    internalCount G S =
      internalCount G (S \ T) + 2*(∑ x ∈ T, (nbr G S x).card) := by
  have hn (x : V) : Disjoint (nbr G (S \ T) x) (nbr G T x) := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    exact (mem_sdiff.mp ((mem_nbr G).mp hy).1).2 ((mem_nbr G).mp hy').1
  have he (x : V) : (nbr G (S \ T) x).card + (nbr G T x).card = (nbr G S x).card := by
    rw [← card_union_of_disjoint (hn x)]
    congr 1
    ext y
    simp only [mem_union,mem_nbr,mem_sdiff]
    constructor
    · rintro (⟨⟨hy,_⟩,ha⟩ | ⟨hy,ha⟩)
      · exact ⟨hy,ha⟩
      · exact ⟨hTS hy,ha⟩
    · rintro ⟨hy,ha⟩
      by_cases h : y ∈ T
      · exact Or.inr ⟨h,ha⟩
      · exact Or.inl ⟨⟨hy,h⟩,ha⟩
  have ht (x : V) (hx : x ∈ T) : (nbr G (S \ T) x).card = (nbr G S x).card := by
    have hz : (nbr G T x).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun y hy =>
      hT x hx y ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy).2))
    simpa [hz] using he x
  have hsum := sum_sdiff (f := fun x => (nbr G S x).card) hTS
  rw [sum_congr rfl (fun x _ => (he x).symm),sum_add_distrib,cross_swap G (S \ T) T,
    sum_congr rfl ht] at hsum
  unfold internalCount
  omega

omit [Fintype V] in
private lemma internalCount_reduce (S T : Finset V) (hTS : T ⊆ S)
    (hT : ∀ ⦃x y⦄, x ∈ S → y ∈ S → G.Adj x y → x ∈ T) :
    internalCount G S = internalCount G T := by
  have hn (x : V) (hx : x ∈ S) : nbr G S x = nbr G T x := by
    ext y
    simp only [mem_nbr]
    exact ⟨fun ⟨hy,h⟩ => ⟨hT hy hx h.symm,h⟩,fun ⟨hy,h⟩ => ⟨hTS hy,h⟩⟩
  unfold internalCount
  have hs := sum_sdiff (f := fun x => (nbr G S x).card) hTS
  have hz : (∑ x ∈ S \ T, (nbr G S x).card) = 0 := by
    apply sum_eq_zero
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hx' (hT hx ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy).2)
  rw [hz,zero_add,sum_congr rfl (fun x hx => congrArg card (hn x (hTS hx)))] at hs
  exact hs.symm

-- Equation (8), with each overlap edge counted in both orientations.
private lemma Model210.overlap_transfer (C : Model210 G) {u v : V} (huv : G.Adj u v) :
    dirOverlap G u v + 2*dirLoss G u v = within G v 3 := by
  let S := layer G v 3
  let T := thirdDir G v u
  let U := dirOuter G u v
  have hv := (layer_one_adj G).mpr huv.symm
  have hTS : T ⊆ S := filter_subset _ _
  have hU : U ⊆ S \ T := by
    intro x hx
    have ⟨_,hx₄,hx₃⟩ := (mem_directions_iff G).mp (mem_filter.mp hx).2
    exact mem_sdiff.mpr ⟨hx₃,fun ht =>
      layer_ne G (by decide) hx₄ ((third_dir_iff G hv).mp ht).2 rfl⟩
  have hU' {x y : V} (hx : x ∈ S \ T) (hy : y ∈ S \ T) (hxy : G.Adj x y) : x ∈ U := by
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
    have hz := C.third_edge_outer G huv hy hx hy' hx' hxy.symm
    exact mem_filter.mpr ⟨layer4_outer G hz,
      (mem_directions_iff G).mpr ⟨(layer_one_adj G).mpr huv,hz,hx⟩⟩
  have hInd (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ T) : ¬ G.Adj x y :=
    C.third_dir_independent G hv hx hy
  have hs := internalCount_sdiff G S T hTS hInd
  rw [internalCount_reduce G (S \ T) U hU (fun {_ _} hx hy => hU' hx hy)] at hs
  change within G v 3 = dirOverlap G u v + 2*dirLoss G v u at hs
  rw [C.dirLoss_symm G huv]
  exact hs.symm

private lemma Model210.h_two_neighbors (C : Model210 G) {u v : V}
    (huv : G.Adj u v) (h : within G u 3 = 2) : within G v 3 = 2 := by
  obtain ⟨hb,ho⟩ := C.h_two_dir G ((layer_one_adj G).mpr huv) h
  have he := C.overlap_transfer G huv
  omega

private lemma Model210.h_ne_four (C : Model210 G) {u : V} (hu : u ∈ active G) :
    within G u 3 ≠ 4 := by
  intro h
  have hV : (G.neighborFinset u).card = 4 := by rw [card_neighborFinset_eq_degree,C.regular u hu]
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (G.neighborFinset u).card by omega)
  have huv := (mem_neighborFinset G _ _).mp hv
  obtain ⟨hb,ho⟩ := C.h_four_dir G ((layer_one_adj G).mpr huv) h
  have he := C.overlap_transfer G huv
  have h₂ : within G v 3 = 2 := by omega
  have := C.h_two_neighbors G huv.symm h₂
  omega

private lemma Model210.active_reachable (C : Model210 G) {u v : V}
    (hu : u ∈ active G) (hv : v ∈ active G) : G.Reachable u v := by
  obtain ⟨a,ha⟩ := card_pos.mp (by simp [card_neighborFinset_eq_degree,C.regular u hu] :
    0 < (G.neighborFinset u).card)
  obtain ⟨b,hb⟩ := card_pos.mp (by simp [card_neighborFinset_eq_degree,C.regular v hv] :
    0 < (G.neighborFinset v).card)
  have hua := (mem_neighborFinset G _ _).mp ha
  have hvb := (mem_neighborFinset G _ _).mp hb
  obtain ⟨x,hx,y,hy,hclose⟩ := close_edges G C.close hua hvb
  obtain ⟨p,_⟩ := exists_walk_of_edist_ne_top (hclose.trans_le le_top).ne
  have hl : G.Reachable u x := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨Walk.nil⟩
    · exact ⟨hua.toWalk⟩
  have hr : G.Reachable y v := by
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨Walk.nil⟩
    · exact ⟨hvb.symm.toWalk⟩
  exact hl.trans ((show G.Reachable x y from ⟨p⟩).trans hr)

private lemma Model210.h_two_all (C : Model210 G) {u : V}
    (hu : u ∈ active G) (h : within G u 3 = 2) :
    ∀ v ∈ active G, within G v 3 = 2 := by
  intro v hv
  obtain ⟨p⟩ := C.active_reachable G hu hv
  clear hu hv
  induction p with
  | nil => exact h
  | cons e _ ih => exact ih (C.h_two_neighbors G e h)

private def adjPairs (S T : Finset V) : Finset (V × V) :=
  (S ×ˢ T).filter (fun p => G.Adj p.1 p.2)

omit [Fintype V] [DecidableEq V] in
private lemma mem_adjPairs {S T : Finset V} {p : V × V} :
    p ∈ adjPairs G S T ↔ p.1 ∈ S ∧ p.2 ∈ T ∧ G.Adj p.1 p.2 := by
  simp [adjPairs,and_assoc]

omit [Fintype V] [DecidableEq V] in
private lemma adjPairs_card (S T : Finset V) :
    (adjPairs G S T).card = ∑ x ∈ S, (nbr G T x).card := by
  rw [← Finset.card_sigma]
  apply card_bij (fun p hp => ⟨p.1,p.2⟩)
  · intro p hp
    obtain ⟨ha,hb,hc⟩ := (mem_adjPairs G).mp hp
    exact mem_sigma.mpr ⟨ha,(mem_nbr G).mpr ⟨hb,hc⟩⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    cases h
    rfl
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_sigma.mp h
    obtain ⟨hb,hc⟩ := (mem_nbr G).mp hb
    exact ⟨(a,b),(mem_adjPairs G).mpr ⟨ha,hb,hc⟩,rfl⟩

private lemma Model210.cycle7_h_positive (C : Model210 G) (c : Cycle7 G) :
    0 < within G (c.1 0) 3 := by
  have h := C.cycle7_loss_pos G c
  have h' : 2*dirLoss G (c.1 0) (c.1 1) ≤ within G (c.1 0) 3 :=
    C.dirLoss_le G ((layer_one_adj G).mpr (c.2.2 0))
  omega

private lemma Model210.cycle7_eq_of_opposite (C : Model210 G) {c d : Cycle7 G}
    (h0 : c.1 0 = d.1 0) (h3 : c.1 3 = d.1 3) (h4 : c.1 4 = d.1 4) :
    c = d := by
  obtain ⟨hc1,hc2,hc3,hc4,hc5,hc6⟩ := C.cycle7_layers G c
  obtain ⟨hd1,hd2,_,_,hd5,hd6⟩ := C.cycle7_layers G d
  rw [← h0] at hd1 hd2 hd5 hd6
  have hu := adj_active G (c.2.2 0)
  have hD := C.h_positive_no_double G (C.cycle7_h_positive G c)
  have h2 : c.1 2 = d.1 2 := parent_ident G
    (C.third_unique G hc3 (by simp [card_eq_zero.mp hD])) hc2 hd2
    (c.2.2 2).symm (h3 ▸ (d.2.2 2).symm)
  have h1 : c.1 1 = d.1 1 := parent_ident G
    (C.shallow G hu 1 (by decide) _ hc2) hc1 hd1 (c.2.2 1).symm (h2 ▸ (d.2.2 1).symm)
  have h5 : c.1 5 = d.1 5 := parent_ident G
    (C.third_unique G hc4 (by simp [card_eq_zero.mp hD])) hc5 hd5 (c.2.2 4) (h4 ▸ d.2.2 4)
  have h6 : c.1 6 = d.1 6 := parent_ident G
    (C.shallow G hu 1 (by decide) _ hc5) hc6 hd6 (c.2.2 5) (h5 ▸ d.2.2 5)
  apply Subtype.ext
  funext i
  fin_cases i <;> assumption

private lemma Model210.cycle7_same_root (C : Model210 G) {c d : Cycle7 G}
    (h0 : c.1 0 = d.1 0) (hH : within G (c.1 0) 3 = 2) :
    d = c ∨ d = indexedCycleReindex G c (0,true) := by
  let S := layer G (c.1 0) 3
  let E := adjPairs G S S
  obtain ⟨_,_,hc3,hc4,_,_⟩ := C.cycle7_layers G c
  obtain ⟨_,_,hd3,hd4,_,_⟩ := C.cycle7_layers G d
  rw [← h0] at hd3 hd4
  have hE : E.card = 2 := (adjPairs_card G S S).trans hH
  have hneq : (c.1 3,c.1 4) ≠ (c.1 4,c.1 3) :=
    fun h => (c.2.2 3).ne (congrArg Prod.fst h)
  have hEq : {(c.1 3,c.1 4),(c.1 4,c.1 3)} = E := by
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨(mem_adjPairs G).mpr ⟨hc3,hc4,c.2.2 3⟩,(mem_adjPairs G).mpr ⟨hc4,hc3,(c.2.2 3).symm⟩⟩
    · rw [hE,card_pair hneq]
  have hd : (d.1 3,d.1 4) ∈ E := (mem_adjPairs G).mpr ⟨hd3,hd4,d.2.2 3⟩
  rw [← hEq,mem_insert,mem_singleton] at hd
  rcases hd with hc | hr
  · exact Or.inl (C.cycle7_eq_of_opposite G h0.symm (congrArg Prod.fst hc) (congrArg Prod.snd hc))
  · exact Or.inr (C.cycle7_eq_of_opposite G h0.symm (congrArg Prod.fst hr) (congrArg Prod.snd hr))

private def cycleVerts {n : ℕ} [NeZero n] (c : IndexedCycle G n) : Finset V :=
  univ.image c.1

omit [Fintype V] [DecidableRel G.Adj] in
private lemma cycleVerts_card {n : ℕ} [NeZero n] (c : IndexedCycle G n) :
    (cycleVerts G c).card = n := by
  rw [cycleVerts,card_image_of_injective _ c.2.1,card_univ,ZMod.card]

omit [Fintype V] [DecidableRel G.Adj] in
private lemma cycleVerts_mem {n : ℕ} [NeZero n] (c : IndexedCycle G n) (i : ZMod n) :
    c.1 i ∈ cycleVerts G c := mem_image_of_mem _ (mem_univ i)

private lemma cycleVerts_active {n : ℕ} [NeZero n] (c : IndexedCycle G n) :
    cycleVerts G c ⊆ active G := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact adj_active G (c.2.2 i)

omit [Fintype V] [DecidableRel G.Adj] in
private lemma cycleVerts_reindex {n : ℕ} [NeZero n] (c : IndexedCycle G n) (t : ZMod n × Bool) :
    cycleVerts G (indexedCycleReindex G c t) = cycleVerts G c := by
  ext x
  simp only [cycleVerts,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨indexedCycleIndex t i,rfl⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨a,b⟩ := t
    cases b
    · exact ⟨i-a,by change c.1 (indexedCycleIndex (a,false) (i-a)) = _; simp [indexedCycleIndex]⟩
    · exact ⟨a-i,by change c.1 (indexedCycleIndex (a,true) (a-i)) = _; simp [indexedCycleIndex]⟩

private lemma Model210.cycle7_same_support (C : Model210 G)
    (hall : ∀ u ∈ active G, within G u 3 = 2) {c d : Cycle7 G} {x : V}
    (hx : x ∈ cycleVerts G c) (hy : x ∈ cycleVerts G d) :
    cycleVerts G c = cycleVerts G d := by
  obtain ⟨i,_,hi⟩ := mem_image.mp hx
  obtain ⟨j,_,hj⟩ := mem_image.mp hy
  let c' := indexedCycleReindex G c (i,false)
  let d' := indexedCycleReindex G d (j,false)
  have h₀ : c'.1 0 = d'.1 0 := by
    change c.1 (indexedCycleIndex (i,false) 0) = d.1 (indexedCycleIndex (j,false) 0)
    simpa [indexedCycleIndex] using hi.trans hj.symm
  have hH := hall (c'.1 0) (adj_active G (c'.2.2 0))
  have he : cycleVerts G d' = cycleVerts G c' := by
    rcases C.cycle7_same_root G h₀ hH with he | he
    · rw [he]
    · rw [he,cycleVerts_reindex G]
  exact (cycleVerts_reindex G c (i,false)).symm.trans
    (he.symm.trans (cycleVerts_reindex G d (j,false)))

private lemma Model210.cycle7_layer_one (C : Model210 G) (d : Cycle7 G) (k : ZMod 7)
    (ha : d.1 k ∈ layer G (d.1 0) 1) : k = 1 ∨ k = 6 := by
  obtain ⟨_,hb,hc,hd,he,_⟩ := C.cycle7_layers G d
  fin_cases k
  · exact (G.irrefl ((layer_one_adj G).mp ha)).elim
  · exact Or.inl rfl
  · exact (layer_ne G (by decide) ha hb rfl).elim
  · exact (layer_ne G (by decide) ha hc rfl).elim
  · exact (layer_ne G (by decide) ha hd rfl).elim
  · exact (layer_ne G (by decide) ha he rfl).elim
  · exact Or.inr rfl

private lemma Model210.cycle7_adj_iff (C : Model210 G) (c : Cycle7 G) (i j : ZMod 7) :
    G.Adj (c.1 i) (c.1 j) ↔ j = i+1 ∨ j = i-1 := by
  constructor
  · intro h
    let d := indexedCycleReindex G c (i,false)
    have h₀ : d.1 0 = c.1 i := by
      change c.1 (indexedCycleIndex (i,false) 0) = _
      simp [indexedCycleIndex]
    let k := j-i
    have hk : d.1 k = c.1 j := by
      change c.1 (indexedCycleIndex (i,false) (j-i)) = _
      simp [indexedCycleIndex]
    have ha : d.1 k ∈ layer G (d.1 0) 1 := (layer_one_adj G).mpr (h₀.symm ▸ hk.symm ▸ h)
    have hcases := C.cycle7_layer_one G d k ha
    change j-i = 1 ∨ j-i = (6 : ZMod 7) at hcases
    rcases hcases with h₁ | h₁
    · exact Or.inl (by rw [add_comm]; exact sub_eq_iff_eq_add.mp h₁)
    · exact Or.inr (by
        have ht : (6 : ZMod 7) = -1 := by decide
        rw [ht] at h₁
        rw [sub_eq_add_neg, add_comm]
        exact sub_eq_iff_eq_add.mp h₁)
  · rintro (rfl | rfl)
    · exact c.2.2 i
    · have he : i - 1 + 1 = i := sub_add_cancel i 1
      simpa only [he] using (c.2.2 (i-1)).symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private def indexedCycleOfWalk {u : V} {n : ℕ} [NeZero n] (p : G.Walk u u)
    (hp : p.length = n) (hinj : Set.InjOn p.getVert (Set.Iio p.length)) : IndexedCycle G n := by
  refine ⟨fun i => p.getVert i.val,?_,?_⟩
  · intro i j h
    have hi := ZMod.val_lt i
    have hj := ZMod.val_lt j
    exact ZMod.val_injective n (hinj (by simpa [hp] using hi) (by simpa [hp] using hj) h)
  · intro i
    have hi := ZMod.val_lt i
    have h := p.adj_getVert_succ (i := i.val) (hp.symm ▸ hi)
    have he : (i+1).val = (i.val+1) % n := by
      rw [ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.add_mod_mod]
    change G.Adj (p.getVert i.val) (p.getVert (i+1).val)
    rw [he]
    by_cases hn : i.val + 1 < n
    · rwa [Nat.mod_eq_of_lt hn]
    · have hend : i.val + 1 = n := by omega
      rw [hend,Nat.mod_self,Walk.getVert_zero]
      have hget : p.getVert n = u := hp ▸ p.getVert_length
      have hright : p.getVert (i.val + 1) = u := (congrArg p.getVert hend).trans hget
      rwa [hright] at h

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private def cycleForward {n : ℕ} [NeZero n] (c : IndexedCycle G n) (i : ZMod n) (d : ℕ) :
    G.Walk (c.1 i) (c.1 (i+(d : ZMod n))) :=
  match d with
  | 0 => Walk.nil.copy rfl (by simp)
  | d+1 => (Walk.cons (c.2.2 i) (cycleForward c (i+1) d)).copy rfl (by push_cast; abel_nf)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma cycleForward_length {n : ℕ} [NeZero n] (c : IndexedCycle G n) (i : ZMod n) (d : ℕ) :
    (cycleForward G c i d).length = d := by
  induction d generalizing i with
  | zero => simp [cycleForward]
  | succ d ih => simp [cycleForward,ih]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma cycleForward_getVert {n : ℕ} [NeZero n] (c : IndexedCycle G n)
    (i : ZMod n) {d k : ℕ} (hk : k ≤ d) :
    (cycleForward G c i d).getVert k = c.1 (i+(k : ZMod n)) := by
  induction d generalizing i k with
  | zero =>
    have he : k = 0 := by omega
    simp [he]
  | succ d ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [cycleForward,Walk.getVert_copy,Walk.getVert_cons_succ,ih (i+1) (by omega)]
      push_cast
      abel_nf

omit [Fintype V] [DecidableRel G.Adj] in
private lemma cycleForward_support {n : ℕ} [NeZero n] (c : IndexedCycle G n) (i : ZMod n) (d : ℕ) :
    ∀ x ∈ (cycleForward G c i d).support, x ∈ cycleVerts G c := by
  intro x hx
  obtain ⟨k,hk⟩ := List.get_of_mem hx
  have hk' : k.val ≤ d := by
    have he : k.val < d+1 := k.isLt.trans_le (by rw [Walk.length_support,cycleForward_length G])
    omega
  have he := cycleForward_getVert G c i hk'
  rw [← Walk.support_getElem_eq_getVert _ k.isLt] at he
  rw [← hk]
  change (cycleForward G c i d).support[k.val] ∈ cycleVerts G c
  rw [he]
  exact cycleVerts_mem G c _

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma cycleForward_isPath {n : ℕ} [NeZero n] (c : IndexedCycle G n)
    (i : ZMod n) {d : ℕ} (hd : d < n) : (cycleForward G c i d).IsPath := by
  apply (Walk.isPath_iff_injective_get_support _).mpr
  intro a b h
  have hlen : (cycleForward G c i d).support.length ≤ d+1 := by
    rw [Walk.length_support,cycleForward_length G]
  have ha := a.isLt.trans_le hlen
  have hb := b.isLt.trans_le hlen
  have hax := cycleForward_getVert G c i (show a.val ≤ d by omega)
  have hbx := cycleForward_getVert G c i (show b.val ≤ d by omega)
  rw [← Walk.support_getElem_eq_getVert _ a.isLt] at hax
  rw [← Walk.support_getElem_eq_getVert _ b.isLt] at hbx
  change (cycleForward G c i d).support[a.val] = (cycleForward G c i d).support[b.val] at h
  rw [hax,hbx] at h
  have he := add_left_cancel (c.2.1 h)
  have he' := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by omega : a.val < n),ZMod.val_natCast_of_lt (by omega : b.val < n)] at he'
  exact Fin.ext he'

private def cycleDist7 (i j : ZMod 7) : ℕ := min (j-i).val (i-j).val

private lemma cycleDist7_le (i j : ZMod 7) : cycleDist7 i j ≤ 3 := by revert i j; decide

private lemma cycleDist7_three (i j k : ZMod 7)
    (hij : 2 ≤ cycleDist7 i j) (hik : 2 ≤ cycleDist7 i k) (hjk : 2 ≤ cycleDist7 j k) :
    (if cycleDist7 i j = 2 then 1 else 0) +
      (if cycleDist7 i k = 2 then 1 else 0) + (if cycleDist7 j k = 2 then 1 else 0) ≥ 2 := by
  revert i j k
  decide

omit [Fintype V] [DecidableRel G.Adj] in
private lemma cycle7_short_path (c : Cycle7 G) (i j : ZMod 7) :
    ∃ p : G.Walk (c.1 i) (c.1 j), p.IsPath ∧ p.length = cycleDist7 i j ∧
      ∀ x ∈ p.support, x ∈ cycleVerts G c := by
  let d := cycleDist7 i j
  have hd : d < 7 := (cycleDist7_le i j).trans_lt (by decide)
  have h (i j : ZMod 7) {k : ℕ} (hk : k = (j-i).val) (hk' : k < 7) :
      ∃ p : G.Walk (c.1 i) (c.1 j), p.IsPath ∧ p.length = k ∧
        ∀ x ∈ p.support, x ∈ cycleVerts G c := by
    have he : i + (k : ZMod 7) = j := by rw [hk,ZMod.natCast_zmod_val,add_sub_cancel]
    let p := (cycleForward G c i k).copy rfl (congrArg c.1 he)
    refine ⟨p,?_,?_,?_⟩
    · simpa [p] using cycleForward_isPath G c i hk'
    · simp [p,cycleForward_length G]
    · simpa [p] using cycleForward_support G c i k
  change ∃ p : G.Walk (c.1 i) (c.1 j), p.IsPath ∧ p.length = d ∧ _
  by_cases hh : (j-i).val ≤ (i-j).val
  · exact h i j (min_eq_left hh) hd
  · have he : d = (i-j).val := min_eq_right (le_of_not_ge hh)
    obtain ⟨p,hp,hlen,hs⟩ := h j i he hd
    exact ⟨p.reverse,hp.reverse,by simpa only [Walk.length_reverse] using hlen,by simpa using hs⟩

private lemma Model210.no_cycle_le_six (C : Model210 G)
    (hall : ∀ u ∈ active G, within G u 3 = 2) {n : ℕ} [NeZero n]
    (h₁ : 3 ≤ n) (h₂ : n ≤ 6) (c : IndexedCycle G n) : False := by
  obtain ⟨hc₃,hc₄,hc₅⟩ := no_short_cycles_210 G C.close C.regular C.size
  have hn : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hn with rfl | rfl | rfl | rfl
  · exact hc₃.false c
  · exact hc₄.false c
  · exact hc₅.false c
  · have he := C.double_independent G ⟨_,C.cycle6_chain G c⟩
    exact (by decide : (2 : ℕ) ≠ 0) ((hall _ (adj_active G (c.2.2 0))).symm.trans he)

private lemma Model210.cross_edges_far (C : Model210 G)
    (hall : ∀ u ∈ active G, within G u 3 = 2) {c d : Cycle7 G}
    (hd : Disjoint (cycleVerts G c) (cycleVerts G d))
    {i j a b : ZMod 7} (h₁ : G.Adj (c.1 i) (d.1 j)) (h₂ : G.Adj (c.1 a) (d.1 b))
    (hne : (i,j) ≠ (a,b)) : 5 ≤ cycleDist7 i a + cycleDist7 j b := by
  obtain ⟨p,hp,hpl,hps⟩ := cycle7_short_path G c i a
  obtain ⟨q,hq,hql,hqs⟩ := cycle7_short_path G d j b
  let r := p.append (Walk.cons h₂ q.reverse)
  let w := Walk.cons h₁.symm r
  have hr : r.IsPath := by
    apply (Walk.isPath_append _ _).mpr
    refine ⟨hp,?_,?_⟩
    · rw [Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).2 hq.reverse
    · rw [Walk.support_cons,List.tail_cons]
      intro x hx hx'
      have hx'' : x ∈ q.support := by simpa using hx'
      exact Finset.disjoint_left.mp hd (hps x hx) (hqs x hx'')
  have hpos : 0 < p.length + q.length := by
    by_contra! h
    have hp' : p.length = 0 := by omega
    have hq' : q.length = 0 := by omega
    exact hne (Prod.ext (c.2.1 (p.eq_of_length_eq_zero hp')) (d.2.1 (q.eq_of_length_eq_zero hq')))
  have hrl : r.length = p.length + 1 + q.length := by
    simp only [r, Walk.length_append, Walk.length_cons, Walk.length_reverse]
    omega
  have hw : w.IsCycle := (Walk.cons_isCycle_iff r h₁.symm).mpr ⟨hr,fun hn => by
    have he := hr.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ hn)
    omega⟩
  by_contra! hh
  have hwl : w.length = p.length + 1 + q.length + 1 := by simp [w,hrl]
  have : NeZero w.length := ⟨by omega⟩
  exact C.no_cycle_le_six G hall (by omega) (by omega)
    (indexedCycleOfWalk G w rfl hw.getVert_injOn')

set_option maxHeartbeats 1500000 in
private lemma Model210.cross_edges_at_most_two (C : Model210 G)
    (hall : ∀ u ∈ active G, within G u 3 = 2) {c d : Cycle7 G}
    (hd : Disjoint (cycleVerts G c) (cycleVerts G d)) :
    (adjPairs G (cycleVerts G c) (cycleVerts G d)).card ≤ 2 := by
  let E := adjPairs G (cycleVerts G c) (cycleVerts G d)
  change E.card ≤ 2
  by_contra! h
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hc
  have edge_index {s : V × V} (hs : s ∈ E) :
      ∃ i j : ZMod 7, s = (c.1 i,d.1 j) ∧ G.Adj (c.1 i) (d.1 j) := by
    obtain ⟨ha,hb,he⟩ := (mem_adjPairs G).mp hs
    obtain ⟨i,_,hi⟩ := mem_image.mp ha
    obtain ⟨j,_,hj⟩ := mem_image.mp hb
    exact ⟨i,j,Prod.ext hi.symm hj.symm,hi ▸ hj ▸ he⟩
  obtain ⟨i,j,rfl,he₁⟩ := edge_index (s := x) (hT (by simp))
  obtain ⟨a,b,rfl,he₂⟩ := edge_index (s := y) (hT (by simp))
  obtain ⟨f,g,rfl,he₃⟩ := edge_index (s := z) (hT (by simp))
  let emb := fun p : ZMod 7 × ZMod 7 => (c.1 p.1,d.1 p.2)
  have hf₁ : 5 ≤ cycleDist7 i a + cycleDist7 j b :=
    C.cross_edges_far G hall hd he₁ he₂ (fun he => hxy (congrArg emb he))
  have hf₂ : 5 ≤ cycleDist7 i f + cycleDist7 j g :=
    C.cross_edges_far G hall hd he₁ he₃ (fun he => hxz (congrArg emb he))
  have hf₃ : 5 ≤ cycleDist7 a f + cycleDist7 b g :=
    C.cross_edges_far G hall hd he₂ he₃ (fun he => hyz (congrArg emb he))
  have hia := cycleDist7_le i a
  have hif := cycleDist7_le i f
  have haf := cycleDist7_le a f
  have hjb := cycleDist7_le j b
  have hjg := cycleDist7_le j g
  have hbg := cycleDist7_le b g
  have hh₁ := cycleDist7_three i a f (by omega) (by omega) (by omega)
  have hh₂ := cycleDist7_three j b g (by omega) (by omega) (by omega)
  split_ifs at hh₁ hh₂ <;> omega

private lemma Model210.h_two_outer_a (C : Model210 G) {u x : V}
    (hu : u ∈ active G) (hH : within G u 3 = 2) (hx : x ∈ outer G u) :
    aCount G u x = 2 ∨ aCount G u x = 3 := by
  obtain ⟨h1,_,h4⟩ := C.h_two_profile G hu hH
  have hp := C.outer_pos G hu (C.h_positive_no_double G (show 0 < within G u 3 by omega)) hx
  have hle := outer_ab G C.regular hx
  have hne (i : ℕ) (hi : (byParents G u (outer G u) i).card = 0) : aCount G u x ≠ i :=
    fun he => Nat.ne_of_gt (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩⟩) hi
  have := hne 1 h1
  have := hne 4 h4
  omega

private lemma Model210.outer_inter_count (C : Model210 G) {u x y : V}
    (hu : u ∈ active G) (hx : x ∈ outer G u) (hy : y ∈ outer G u) (hxy : G.Adj x y) :
    4 + (directions G u x ∩ directions G u y).card =
      (directions G u x).card + (directions G u y).card := by
  have he : directions G u x ∪ directions G u y = layer G u 1 :=
    Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
      (outer_cover G C.close hx hy hxy)
  have h := card_union_add_card_inter (directions G u x) (directions G u y)
  rwa [he,layer_one,card_neighborFinset_eq_degree,C.regular u hu] at h

private lemma dirOverlap_edge {u v : V} (h : 0 < dirOverlap G u v) :
    ∃ x ∈ dirOuter G u v, ∃ y ∈ dirOuter G u v, G.Adj x y := by
  have he : ∃ x ∈ dirOuter G u v, 0 < (nbr G (dirOuter G u v) x).card := by
    by_contra! hn
    exact Nat.ne_of_gt h (sum_eq_zero (fun x hx => Nat.eq_zero_of_le_zero (hn x hx)))
  obtain ⟨x,hx,hg⟩ := he
  obtain ⟨y,hy⟩ := card_pos.mp hg
  exact ⟨x,hx,y,((mem_nbr G).mp hy).1,((mem_nbr G).mp hy).2⟩

private lemma Model210.cross_outer_three (C : Model210 G)
    (hall : ∀ u ∈ active G, within G u 3 = 2) {c d : Cycle7 G}
    (hdis : Disjoint (cycleVerts G c) (cycleVerts G d))
    {u v : V} (hu : u ∈ cycleVerts G c) (hv : v ∈ cycleVerts G d) (huv : G.Adj u v) :
    ∃ x ∈ cycleVerts G d, x ≠ v ∧ x ∈ layer G u 4 ∧ aCount G u x = 3 := by
  have hu₀ := adj_active G huv
  have hv₀ := (layer_one_adj G).mpr huv
  have hb : dirLoss G u v = 0 := by
    by_contra h
    obtain ⟨e,he₀,he₁⟩ := C.dirLoss_cycle G hv₀ (Nat.pos_of_ne_zero h)
    have hh := C.cycle7_same_support G hall hu (he₀ ▸ cycleVerts_mem G e 0)
    exact Finset.disjoint_left.mp hdis (hh.symm ▸ he₁ ▸ cycleVerts_mem G e 1) hv
  obtain ⟨_,ho⟩ := C.h_two_dir G hv₀ (hall u hu₀)
  obtain ⟨x,hx,y,hy,hxy⟩ := dirOverlap_edge G (u := u) (v := v) (by omega)
  obtain ⟨hx,hvx⟩ := mem_filter.mp hx
  obtain ⟨hy,hvy⟩ := mem_filter.mp hy
  obtain ⟨_,hx₄,hx₃⟩ := (mem_directions_iff G).mp hvx
  obtain ⟨_,hy₄,hy₃⟩ := (mem_directions_iff G).mp hvy
  obtain ⟨e,he₀,he₃,he₄⟩ := C.cycle7_of_edge G hx₃ hy₃ hxy
  have he := C.cycle7_same_support G hall hv (he₀ ▸ cycleVerts_mem G e 0)
  have hxv : x ≠ v := fun h => e.2.1.ne (by decide : (3 : ZMod 7) ≠ 0) (he₃.trans (h.trans he₀.symm))
  have hyv : y ≠ v := fun h => e.2.1.ne (by decide : (4 : ZMod 7) ≠ 0) (he₄.trans (h.trans he₀.symm))
  have hAx := C.h_positive_directions G hu₀ (show 0 < within G u 3 by rw [hall u hu₀]; decide) hx
  have hAy := C.h_positive_directions G hu₀ (show 0 < within G u 3 by rw [hall u hu₀]; decide) hy
  have hcard := C.outer_inter_count G hu₀ hx hy hxy
  have hpos : 0 < (directions G u x ∩ directions G u y).card := card_pos.mpr ⟨v,mem_inter.mpr ⟨hvx,hvy⟩⟩
  have hac := C.h_two_outer_a G hu₀ (hall u hu₀) hx
  have hbc := C.h_two_outer_a G hu₀ (hall u hu₀) hy
  have hor : aCount G u x = 3 ∨ aCount G u y = 3 := by omega
  rcases hor with h | h
  · exact ⟨x,he.symm ▸ he₃ ▸ cycleVerts_mem G e 3,hxv,hx₄,h⟩
  · exact ⟨y,he.symm ▸ he₄ ▸ cycleVerts_mem G e 4,hyv,hy₄,h⟩

private lemma Model210.three_outer_to_cycle (C : Model210 G)
    (hall : ∀ u ∈ active G, within G u 3 = 2) {c : Cycle7 G}
    {u x : V} (hu : u ∈ cycleVerts G c) (hx : x ∈ layer G u 4) (ha : aCount G u x = 3) :
    ∃ w ∈ cycleVerts G c, w ≠ u ∧ G.Adj x w := by
  have hu₀ : u ∈ active G := cycleVerts_active G c hu
  have hx₀ := ((mem_layer G).mp hx).1
  have hu₄ := layer_rev G hu₀ hx
  have hx' := layer4_outer G hx
  have hu' := layer4_outer G hu₄
  have hh : 0 < within G x 3 := by rw [hall _ hx₀]; decide
  have hD₁ := C.h_positive_no_double G (show 0 < within G u 3 by rw [hall u hu₀]; decide)
  have hD₂ := C.h_positive_no_double G hh
  have ha' : aCount G x u = 3 := by
    rw [← C.outer_no_double G hx₀ hD₂ u hu',← outerPaths_rev G hu₀ hx,
      C.outer_no_double G hu₀ hD₁ x hx',ha]
  have hb := outer_ab G C.regular hu'
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < bCount G x u by omega)
  obtain ⟨hy,huy⟩ := (mem_nbr G).mp hy
  have hC := C.outer_inter_count G hx₀ hu' hy huy
  have hAu := C.h_positive_directions G hx₀ hh hu'
  have hAy := C.h_positive_directions G hx₀ hh hy
  have hcases := C.h_two_outer_a G hx₀ (hall x hx₀) hy
  have hi : 0 < (directions G x u ∩ directions G x y).card := by omega
  obtain ⟨w,hw⟩ := card_pos.mp hi
  obtain ⟨hwu,hwy⟩ := mem_inter.mp hw
  obtain ⟨hw,_,hu₃⟩ := (mem_directions_iff G).mp hwu
  obtain ⟨_,_,hy₃⟩ := (mem_directions_iff G).mp hwy
  obtain ⟨e,he₀,he₃,he₄⟩ := C.cycle7_of_edge G hu₃ hy₃ huy
  have he := C.cycle7_same_support G hall hu (he₃ ▸ cycleVerts_mem G e 3)
  refine ⟨w,he.symm ▸ he₀ ▸ cycleVerts_mem G e 0,?_,(layer_one_adj G).mp hw⟩
  intro h
  exact e.2.1.ne (by decide : (0 : ZMod 7) ≠ 3) (he₀.trans (h.trans he₃.symm))

set_option maxHeartbeats 1000000 in
private lemma Model210.cross_edges_at_least_two (C : Model210 G)
    (hall : ∀ u ∈ active G, within G u 3 = 2) {c d : Cycle7 G}
    (hdis : Disjoint (cycleVerts G c) (cycleVerts G d))
    (hpos : 0 < (adjPairs G (cycleVerts G c) (cycleVerts G d)).card) :
    2 ≤ (adjPairs G (cycleVerts G c) (cycleVerts G d)).card := by
  obtain ⟨⟨u,v⟩,h⟩ := card_pos.mp hpos
  obtain ⟨hu,hv,huv⟩ := (mem_adjPairs G).mp h
  obtain ⟨x,hx,hxv,hx₄,ha⟩ := C.cross_outer_three G hall hdis hu hv huv
  obtain ⟨w,hw,hwu,hxw⟩ := C.three_outer_to_cycle G hall hu hx₄ ha
  have hnew : (w,x) ∈ adjPairs G (cycleVerts G c) (cycleVerts G d) :=
    (mem_adjPairs G).mpr ⟨hw,hx,hxw.symm⟩
  have hsub : ({(u,v),(w,x)} : Finset (V × V)) ⊆ adjPairs G (cycleVerts G c) (cycleVerts G d) := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨h,hnew⟩
  have hc := card_le_card hsub
  rwa [card_pair (fun he => hwu (congrArg Prod.fst he).symm)] at hc

private lemma Model210.cycle7_internal_degree (C : Model210 G) (c : Cycle7 G)
    {u : V} (hu : u ∈ cycleVerts G c) : (nbr G (cycleVerts G c) u).card = 2 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  have he : nbr G (cycleVerts G c) (c.1 i) = {c.1 (i+1),c.1 (i-1)} := by
    ext x
    simp only [mem_nbr,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hx,hux⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      rcases (C.cycle7_adj_iff G c i j).mp hux with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨cycleVerts_mem G c _, (C.cycle7_adj_iff G c i _).mpr (Or.inl rfl)⟩
      · exact ⟨cycleVerts_mem G c _, (C.cycle7_adj_iff G c i _).mpr (Or.inr rfl)⟩
  rw [he,card_pair (c.2.1.ne (by
    rw [sub_eq_add_neg]
    exact fun ht => (by decide : (1 : ZMod 7) ≠ -1) (add_left_cancel ht)))]

private lemma nbr_active_partition (S : Finset V) (x : V) :
    (nbr G (active G \ S) x).card + (nbr G S x).card = G.degree x := by
  have hd : Disjoint (nbr G (active G \ S) x) (nbr G S x) := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    exact (mem_sdiff.mp ((mem_nbr G).mp hy).1).2 ((mem_nbr G).mp hy').1
  rw [← card_union_of_disjoint hd,← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp only [mem_union,mem_nbr,mem_sdiff,mem_neighborFinset]
  constructor
  · rintro (⟨_,h⟩ | ⟨_,h⟩) <;> exact h
  · intro hy
    by_cases h : y ∈ S
    · exact Or.inr ⟨h,hy⟩
    · exact Or.inl ⟨⟨adj_active G hy.symm,h⟩,hy⟩

private lemma cycle7_exists_at (C : Model210 G) {u : V} (h : 0 < within G u 3) :
    ∃ c : Cycle7 G, c.1 0 = u := by
  unfold within at h
  rw [← adjPairs_card G (layer G u 3) (layer G u 3)] at h
  obtain ⟨⟨x,y⟩,hxy⟩ := card_pos.mp h
  obtain ⟨hx,hy,hxy⟩ := (mem_adjPairs G).mp hxy
  obtain ⟨c,hc,_,_⟩ := C.cycle7_of_edge G hx hy hxy
  exact ⟨c,hc⟩

/-! ## The seven-cycle quotient -/

private def sevenBlocks : Finset (Finset V) :=
  (univ : Finset (Cycle7 G)).image (cycleVerts G)

omit [DecidableRel G.Adj] in
private lemma mem_sevenBlocks {S : Finset V} : S ∈ sevenBlocks G ↔ ∃ c : Cycle7 G, cycleVerts G c = S := by
  simp [sevenBlocks]

private lemma Model210.sevenBlocks_disjoint (C : Model210 G)
    (hall : ∀ u ∈ active G, within G u 3 = 2) :
    (↑(sevenBlocks G) : Set (Finset V)).PairwiseDisjoint id := by
  intro S hS T hT hne
  obtain ⟨c,rfl⟩ := (mem_sevenBlocks G).mp hS
  obtain ⟨d,rfl⟩ := (mem_sevenBlocks G).mp hT
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hne (C.cycle7_same_support G hall hx hy)

private lemma Model210.sevenBlocks_union (C : Model210 G)
    (hall : ∀ u ∈ active G, within G u 3 = 2) :
    (sevenBlocks G).biUnion id = active G := by
  ext x
  simp only [mem_biUnion,id_eq]
  constructor
  · rintro ⟨S,hS,hx⟩
    obtain ⟨c,rfl⟩ := (mem_sevenBlocks G).mp hS
    exact cycleVerts_active G c hx
  · intro hx
    obtain ⟨c,hc⟩ := cycle7_exists_at G C (show 0 < within G x 3 by rw [hall x hx]; decide)
    exact ⟨cycleVerts G c,(mem_sevenBlocks G).mpr ⟨c,rfl⟩,hc ▸ cycleVerts_mem G c 0⟩

private lemma Model210.sevenBlocks_card (C : Model210 G)
    (hall : ∀ u ∈ active G, within G u 3 = 2) : (sevenBlocks G).card = 15 := by
  have h := card_biUnion (C.sevenBlocks_disjoint G hall)
  have he : (∑ S ∈ sevenBlocks G, (id S).card) = ∑ _S ∈ sevenBlocks G, 7 := by
    apply sum_congr rfl
    intro S hS
    obtain ⟨c,rfl⟩ := (mem_sevenBlocks G).mp hS
    exact cycleVerts_card G c
  rw [C.sevenBlocks_union G hall,he,sum_const,Nat.nsmul_eq_mul] at h
  have hact := active_card G C.regular
  have hs := C.size
  omega

private lemma Model210.sevenBlocks_complement (C : Model210 G)
    (hall : ∀ u ∈ active G, within G u 3 = 2) {S : Finset V} (hS : S ∈ sevenBlocks G) :
    ((sevenBlocks G).erase S).biUnion id = active G \ S := by
  ext x
  simp only [mem_biUnion,mem_erase,mem_sdiff,id_eq]
  constructor
  · rintro ⟨T,⟨hT,hTB⟩,hx⟩
    have hact : x ∈ active G := by
      rw [← C.sevenBlocks_union G hall]
      exact mem_biUnion.mpr ⟨T,hTB,hx⟩
    have hdis := C.sevenBlocks_disjoint G hall hTB hS hT
    exact ⟨hact,fun hs => Finset.disjoint_left.mp hdis hx hs⟩
  · rintro ⟨hx,hxS⟩
    rw [← C.sevenBlocks_union G hall] at hx
    obtain ⟨T,hT,hx⟩ := mem_biUnion.mp hx
    exact ⟨T,⟨fun h => hxS (h ▸ hx),hT⟩,hx⟩

omit [Fintype V] in
private lemma nbr_biUnion_count {ι : Type*} (B : Finset ι) (f : ι → Finset V) (x : V)
    (h : (↑B : Set ι).PairwiseDisjoint f) :
    (nbr G (B.biUnion f) x).card = ∑ S ∈ B, (nbr G (f S) x).card := by
  have he : nbr G (B.biUnion f) x = B.biUnion (fun S => nbr G (f S) x) := by
    ext y
    simp only [mem_nbr,mem_biUnion]
    constructor
    · rintro ⟨⟨S,hS,hy⟩,hxy⟩
      exact ⟨S,hS,hy,hxy⟩
    · rintro ⟨S,hS,hy,hxy⟩
      exact ⟨⟨S,hS,hy⟩,hxy⟩
  rw [he,card_biUnion]
  intro S hS T hT hne
  apply Finset.disjoint_left.mpr
  intro y hy hy'
  exact Finset.disjoint_left.mp (h hS hT hne) ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy').1

private def sevenQuotient : SimpleGraph ↥(sevenBlocks G) where
  Adj S T := S ≠ T ∧ 0 < (adjPairs G S.1 T.1).card
  symm := ⟨by
    intro S T h
    exact ⟨h.1.symm,by
      rw [adjPairs_card G T.1 S.1,← cross_swap G S.1 T.1,← adjPairs_card G]
      exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private noncomputable instance : DecidableRel (sevenQuotient G).Adj := Classical.decRel _

set_option maxHeartbeats 1000000 in
private lemma Model210.sevenQuotient_regular (C : Model210 G)
    (hall : ∀ u ∈ active G, within G u 3 = 2) (S : ↥(sevenBlocks G)) :
    (sevenQuotient G).degree S = 7 := by
  classical
  let B := (sevenBlocks G).erase S.1
  have hs : (∑ x ∈ S.1, (nbr G (active G \ S.1) x).card) = 14 := by
    obtain ⟨c,hc⟩ := (mem_sevenBlocks G).mp S.2
    rw [← hc]
    have h (x : V) (hx : x ∈ cycleVerts G c) :
        (nbr G (active G \ cycleVerts G c) x).card = 2 := by
      have hdeg := nbr_active_partition G (cycleVerts G c) x
      rw [C.cycle7_internal_degree G c hx,C.regular x (cycleVerts_active G c hx)] at hdeg
      omega
    rw [sum_congr rfl h,sum_const,Nat.nsmul_eq_mul,cycleVerts_card G]
  have hB : (↑B : Set (Finset V)).PairwiseDisjoint id := by
    intro T hT U hU hne
    exact C.sevenBlocks_disjoint G hall (mem_erase.mp hT).2 (mem_erase.mp hU).2 hne
  have he : (∑ T ∈ B, (adjPairs G S.1 T).card) = 14 := by
    rw [← C.sevenBlocks_complement G hall S.2] at hs
    change (∑ x ∈ S.1, (nbr G (B.biUnion id) x).card) = 14 at hs
    rw [sum_congr rfl (fun x _ => nbr_biUnion_count G B id x hB),sum_comm] at hs
    simpa only [adjPairs_card,id_eq] using hs
  have h₂ (T : Finset V) (hT : T ∈ B) :
      (adjPairs G S.1 T).card = if 0 < (adjPairs G S.1 T).card then 2 else 0 := by
    obtain ⟨hne,hT⟩ := mem_erase.mp hT
    have hh := C.sevenBlocks_disjoint G hall S.2 hT hne.symm
    obtain ⟨c,hc⟩ := (mem_sevenBlocks G).mp S.2
    obtain ⟨d,rfl⟩ := (mem_sevenBlocks G).mp hT
    rw [← hc] at hh ⊢
    by_cases hpos : 0 < (adjPairs G (cycleVerts G c) (cycleVerts G d)).card
    · rw [ite_eq_left hpos]
      exact le_antisymm (C.cross_edges_at_most_two G hall hh)
        (C.cross_edges_at_least_two G hall hh hpos)
    · rw [ite_eq_right hpos]
      omega
  rw [sum_congr rfl h₂,← sum_filter,sum_const,Nat.nsmul_eq_mul] at he
  let T := B.filter (fun T => 0 < (adjPairs G S.1 T).card)
  have hcard : T.card = ((sevenQuotient G).neighborFinset S).card := by
    apply card_bij (fun Q hQ => (⟨Q,(mem_erase.mp (mem_filter.mp hQ).1).2⟩ : ↥(sevenBlocks G)))
    · intro Q hQ
      obtain ⟨hQ,hpos⟩ := mem_filter.mp hQ
      obtain ⟨hne,_⟩ := mem_erase.mp hQ
      exact (mem_neighborFinset _ _ _).mpr ⟨fun h => hne (congrArg Subtype.val h).symm,hpos⟩
    · intro Q _ R _ h
      exact congrArg Subtype.val h
    · intro Q hQ
      have h := (mem_neighborFinset (sevenQuotient G) S Q).mp hQ
      exact ⟨Q.1,mem_filter.mpr ⟨mem_erase.mpr ⟨fun he => h.1 (Subtype.ext he.symm),Q.2⟩,h.2⟩,rfl⟩
  rw [card_neighborFinset_eq_degree] at hcard
  change T.card * 2 = 14 at he
  omega

private lemma Model210.no_seven (C : Model210 G) : IsEmpty (Cycle7 G) := by
  classical
  refine ⟨fun c => ?_⟩
  have hu := adj_active G (c.2.2 0)
  have hp := C.cycle7_h_positive G c
  have hn := C.h_ne_four G hu
  have hc := C.h_cases G hu
  have h₂ : within G (c.1 0) 3 = 2 := by omega
  have hall := C.h_two_all G hu h₂
  apply no_quotient_15_7 (sevenQuotient G)
  · rw [Fintype.card_coe,C.sevenBlocks_card G hall]
  · exact C.sevenQuotient_regular G hall

private lemma Model210.no_within_three (C : Model210 G) (u : V) : within G u 3 = 0 := by
  by_contra h
  obtain ⟨c,_⟩ := cycle7_exists_at G C (Nat.pos_of_ne_zero h)
  exact (C.no_seven G).false c

/-! ## Short odd walks and the geometry of nine-cycles -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma odd_walk_split {u : V} (p : G.Walk u u) (hodd : Odd p.length)
    {i j : ℕ} (hij : i < j) (hj : j < p.length) (he : p.getVert i = p.getVert j) :
    ∃ v, ∃ q : G.Walk v v, q.length < p.length ∧ Odd q.length := by
  let q : G.Walk (p.getVert i) (p.getVert i) := ((p.drop i).take (j-i)).copy rfl (by
    rw [Walk.drop_getVert,show i+(j-i) = j by omega]
    exact he.symm)
  let r := (p.take i).append ((p.drop j).copy he.symm rfl)
  have hq : q.length = j-i := by
    simp only [q,Walk.length_copy,Walk.take_length,Walk.drop_length]
    exact Nat.min_eq_left (by omega)
  have hr : r.length = i+(p.length-j) := by
    simp only [r,Walk.length_append,Walk.length_copy,Walk.take_length,Walk.drop_length]
    rw [Nat.min_eq_left (by omega)]
  rw [Nat.odd_iff] at hodd
  by_cases ho : Odd q.length
  · exact ⟨_,q,by omega,ho⟩
  · rw [Nat.odd_iff] at ho
    exact ⟨u,r,by omega,Nat.odd_iff.mpr (by omega)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma odd_walk_repeat {u : V} (p : G.Walk u u) (hodd : Odd p.length)
    (h : ¬ Set.InjOn p.getVert (Set.Iio p.length)) :
    ∃ v, ∃ q : G.Walk v v, q.length < p.length ∧ Odd q.length := by
  unfold Set.InjOn at h
  push Not at h
  obtain ⟨i,hi,j,hj,he,hne⟩ := h
  rcases lt_or_gt_of_ne hne with hij | hij
  · exact odd_walk_split G p hodd hij hj he
  · exact odd_walk_split G p hodd hij hi he.symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma no_short_odd_walk
    (h3 : IsEmpty (IndexedCycle G 3)) (h5 : IsEmpty (IndexedCycle G 5))
    (h7 : IsEmpty (Cycle7 G)) {u : V} (p : G.Walk u u)
    (h : p.length ≤ 7) (ho : Odd p.length) : False := by
  have H (n : ℕ) : ∀ u (w : G.Walk u u), w.length = n → n ≤ 7 → Odd n → False := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v w hw hb ho
      by_cases hinj : Set.InjOn w.getVert (Set.Iio w.length)
      · have hp : 0 < n := by rw [Nat.odd_iff] at ho; omega
        have : NeZero n := ⟨hp.ne'⟩
        let c := indexedCycleOfWalk G w hw hinj
        have hc : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 := by rw [Nat.odd_iff] at ho; omega
        rcases hc with rfl | rfl | rfl | rfl
        · have he : (0 : ZMod 1)+1 = 0 := by decide
          exact G.irrefl (he ▸ c.2.2 0)
        · exact h3.false c
        · exact h5.false c
        · exact h7.false c
      · obtain ⟨v',q,hq,hq'⟩ := odd_walk_repeat G w (hw.symm ▸ ho) hinj
        exact ih q.length (by omega) v' q rfl (by omega) hq'
  exact H p.length u p rfl h ho

private abbrev Cycle9 := IndexedCycle G 9

omit [DecidableEq V] in
private lemma cycle9_opposite_four (noOdd : ∀ {u : V} (p : G.Walk u u),
    p.length ≤ 7 → Odd p.length → False) (c : Cycle9 G) :
    c.1 4 ∈ layer G (c.1 0) 4 := by
  let u := c.1 0
  let x := c.1 4
  let p : G.Walk u x := cycleForward G c 0 4
  let q : G.Walk x u := cycleForward G c 4 5
  have hp : p.length = 4 := cycleForward_length G c 0 4
  have hq : q.length = 5 := cycleForward_length G c 4 5
  have hle : G.edist u x ≤ (4 : ℕ∞) := by simpa only [hp,Nat.cast_ofNat] using p.edist_le
  apply (mem_layer G).mpr
  refine ⟨adj_active G (c.2.2 4),le_antisymm hle ?_⟩
  by_contra! hn
  obtain ⟨r,hr⟩ := exists_walk_of_edist_ne_top (hn.trans_le le_top).ne
  have hr' : r.length < 4 := ENat.natCast_lt_natCast.mp (hr ▸ hn)
  by_cases ho : Odd r.length
  · apply noOdd (r.append p.reverse)
    · rw [Walk.length_append,Walk.length_reverse,hp]
      omega
    · rw [Walk.length_append,Walk.length_reverse,hp,Nat.odd_iff] at *
      omega
  · apply noOdd (r.append q)
    · rw [Walk.length_append,hq,Nat.odd_iff] at *
      omega
    · rw [Walk.length_append,hq,Nat.odd_iff] at *
      omega

omit [DecidableEq V] in
private lemma cycle9_opposite_five (noOdd : ∀ {u : V} (p : G.Walk u u),
    p.length ≤ 7 → Odd p.length → False) (c : Cycle9 G) :
    c.1 5 ∈ layer G (c.1 0) 4 :=
  cycle9_opposite_four G noOdd (indexedCycleReindex G c (0,true))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma nine_walk_injective (noOdd : ∀ {u : V} (p : G.Walk u u),
    p.length ≤ 7 → Odd p.length → False) {u : V} (p : G.Walk u u)
    (hp : p.length = 9) : Set.InjOn p.getVert (Set.Iio p.length) := by
  by_contra h
  have ho : Odd p.length := by rw [hp,Nat.odd_iff]
  obtain ⟨v,q,hq,hq'⟩ := odd_walk_repeat G p ho h
  have hl : q.length ≤ 7 := by rw [Nat.odd_iff] at hq'; omega
  exact noOdd q hl hq'

/-! ## The outer-layer weights after excluding seven-cycles -/

private lemma Model210.directions_of_parent_ne_two (C : Model210 G) {u x : V}
    (hu : u ∈ active G) (hd : (doubleThird G u).card = 0)
    (hx : x ∈ outer G u) (ha : aCount G u x ≠ 2) :
    (directions G u x).card = aCount G u x := by
  obtain ⟨he,hp⟩ := C.dup_profile G hu hd hx
  have hzero : (dupDirs G u x).card = 0 :=
    Nat.eq_zero_of_not_pos (fun h => ha (hp (card_pos.mp h)).1)
  omega

private lemma Model210.a_eq_three_iff (C : Model210 G) {u x : V}
    (hu : u ∈ active G) (hd : (doubleThird G u).card = 0) (hx : x ∈ outer G u) :
    aCount G u x = 3 ↔ (directions G u x).card = 3 := by
  obtain ⟨he,hp⟩ := C.dup_profile G hu hd hx
  constructor
  · intro ha
    rw [C.directions_of_parent_ne_two G hu hd hx (by omega),ha]
  · intro hA
    by_cases hd' : (dupDirs G u x).Nonempty
    · have := (hp hd').2.1
      omega
    · have hz : (dupDirs G u x).card = 0 := Nat.eq_zero_of_not_pos (hd' ∘ card_pos.mp)
      omega

private lemma Model210.four_parents_all_directions (C : Model210 G) {u v : V}
    (hu : u ∈ active G) (hd : (doubleThird G u).card = 0) (hv : v ∈ layer G u 1) :
    byParents G u (dirOuter G u v) 4 = byParents G u (outer G u) 4 := by
  ext x
  simp only [byParents,dirOuter,mem_filter]
  constructor
  · rintro ⟨⟨hx,_⟩,ha⟩
    exact ⟨hx,ha⟩
  · rintro ⟨hx,ha⟩
    have hA := (C.directions_of_parent_ne_two G hu hd hx (by omega)).trans ha
    have hL : (layer G u 1).card = 4 := by rw [layer_one,card_neighborFinset_eq_degree,C.regular u hu]
    have he : directions G u x = layer G u 1 :=
      eq_of_subset_of_card_le (filter_subset _ _) (hL.trans hA.symm).le
    exact ⟨⟨hx,he.symm ▸ hv⟩,ha⟩

private def singleDir (u v : V) : Finset V :=
  (dirOuter G u v).filter (fun x => (directions G u x).card = 1)

private def missedTriples (u v : V) : Finset V :=
  (byParents G u (outer G u) 3).filter (fun x => v ∉ directions G u x)

private lemma Model210.singleDir_union (C : Model210 G) {u v : V}
    (hu : u ∈ active G) (hd : (doubleThird G u).card = 0) (hv : v ∈ layer G u 1) :
    singleDir G u v = byParents G u (dirOuter G u v) 1 ∪ dirDouble G u v := by
  have hu' : u ∉ sixRoots G := fun h =>
    Nat.ne_of_gt (card_pos.mpr ((mem_sixRoots G).mp h)) hd
  ext x
  simp only [singleDir,byParents,dirOuter,dirDouble,mem_filter,mem_union]
  constructor
  · rintro ⟨⟨hx,hvx⟩,hA⟩
    by_cases h : aCount G u x = 1
    · exact Or.inl ⟨⟨hx,hvx⟩,h⟩
    · obtain ⟨he,hp⟩ := C.dup_profile G hu hd hx
      have hpos : 0 < (dupDirs G u x).card := by omega
      obtain ⟨w,hw⟩ := card_pos.mp hpos
      obtain ⟨hw,hx₄,hxw⟩ := mem_filter.mp hw
      have hA' : directions G u x = {v} := by
        symm
        apply eq_of_subset_of_card_le
        · simpa only [singleton_subset_iff] using hvx
        · simp [hA]
      have hw' : w ∈ directions G u x :=
        (mem_directions_iff G).mpr ⟨hw,hx₄,(mem_filter.mp hxw).1⟩
      have heq : w = v := mem_singleton.mp (hA' ▸ hw')
      exact Or.inr ⟨heq ▸ hxw,hx₄⟩
  · rintro (⟨⟨hx,hvx⟩,ha⟩ | ⟨hx,_⟩)
    · exact ⟨⟨hx,hvx⟩,(C.directions_of_parent_ne_two G hu hd hx (by omega)).trans ha⟩
    · obtain ⟨hx₄,_,hA,hvx⟩ := C.six_direction_profile G hu' ((layer_one_adj G).mp hv) hx
      exact ⟨⟨layer4_outer G hx₄,hvx⟩,hA⟩

private lemma Model210.one_three_cross_count (C : Model210 G) {u v : V}
    (hu : u ∈ active G) (hd : (doubleThird G u).card = 0) (hv : v ∈ layer G u 1) :
    3*(byParents G u (dirOuter G u v) 1).card + 2*(dirDouble G u v).card +
      (byParents G u (dirOuter G u v) 3).card = (byParents G u (outer G u) 3).card := by
  let S := singleDir G u v
  let T := missedTriples G u v
  let U := outer G u
  have hu' : u ∉ sixRoots G := fun h =>
    Nat.ne_of_gt (card_pos.mpr ((mem_sixRoots G).mp h)) hd
  have hST (x : V) (hx : x ∈ S) : nbr G T x = nbr G U x := by
    obtain ⟨hx,hx₁⟩ := mem_filter.mp hx
    obtain ⟨hx,hvx⟩ := mem_filter.mp hx
    ext y
    constructor
    · intro hy
      obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
      exact (mem_nbr G).mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,hxy⟩
    · intro hy
      obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
      have hdis := direction_disjoint G (fun v _ => C.no_within_three G v) (u := u) hxy
      have hc := C.outer_complement_count G hu hx hy hxy hdis
      have hAy : (directions G u y).card = 3 := by
        change (directions G u x).card = 1 at hx₁
        omega
      exact (mem_nbr G).mpr ⟨mem_filter.mpr ⟨
        mem_filter.mpr ⟨hy,(C.a_eq_three_iff G hu hd hy).mpr hAy⟩,
        Finset.disjoint_left.mp hdis hvx⟩,hxy⟩
  have hTS (y : V) (hy : y ∈ T) : nbr G S y = nbr G U y := by
    obtain ⟨hy,hvy⟩ := mem_filter.mp hy
    obtain ⟨hy,ha⟩ := mem_filter.mp hy
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hyx⟩ := (mem_nbr G).mp hx
      exact (mem_nbr G).mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,hyx⟩
    · intro hx
      obtain ⟨hx,hyx⟩ := (mem_nbr G).mp hx
      have hdis := direction_disjoint G (fun v _ => C.no_within_three G v) (u := u) hyx
      have hcard := C.outer_complement_count G hu hy hx hyx hdis
      have ha' := (C.a_eq_three_iff G hu hd hy).mp ha
      have hn := mem_union.mp (outer_cover G C.close hy hx hyx hv)
      exact (mem_nbr G).mpr ⟨mem_filter.mpr ⟨
        mem_filter.mpr ⟨hx,hn.resolve_left hvy⟩,show (directions G u x).card = 1 by omega⟩,hyx⟩
  have he := cross_swap G S T
  rw [sum_congr rfl (fun x hx => congrArg card (hST x hx)),
    sum_congr rfl (fun y hy => congrArg card (hTS y hy))] at he
  change (∑ x ∈ S, bCount G u x) = ∑ y ∈ T, bCount G u y at he
  have hb₁ (x : V) (hx : x ∈ byParents G u (dirOuter G u v) 1) : bCount G u x = 3 := by
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    obtain ⟨hx,_⟩ := mem_filter.mp hx
    change aCount G u x = 1 at ha
    have h := outer_ab G C.regular hx
    omega
  have hb₂ (x : V) (hx : x ∈ dirDouble G u v) : bCount G u x = 2 := by
    obtain ⟨hx,hx₄⟩ := mem_filter.mp hx
    have ha := (C.six_direction_profile G hu' ((layer_one_adj G).mp hv) hx).2.1
    have h := outer_ab G C.regular (layer4_outer G hx₄)
    omega
  have hb₃ (x : V) (hx : x ∈ T) : bCount G u x = 1 := by
    obtain ⟨hx,_⟩ := mem_filter.mp hx
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    change aCount G u x = 3 at ha
    have h := outer_ab G C.regular hx
    omega
  have hdis : Disjoint (byParents G u (dirOuter G u v) 1) (dirDouble G u v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have ha : aCount G u x = 1 := (mem_filter.mp hx).2
    have ha' := (C.six_direction_profile G hu' ((layer_one_adj G).mp hv) (mem_filter.mp hx').1).2.1
    omega
  rw [show S = _ from C.singleDir_union G hu hd hv,sum_union hdis,
    sum_congr rfl hb₁,sum_congr rfl hb₂,sum_congr rfl hb₃,
    sum_const,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,mul_one] at he
  have hP : byParents G u (dirOuter G u v) 3 =
      (byParents G u U 3).filter (fun x => v ∈ directions G u x) := by
    ext x
    simp [byParents,dirOuter,U]; tauto
  have hc := card_filter_add_card_filter_not (s := byParents G u U 3) (p := fun x => v ∈ directions G u x)
  rw [← hP] at hc
  change _ + T.card = (byParents G u (outer G u) 3).card at hc
  omega

set_option maxHeartbeats 800000 in
private lemma Model210.h_zero_outer_profile (C : Model210 G) {u : V}
    (hu : u ∈ active G) (hd : (doubleThird G u).card = 0) :
    (byParents G u (outer G u) 1).card = 0 ∧
      (byParents G u (outer G u) 3).card = 2*(nbr G (sixRoots G) u).card := by
  let L := layer G u 1
  let U := outer G u
  let n := fun i => (byParents G u U i).card
  let r := fun v => (byParents G u (dirOuter G u v) 1).card
  let t := fun v => (byParents G u (dirOuter G u v) 3).card
  let s := fun v => (dirDouble G u v).card
  let k := (nbr G (sixRoots G) u).card
  have hu' : u ∉ sixRoots G := fun h =>
    Nat.ne_of_gt (card_pos.mpr ((mem_sixRoots G).mp h)) hd
  have hL : L.card = 4 := by simp [L,layer_one,card_neighborFinset_eq_degree,C.regular u hu]
  have hH := C.no_within_three G u
  have hN : U.card = 52 := by
    obtain ⟨hN,_,_⟩ := outer_stats_210 G C.close C.regular C.size hu
    change U.card = 52 + (doubleThird G u).card at hN
    rw [hd,add_zero] at hN
    exact hN
  obtain ⟨_,hA,hB⟩ := outer_stats_210 G C.close C.regular C.size hu
  change (∑ x ∈ U, aCount G u x) + 4*(doubleThird G u).card + within G u 3 = 108 at hA
  change (∑ x ∈ U, bCount G u x) = 100 + 8*(doubleThird G u).card + within G u 3 at hB
  rw [hd,hH] at hA hB
  obtain ⟨hp,hsq,_⟩ := C.parent_counting G hu hd (Subset.rfl : U ⊆ U)
  change (∑ x ∈ U, aCount G u x) + n 1 = 2*U.card + n 3 + 2*n 4 at hp
  change (∑ x ∈ U, sqDef G u x) = n 1 + n 3 + 4*n 4 at hsq
  have hbud := C.defect_budget G hu hd
  change 2*(∑ x ∈ U, sqDef G u x) + _ + _ + _ = _ at hbud
  have hn₁ : n 1 ≤ 2 := by omega
  have hcross (v : V) (hv : v ∈ L) : 3*r v + 2*s v + t v = n 3 :=
    C.one_three_cross_count G hu hd hv
  have hdir (v : V) (hv : v ∈ L) : 4*r v + 4 = n 3 + 2*n 4 := by
    have hvadj := (layer_one_adj G).mp hv
    have he := C.overlap_transfer G hvadj
    have hH' := C.no_within_three G v
    have hz : dirOverlap G u v = 0 := by omega
    have hlt : dirLoss G u v = 0 := by have := C.dirLoss_le G hv; omega
    have htot := C.direction_total G hv hd
    change (dirOuter G u v).card + s v + dirLoss G u v = 27 at htot
    rw [hlt] at htot
    have hw := dir_weight G C.close hv
    change 2*(∑ x ∈ dirOuter G u v, bCount G u x) = (∑ x ∈ U, bCount G u x) + _ at hw
    rw [hz,hB] at hw
    obtain ⟨_,_,hn⟩ := C.parent_counting G hu hd (filter_subset _ _ : dirOuter G u v ⊆ U)
    change (∑ x ∈ dirOuter G u v, bCount G u x) + t v +
      2*(byParents G u (dirOuter G u v) 4).card = 2*(dirOuter G u v).card + r v at hn
    rw [C.four_parents_all_directions G hu hd hv] at hn
    change (∑ x ∈ dirOuter G u v, bCount G u x) + t v + 2*n 4 =
      2*(dirOuter G u v).card + r v at hn
    have hh := hcross v hv
    omega
  have hsum (i : ℕ) (hi : i ≠ 2) :
      (∑ v ∈ L, (byParents G u (dirOuter G u v) i).card) = n i * i := by
    change (∑ v ∈ layer G u 1, (byParents G u (dirOuter G u v) i).card) = _
    rw [direction_parent_sum G]
    have hh (x : V) (hx : x ∈ byParents G u U i) : (directions G u x).card = i := by
      obtain ⟨hx,ha⟩ := mem_filter.mp hx
      change aCount G u x = i at ha
      exact (C.directions_of_parent_ne_two G hu hd hx (ha ▸ hi)).trans ha
    rw [sum_congr rfl hh,sum_const,Nat.nsmul_eq_mul]
  have hr : (∑ v ∈ L, r v) = n 1 := by simpa only [mul_one] using hsum 1 (by decide)
  have ht : (∑ v ∈ L, t v) = n 3*3 := hsum 3 (by decide)
  have hs : (∑ v ∈ L, s v) = k := C.dirDouble_total G hu'
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < L.card by omega)
  have hrEq (w : V) (hw : w ∈ L) : r w = r v := by
    have := hdir w hw
    have := hdir v hv
    omega
  have hr₄ : n 1 = 4*r v := by
    rw [← hr,sum_congr rfl hrEq,sum_const,Nat.nsmul_eq_mul,hL]
  have hz : n 1 = 0 := by omega
  have hc := sum_congr (s₁ := L) rfl hcross
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,hr,hs,ht,sum_const,Nat.nsmul_eq_mul,hL] at hc
  change n 1 = 0 ∧ n 3 = 2*k
  change 3*n 1 + 2*k + n 3*3 = 4*n 3 at hc
  exact ⟨hz,by omega⟩

private def weightedOuter (u : V) : ℕ :=
  ∑ x ∈ outer G u, ∑ y ∈ nbr G (outer G u) x, outerPaths G u x * outerPaths G u y

private lemma Model210.outside_weighted (C : Model210 G) {u : V}
    (hu : u ∈ active G) (hd : (doubleThird G u).card = 0) :
    weightedOuter G u = 400 + 8*(nbr G (sixRoots G) u).card := by
  let U := outer G u
  let a := aCount G u
  let f := fun x => if a x = 3 then 2 else 0
  obtain ⟨h1,h3⟩ := C.h_zero_outer_profile G hu hd
  have hcase (x y : V) (hx : x ∈ U) (hy : y ∈ nbr G U x) : a x = 2 ∨ a x = 3 := by
    have ha := C.outer_pos G hu hd hx
    have hab := outer_ab G C.regular hx
    have hbx := card_pos.mpr ⟨y,hy⟩
    have hn : a x ≠ 1 := fun h => Nat.ne_of_gt
      (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩⟩) h1
    change 0 < a x at ha
    change a x + bCount G u x = 4 at hab
    change 0 < bCount G u x at hbx
    omega
  have hprod (x y : V) (hx : x ∈ U) (hy : y ∈ nbr G U x) :
      outerPaths G u x * outerPaths G u y = 4 + (f x + f y) := by
    obtain ⟨hy',hxy⟩ := (mem_nbr G).mp hy
    have hcx := hcase x y hx hy
    have hcy := hcase y x hy' ((mem_nbr G).mpr ⟨hx,hxy.symm⟩)
    have hC := C.outer_complement_count G hu hx hy' hxy
      (direction_disjoint G (fun v _ => C.no_within_three G v) (u := u) hxy)
    rw [C.outer_no_double G hu hd x hx,C.outer_no_double G hu hd y hy']
    change a x*a y = _
    rcases hcx with h | h <;> rcases hcy with h' | h'
    · simp [f,h,h']
    · simp [f,h,h']
    · simp [f,h,h']
    · have hx₃ := (C.a_eq_three_iff G hu hd hx).mp h
      have hy₃ := (C.a_eq_three_iff G hu hd hy').mp h'
      omega
  have hmass : (∑ x ∈ U, bCount G u x) = 100 := by
    obtain ⟨_,_,h⟩ := outer_stats_210 G C.close C.regular C.size hu
    change (∑ x ∈ U, bCount G u x) = 100+8*(doubleThird G u).card+within G u 3 at h
    rw [hd,C.no_within_three G] at h
    exact h
  have hterms : (∑ x ∈ U, f x * bCount G u x) = 2*(byParents G u U 3).card := by
    have hpoint (x : V) (hx : x ∈ U) : f x*bCount G u x = f x := by
      by_cases h : a x = 3
      · have hab := outer_ab G C.regular hx
        change a x + bCount G u x = 4 at hab
        have hb : bCount G u x = 1 := by omega
        simp [hb]
      · simp [f,h]
    rw [sum_congr rfl hpoint]
    change (∑ x ∈ U, if a x = 3 then 2 else 0) = _
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
    rfl
  change (∑ x ∈ U, ∑ y ∈ nbr G U x, outerPaths G u x * outerPaths G u y) = _
  rw [sum_congr rfl (fun x hx => sum_congr rfl (hprod x · hx ·))]
  have hsum : (∑ x ∈ U, ∑ y ∈ nbr G U x, (4 + (f x + f y))) =
      4*(∑ x ∈ U, bCount G u x) + ∑ x ∈ U, ∑ y ∈ nbr G U x, (f x + f y) := by
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← sum_mul]
    rw [Nat.mul_comm 4]
    rfl
  rw [hsum,sum_double_cover G]
  change 4*(∑ x ∈ U, bCount G u x) + 2*(∑ x ∈ U, f x*bCount G u x) = _
  change (∑ x ∈ U, f x * bCount G u x) = 2*(byParents G u (outer G u) 3).card at hterms
  rw [hterms,hmass,h3]
  omega

/-! ## The boundary and total contribution of the six-cycle vertices -/

private lemma Model210.cycle6_eq_of_parents (C : Model210 G) {c d : Cycle6 G}
    (h0 : c.1 0 = d.1 0) (h2 : c.1 2 = d.1 2) (h3 : c.1 3 = d.1 3) (h4 : c.1 4 = d.1 4) :
    c = d := by
  obtain ⟨hc1,hc2,_,hc4,hc5⟩ := C.cycle6_layers G c
  obtain ⟨hd1,_,_,_,hd5⟩ := C.cycle6_layers G d
  rw [← h0] at hd1 hd5
  have hu := adj_active G (c.2.2 0)
  have h1 : c.1 1 = d.1 1 := parent_ident G (C.shallow G hu 1 (by decide) _ hc2)
    hc1 hd1 (c.2.2 1).symm (h2 ▸ (d.2.2 1).symm)
  have h5 : c.1 5 = d.1 5 := parent_ident G (C.shallow G hu 1 (by decide) _ hc4)
    hc5 hd5 (c.2.2 4) (h4 ▸ d.2.2 4)
  apply Subtype.ext
  funext i
  fin_cases i <;> assumption

private lemma Model210.cycle6_same_root (C : Model210 G) {c d : Cycle6 G} (h0 : c.1 0 = d.1 0) :
    cycleVerts G c = cycleVerts G d := by
  have hc := C.cycle6_chain G c
  have hd := C.cycle6_chain G d
  rw [← h0] at hd
  have hD := C.double_le G (adj_active G (c.2.2 0))
  have h3 : c.1 3 = d.1 3 := by
    by_contra h
    have hs : {c.1 3,d.1 3} ⊆ doubleThird G (c.1 0) := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨hc,hd⟩
    have hh := card_le_card hs
    rw [card_pair h] at hh
    omega
  have hcd := C.cycle6_parents G c
  rw [h0,h3,C.cycle6_parents G d] at hcd
  have h2 : d.1 2 = c.1 2 ∨ d.1 2 = c.1 4 := by
    have hh : d.1 2 ∈ ({c.1 2,c.1 4} : Finset V) := hcd ▸ mem_insert_self _ _
    simpa only [mem_insert,mem_singleton] using hh
  have h4 : d.1 4 = c.1 2 ∨ d.1 4 = c.1 4 := by
    have hh : d.1 4 ∈ ({c.1 2,c.1 4} : Finset V) :=
      hcd ▸ mem_insert_of_mem (mem_singleton_self _)
    simpa only [mem_insert,mem_singleton] using hh
  rcases h2 with h2 | h2
  · have h4' : d.1 4 = c.1 4 := h4.resolve_left
      (fun h => d.2.1.ne (by decide : (2 : ZMod 6) ≠ 4) (h2.trans h.symm))
    rw [C.cycle6_eq_of_parents G h0 h2.symm h3 h4'.symm]
  · have h4' : d.1 4 = c.1 2 := h4.resolve_right
      (fun h => d.2.1.ne (by decide : (2 : ZMod 6) ≠ 4) (h2.trans h.symm))
    have he : d = indexedCycleReindex G c (0,true) :=
      C.cycle6_eq_of_parents G h0.symm h2 h3.symm h4'
    rw [he,cycleVerts_reindex G]

private lemma Model210.cycle6_same_support (C : Model210 G) {c d : Cycle6 G} {x : V}
    (hx : x ∈ cycleVerts G c) (hy : x ∈ cycleVerts G d) : cycleVerts G c = cycleVerts G d := by
  obtain ⟨i,_,hi⟩ := mem_image.mp hx
  obtain ⟨j,_,hj⟩ := mem_image.mp hy
  let c' := indexedCycleReindex G c (i,false)
  let d' := indexedCycleReindex G d (j,false)
  have h₀ : c'.1 0 = d'.1 0 := by
    change c.1 (indexedCycleIndex (i,false) 0) = d.1 (indexedCycleIndex (j,false) 0)
    simpa [indexedCycleIndex] using hi.trans hj.symm
  exact (cycleVerts_reindex G c (i,false)).symm.trans
    ((C.cycle6_same_root G h₀).trans (cycleVerts_reindex G d (j,false)))

private lemma Model210.sixRoots_dvd (C : Model210 G) : 6 ∣ (sixRoots G).card := by
  let B := (univ : Finset (Cycle6 G)).image (cycleVerts G)
  have hdis : (↑B : Set (Finset V)).PairwiseDisjoint id := by
    intro S hS T hT hne
    obtain ⟨c,_,rfl⟩ := mem_image.mp hS
    obtain ⟨d,_,rfl⟩ := mem_image.mp hT
    exact Finset.disjoint_left.mpr (fun _ hx hy => hne (C.cycle6_same_support G hx hy))
  have hU : B.biUnion id = sixRoots G := by
    ext x
    simp only [mem_biUnion,id_eq]
    constructor
    · rintro ⟨S,hS,hx⟩
      obtain ⟨c,_,rfl⟩ := mem_image.mp hS
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact C.cycle6_mem G c i
    · intro hx
      obtain ⟨z,hz⟩ := (mem_sixRoots G).mp hx
      obtain ⟨c,hc,_⟩ := C.double_cycle G hz
      exact ⟨cycleVerts G c,mem_image_of_mem _ (mem_univ c),hc ▸ cycleVerts_mem G c 0⟩
  have hterm : (∑ S ∈ B, (id S).card) = ∑ _S ∈ B, 6 := by
    apply sum_congr rfl
    intro S hS
    obtain ⟨c,_,rfl⟩ := mem_image.mp hS
    exact cycleVerts_card G c
  have h := card_biUnion hdis
  rw [hU,hterm,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at h
  exact ⟨B.card,h⟩

private lemma Model210.global_weighted (C : Model210 G) :
    (∑ u ∈ active G, weightedOuter G u) = 42000 + 48*(sixRoots G).card := by
  let S := sixRoots G
  let T := active G \ S
  have hS : S ⊆ active G := filter_subset _ _
  have hsize := active_card G C.regular
  have hC := C.size
  have hT : T.card + S.card = 105 := by
    have hc := card_sdiff_add_card_eq_card hS
    change T.card + S.card = (active G).card at hc
    omega
  have hb : (∑ u ∈ T, (nbr G S u).card) = 2*S.card := by
    rw [cross_swap G T S]
    have hp (v : V) (hv : v ∈ S) : (nbr G T v).card = 2 := by
      have hd := nbr_active_partition G S v
      change (nbr G T v).card + (nbr G S v).card = G.degree v at hd
      rw [C.six_internal_degree G hv,C.regular v (hS hv)] at hd
      omega
    rw [sum_congr rfl hp,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have hout (u : V) (hu : u ∈ T) : weightedOuter G u = 400 + 8*(nbr G S u).card := by
    obtain ⟨hu,hu'⟩ := mem_sdiff.mp hu
    have hd : (doubleThird G u).card = 0 := Nat.eq_zero_of_not_pos
      (fun h => hu' ((mem_sixRoots G).mpr (card_pos.mp h)))
    exact C.outside_weighted G hu hd
  have hin (u : V) (hu : u ∈ S) : weightedOuter G u = 432 := by
    have hd : (doubleThird G u).card = 1 :=
      le_antisymm (C.double_le G (hS hu)) (card_pos.mpr ((mem_sixRoots G).mp hu))
    exact two_parent_root_weighted_count G C.close C.regular C.size (hS hu) hd
  have he := sum_sdiff (f := weightedOuter G) hS
  change (∑ u ∈ T, weightedOuter G u) + (∑ u ∈ S, weightedOuter G u) = _ at he
  rw [sum_congr rfl hout,sum_congr rfl hin,sum_add_distrib,← mul_sum,hb,
    sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at he
  change _ = 42000 + 48*S.card
  omega

/-! ## Counting nine-cycles with a specified root and orientation -/

private lemma card_outer_walks {u x : V} (hx : x ∈ outer G u) :
    Fintype.card (WalkLength G x u 4) = outerPaths G u x := by
  by_cases h : x ∈ layer G u 4
  · rw [outerPaths,ite_eq_left h]
    exact card_paths G h
  · rw [outerPaths,ite_eq_right h,Fintype.card_eq_zero_iff]
    exact ⟨fun p => h ((mem_layer G).mpr ⟨((mem_outer G).mp hx).1,le_antisymm (by
      have hl := p.1.edist_le
      rw [edist_comm,p.2] at hl
      exact hl) ((mem_outer G).mp hx).2⟩)⟩

private lemma card_outer_walks_forward {u x : V} (hx : x ∈ outer G u) :
    Fintype.card (WalkLength G u x 4) = outerPaths G u x := by
  rw [← card_outer_walks G hx]
  exact Fintype.card_congr (walkLengthReverse G u x 4)

private abbrev NineData :=
  Σ u : ↥(active G), Σ x : ↥(outer G u.1), Σ y : ↥(nbr G (outer G u.1) x.1),
    WalkLength G u.1 x.1 4 × WalkLength G y.1 u.1 4

private lemma card_nineData :
    Fintype.card (NineData G) = ∑ u ∈ active G, weightedOuter G u := by
  simp only [NineData,Fintype.card_sigma,Fintype.card_prod]
  calc
    _ = ∑ u : ↥(active G), ∑ x : ↥(outer G u.1), ∑ y : ↥(nbr G (outer G u.1) x.1),
        outerPaths G u.1 x.1 * outerPaths G u.1 y.1 := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      rw [card_outer_walks_forward G x.2,card_outer_walks G ((mem_nbr G).mp y.2).1]
    _ = ∑ u : ↥(active G), weightedOuter G u.1 := by
      apply sum_congr rfl
      intro u _
      unfold weightedOuter
      rw [sum_subtype (outer G u.1) (fun _ => Iff.rfl)]
      apply sum_congr rfl
      intro x _
      exact (sum_subtype (nbr G (outer G u.1) x.1) (fun _ => Iff.rfl)
        (fun y => outerPaths G u.1 x.1 * outerPaths G u.1 y)).symm
    _ = _ := (sum_subtype (active G) (fun _ => Iff.rfl) (weightedOuter G)).symm

private def nineDataWalk (p : NineData G) : G.Walk p.1.1 p.1.1 :=
  p.2.2.2.1.1.append (Walk.cons ((mem_nbr G).mp p.2.2.1.2).2 p.2.2.2.2.1)

omit [DecidableEq V] in
private lemma nineData_length (p : NineData G) : (nineDataWalk G p).length = 9 := by
  simp [nineDataWalk,p.2.2.2.1.2,p.2.2.2.2.2]

omit [DecidableEq V] in
private lemma nineData_getVert_left (p : NineData G) {k : ℕ} (hk : k ≤ 4) :
    (nineDataWalk G p).getVert k = p.2.2.2.1.1.getVert k := by
  rw [nineDataWalk,Walk.getVert_append',ite_eq_left (p.2.2.2.1.2.symm ▸ hk)]

omit [DecidableEq V] in
private lemma nineData_getVert_right (p : NineData G) {k : ℕ} (hk : 5 ≤ k) :
    (nineDataWalk G p).getVert k = p.2.2.2.2.1.getVert (k-5) := by
  have hn : ¬ k < p.2.2.2.1.1.length := by rw [p.2.2.2.1.2]; omega
  rw [nineDataWalk,Walk.getVert_append,ite_eq_right hn,p.2.2.2.1.2,
    show k-4 = (k-5)+1 by omega,Walk.getVert_cons_succ]

omit [DecidableEq V] in
private lemma nineData_eq {a b : NineData G}
    (h : ∀ k < 9, (nineDataWalk G a).getVert k = (nineDataWalk G b).getVert k) :
    a = b := by
  have hu : a.1.1 = b.1.1 := by
    have hh := h 0 (by decide)
    simpa only [Walk.getVert_zero] using hh
  have hx : a.2.1.1 = b.2.1.1 := by
    have hh := h 4 (by decide)
    rw [nineData_getVert_left G a (by decide),nineData_getVert_left G b (by decide)] at hh
    exact ((a.2.2.2.1.1.getVert_of_length_le a.2.2.2.1.2.le).symm.trans hh).trans
      (b.2.2.2.1.1.getVert_of_length_le b.2.2.2.1.2.le)
  have hy : a.2.2.1.1 = b.2.2.1.1 := by
    have hh := h 5 (by decide)
    rw [nineData_getVert_right G a (by decide),nineData_getVert_right G b (by decide)] at hh
    simpa only [Nat.sub_self,Walk.getVert_zero] using hh
  rcases a with ⟨⟨u,hu'⟩,⟨x,hx'⟩,⟨y,hy'⟩,p,q⟩
  rcases b with ⟨⟨u₁,hu₁⟩,⟨x₁,hx₁⟩,⟨y₁,hy₁⟩,p₁,q₁⟩
  dsimp only at hu hx hy
  subst u₁ x₁ y₁
  have hp : p = p₁ := by
    apply Subtype.ext
    apply Walk.ext_getVert
    intro k
    by_cases hk : k ≤ 4
    · have hh := h k (by omega)
      rw [nineData_getVert_left G _ hk,nineData_getVert_left G _ hk] at hh
      exact hh
    · have h₁ : p.1.length ≤ k := by rw [p.2]; omega
      have h₂ : p₁.1.length ≤ k := by rw [p₁.2]; omega
      rw [Walk.getVert_of_length_le _ h₁,Walk.getVert_of_length_le _ h₂]
  have hq : q = q₁ := by
    apply Subtype.ext
    apply Walk.ext_getVert
    intro k
    by_cases hk : k < 4
    · have hh := h (k+5) (by omega)
      rw [nineData_getVert_right G _ (by omega),nineData_getVert_right G _ (by omega),
        Nat.add_sub_cancel] at hh
      exact hh
    · have h₁ : q.1.length ≤ k := by rw [q.2]; omega
      have h₂ : q₁.1.length ≤ k := by rw [q₁.2]; omega
      rw [Walk.getVert_of_length_le _ h₁,Walk.getVert_of_length_le _ h₂]
  subst p₁ q₁
  rfl

private def nineDataToCycle (noOdd : ∀ {u : V} (p : G.Walk u u),
    p.length ≤ 7 → Odd p.length → False) (p : NineData G) : Cycle9 G :=
  indexedCycleOfWalk G (nineDataWalk G p) (nineData_length G p)
    (nine_walk_injective G noOdd (nineDataWalk G p) (nineData_length G p))

omit [DecidableEq V] in
private lemma nineDataToCycle_injective (noOdd : ∀ {u : V} (p : G.Walk u u),
    p.length ≤ 7 → Odd p.length → False) :
    Function.Injective (nineDataToCycle G noOdd) := by
  intro a b h
  apply nineData_eq G
  intro k hk
  have hh := congrArg (fun c : Cycle9 G => c.1 (k : ZMod 9)) h
  change (nineDataWalk G a).getVert (k : ZMod 9).val =
    (nineDataWalk G b).getVert (k : ZMod 9).val at hh
  rwa [ZMod.val_natCast_of_lt hk] at hh

omit [DecidableEq V] in
private lemma nineDataToCycle_surjective (noOdd : ∀ {u : V} (p : G.Walk u u),
    p.length ≤ 7 → Odd p.length → False) :
    Function.Surjective (nineDataToCycle G noOdd) := by
  intro c
  let p : WalkLength G (c.1 0) (c.1 4) 4 := ⟨cycleForward G c 0 4,cycleForward_length G c 0 4⟩
  let q : WalkLength G (c.1 5) (c.1 0) 4 := ⟨cycleForward G c 5 4,cycleForward_length G c 5 4⟩
  let a : NineData G := ⟨⟨c.1 0,adj_active G (c.2.2 0)⟩,
    ⟨c.1 4,layer4_outer G (cycle9_opposite_four G noOdd c)⟩,
    ⟨c.1 5,(mem_nbr G).mpr ⟨layer4_outer G (cycle9_opposite_five G noOdd c),c.2.2 4⟩⟩,p,q⟩
  refine ⟨a,?_⟩
  apply Subtype.ext
  funext i
  change (nineDataWalk G a).getVert i.val = c.1 i
  by_cases hi : i.val ≤ 4
  · rw [nineData_getVert_left G a hi]
    change (cycleForward G c 0 4).getVert i.val = c.1 i
    rw [cycleForward_getVert G c 0 hi,zero_add,ZMod.natCast_zmod_val]
  · have hv := ZMod.val_lt i
    rw [nineData_getVert_right G a (by omega)]
    change (cycleForward G c 5 4).getVert (i.val-5) = c.1 i
    rw [cycleForward_getVert G c 5 (by omega : i.val-5 ≤ 4)]
    have he : 5 + (i.val-5) = i.val := by omega
    have hcast := congrArg (fun k : ℕ => (k : ZMod 9)) he
    exact congrArg c.1 (by
      simpa only [Nat.cast_add,Nat.cast_ofNat,ZMod.natCast_zmod_val] using hcast)

private lemma nine_count_dvd (noOdd : ∀ {u : V} (p : G.Walk u u),
    p.length ≤ 7 → Odd p.length → False) :
    18 ∣ ∑ u ∈ active G, weightedOuter G u := by
  rw [← card_nineData G,Fintype.card_congr (Equiv.ofBijective (nineDataToCycle G noOdd)
    ⟨nineDataToCycle_injective G noOdd,nineDataToCycle_surjective G noOdd⟩)]
  exact card_nine_cycles_dvd G

private lemma Model210.impossible (C : Model210 G) : False := by
  obtain ⟨n,hn⟩ := C.sixRoots_dvd G
  obtain ⟨h3,_,h5⟩ := no_short_cycles_210 G C.close C.regular C.size
  have hc := nine_count_dvd G (fun p => no_short_odd_walk G h3 h5 (C.no_seven G) p)
  rw [C.global_weighted G,hn] at hc
  obtain ⟨q,hq⟩ := hc
  omega

private lemma excludes_210 (hf : ¬ Erdos934.HasFarEdges G 4)
    (hd : ∀ x, G.degree x ≤ 4) (hm : G.edgeFinset.card = 210) : False := by
  exact Model210.impossible G ⟨hf,active_regular G hf hd (by omega),hm⟩

private lemma remaining_edge_count (hf : ¬ Erdos934.HasFarEdges G 4)
    (hd : ∀ x, G.degree x ≤ 4) (hm : 209 ≤ G.edgeFinset.card) :
    G.edgeFinset.card = 210 := by
  have hb := edge_bound G hf hd
  have reg := active_regular G hf hd (by omega)
  have hN := active_card G reg
  omega

/-! ## The 208-edge case -/

private structure Model208 : Prop where
  close : ¬ Erdos934.HasFarEdges G 4
  regular : ∀ x ∈ active G, G.degree x = 4
  size : G.edgeFinset.card = 208

private lemma Model208.shallow (C : Model208 G) {u : V} (hu : u ∈ active G) :
    within G u 1 = 0 ∧ within G u 2 = 0 ∧
      ∀ i < 2, ∀ x ∈ layer G u (i+1), (nbr G (layer G u i) x).card = 1 :=
  let ⟨h₁,h₂,huq,_⟩ := shallow_layers G C.close C.regular (by have := C.size; omega) hu
  ⟨h₁,h₂,huq⟩

omit [DecidableEq V] in
private lemma Model208.active_card (C : Model208 G) : (active G).card = 104 := by
  have h := H44.active_card G C.regular
  rw [C.size] at h
  omega

private lemma Model208.three (C : Model208 G) {u a b x : V}
    (e₀ : G.Adj u a) (e₁ : G.Adj a b) (e₂ : G.Adj b x)
    (h₀ : u ≠ b) (h₁ : a ≠ x) :
    a ∈ layer G u 1 ∧ b ∈ layer G u 2 ∧ x ∈ layer G u 3 := by
  have hu := adj_active G e₀
  have ha := (layer_one_adj G).mpr e₀
  have hb := two_steps_of_edge_count G C.close C.regular (by have := C.size; omega) e₀ e₁ h₀
  obtain ⟨_,hi,huniq⟩ := C.shallow G hu
  exact ⟨ha,hb,next_layer G ha hb e₁ e₂ h₁ (huniq 1 (by decide) b hb) hi⟩

private lemma Model208.third_parents_of_no_six (C : Model208 G)
    (noSix : IsEmpty (Cycle6 G)) {u : V} (hu : u ∈ active G) :
    ∀ i < 3, ∀ x ∈ layer G u (i+1), (nbr G (layer G u i) x).card = 1 := by
  intro i hi x hx
  by_cases h : i < 2
  · exact (C.shallow G hu).2.2 i h x hx
  have hi₂ : i = 2 := by omega
  subst i
  let P := nbr G (layer G u 2) x
  obtain ⟨b,hb⟩ := parent G hx
  have hbP : b ∈ P := hb
  apply le_antisymm _ (card_pos.mpr ⟨b,hbP⟩)
  by_contra! hP
  change 1 < P.card at hP
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (P.erase b).card by rw [card_erase_of_mem hbP]; omega)
  obtain ⟨heb,he⟩ := mem_erase.mp he
  obtain ⟨hb,hxb⟩ := (mem_nbr G).mp hb
  obtain ⟨he,hxe⟩ := (mem_nbr G).mp he
  obtain ⟨a,ha⟩ := parent G hb
  obtain ⟨d,hd⟩ := parent G he
  obtain ⟨ha,hba⟩ := (mem_nbr G).mp ha
  obtain ⟨hd,hed⟩ := (mem_nbr G).mp hd
  have had : a ≠ d := by
    intro h
    have hbx := branch_layer G ha (i := 1) hb (by
      change 0 < ∑ y ∈ nbr G (layer G u 1) b, branch G u a 0 y
      exact (by simp [branch] : 0 < branch G u a 0 a).trans_le
        (single_le_sum (fun _ _ => Nat.zero_le _) ((mem_nbr G).mpr ⟨ha,hba⟩)))
    have hex := branch_layer G hd (i := 1) he (by
      change 0 < ∑ y ∈ nbr G (layer G u 1) e, branch G u d 0 y
      exact (by simp [branch] : 0 < branch G u d 0 d).trans_le
        (single_le_sum (fun _ _ => Nat.zero_le _) ((mem_nbr G).mpr ⟨hd,hed⟩)))
    have hxa : x ∈ layer G a 2 :=
      two_steps_of_edge_count G C.close C.regular (by have := C.size; omega)
        ((layer_one_adj G).mp hbx) hxb.symm (layer_ne G (by decide) ha hx)
    exact heb (parent_ident G ((C.shallow G ((mem_layer G).mp ha).1).2.2 1 (by decide) x hxa)
      hbx (h.symm ▸ hex) hxb hxe).symm
  have hu₀ : u ∈ layer G u 0 := (mem_layer G).mpr ⟨hu,edist_self⟩
  let q : ZMod 6 → V := ![u,a,b,x,e,d]
  let depth : ZMod 6 → ℕ := ![0,1,2,3,2,1]
  have hlevel (i : ZMod 6) : q i ∈ layer G u (depth i) := by fin_cases i <;> assumption
  have hinj : Function.Injective q := by
    intro i j hij
    have hdepth : depth i = depth j := by
      by_contra h
      exact layer_ne G h (hlevel i) (hlevel j) hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals try solve | exfalso; exact had hij | exfalso; exact had hij.symm
    all_goals try solve | exfalso; exact heb hij | exfalso; exact heb hij.symm
    all_goals exact (by decide : ¬ (_ = _)) hdepth |>.elim
  have hua := (layer_one_adj G).mp ha
  have hdu := ((layer_one_adj G).mp hd).symm
  have hab := hba.symm
  have hbx := hxb.symm
  have hadj (i : ZMod 6) : G.Adj (q i) (q (i+1)) := by fin_cases i <;> assumption
  exact noSix.false ⟨q,hinj,hadj⟩

private lemma cycle7_of_third_edge (hf : ¬ Erdos934.HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 4) (hm : 208 ≤ G.edgeFinset.card)
    {u x y : V} (hx : x ∈ layer G u 3) (hy : y ∈ layer G u 3) (hxy : G.Adj x y) :
    ∃ c : Cycle7 G, c.1 0 = u ∧ c.1 3 = x ∧ c.1 4 = y := by
  obtain ⟨b,hb⟩ := parent G hx
  obtain ⟨e,he⟩ := parent G hy
  obtain ⟨hb,hxb⟩ := (mem_nbr G).mp hb
  obtain ⟨he,hye⟩ := (mem_nbr G).mp he
  obtain ⟨a,ha⟩ := parent G hb
  obtain ⟨d,hd⟩ := parent G he
  obtain ⟨ha,hba⟩ := (mem_nbr G).mp ha
  obtain ⟨hd,hed⟩ := (mem_nbr G).mp hd
  have hua := (layer_one_adj G).mp ha
  have hud := (layer_one_adj G).mp hd
  have hu := adj_active G hua
  have h₀ : u ∈ layer G u 0 := (mem_layer G).mpr ⟨hu,edist_self⟩
  have hxa := two_steps_of_edge_count G hf reg hm hba.symm hxb.symm (layer_ne G (by decide) ha hx)
  have hyd := two_steps_of_edge_count G hf reg hm hed.symm hye.symm (layer_ne G (by decide) hd hy)
  have had : a ≠ d := fun h => within_zero_adj G
    (shallow_layers G hf reg hm ((mem_layer G).mp hd).1).2.1 (h ▸ hxa) hyd hxy
  have hbe : b ≠ e := by
    intro h
    have he' : G.Adj b d := h ▸ hed
    exact had (parent_ident G ((shallow_layers G hf reg hm hu).2.2.1 1 (by decide) b hb) ha hd hba he')
  let q : ZMod 7 → V := ![u,a,b,x,y,e,d]
  let depth : ZMod 7 → ℕ := ![0,1,2,3,3,2,1]
  have hlevel (i : ZMod 7) : q i ∈ layer G u (depth i) := by fin_cases i <;> assumption
  have hinj : Function.Injective q := by
    intro i j hij
    have hdepth : depth i = depth j := by
      by_contra h
      exact layer_ne G h (hlevel i) (hlevel j) hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals try solve | exfalso; exact had hij | exfalso; exact had hij.symm
    all_goals try solve | exfalso; exact hbe hij | exfalso; exact hbe hij.symm
    all_goals try solve | exfalso; exact hxy.ne hij | exfalso; exact hxy.ne hij.symm
    all_goals exact (by decide : ¬ (_ = _)) hdepth |>.elim
  have hab := hba.symm
  have hbx := hxb.symm
  have hed' := hed
  have hdu := hud.symm
  have hadj (i : ZMod 7) : G.Adj (q i) (q (i+1)) := by fin_cases i <;> assumption
  exact ⟨⟨q,hinj,hadj⟩,rfl,rfl,rfl⟩

private lemma Model208.no_within_three (C : Model208 G) (noSeven : IsEmpty (Cycle7 G))
    (u : V) : within G u 3 = 0 := by
  apply sum_eq_zero
  intro x hx
  by_contra! h
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
  obtain ⟨c,_⟩ := cycle7_of_third_edge G C.close C.regular (by have := C.size; omega) hx hy hxy
  exact noSeven.false c

private lemma direction_total_unique (C : Model208 G) {u v : V}
    (unique : ∀ r ∈ active G, ∀ i < 3, ∀ x ∈ layer G r (i+1),
      (nbr G (layer G r i) x).card = 1)
    (hv : v ∈ layer G u 1) :
    (dirOuter G u v).card + dirLoss G u v = 27 := by
  have hu := adj_active G ((layer_one_adj G).mp hv)
  have hbit (x : V) (hx : x ∈ layer G u 3) : branch G u v 2 x ≤ 1 :=
    branch_le_one G unique (by decide) hv hx
  have hnext (x : V) (hx : x ∈ layer G u 3) :
      (nbr G (layer G u 4) x).card + (nbr G (layer G u 3) x).card = 3 := by
    have hd := (nbr_degree_partition G hx).trans (C.regular x ((mem_layer G).mp hx).1)
    rw [unique u hu 2 (by decide) x hx] at hd
    change 1 + (nbr G (layer G u 3) x).card + (nbr G (layer G u 4) x).card = 4 at hd
    omega
  have hloss : dirLoss G u v = ∑ x ∈ layer G u 3,
      (nbr G (layer G u 3) x).card * branch G u v 2 x := by
    rw [dirLoss,thirdDir,sum_filter]
    apply sum_congr rfl
    intro x hx
    have := hbit x hx
    split_ifs with h <;> have h' : branch G u v 2 x = 0 ∨ branch G u v 2 x = 1 := by omega
    all_goals rcases h' with h' | h' <;> simp_all
  have hcard : (dirOuter G u v).card = ∑ x ∈ layer G u 4, branch G u v 3 x := by
    have he : dirOuter G u v = (layer G u 4).filter (fun x => 0 < branch G u v 3 x) := by
      ext x
      constructor
      · intro hx
        obtain ⟨_,hvx⟩ := mem_filter.mp hx
        obtain ⟨_,hb,hx₄⟩ := mem_filter.mp hvx
        exact mem_filter.mpr ⟨hx₄,hb⟩
      · intro hx
        obtain ⟨hx,hb⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨layer4_outer G hx,mem_filter.mpr ⟨hv,hb,hx⟩⟩
    rw [he,card_eq_sum_ones,sum_filter]
    apply sum_congr rfl
    intro x hx
    have := branch_le_one G unique (by decide : 3 ≤ 3) hv hx
    split_ifs <;> omega
  rw [hcard,sum_branch_succ G,hloss,← sum_add_distrib]
  calc
    _ = ∑ x ∈ layer G u 3, 3 * branch G u v 2 x := sum_congr rfl (fun x hx => by
      rw [← Nat.add_mul, hnext x hx])
    _ = _ := by
      rw [← mul_sum,branch_total_shallow G C.close C.regular (by have := C.size; omega) hv]
      decide

private lemma outer_complement_count (C : Model208 G) {u x y : V}
    (hu : u ∈ active G) (hx : x ∈ outer G u) (hy : y ∈ outer G u) (hxy : G.Adj x y)
    (hdir : Disjoint (directions G u x) (directions G u y)) :
    (directions G u x).card + (directions G u y).card = 4 := by
  have he : directions G u x ∪ directions G u y = layer G u 1 :=
    Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
      (outer_cover G C.close hx hy hxy)
  rw [← card_union_of_disjoint hdir,he,layer_one,card_neighborFinset_eq_degree,C.regular u hu]

private lemma Model208.outer_pos_unique (C : Model208 G) {u : V}
    (hu : u ∈ active G)
    (ha : ∀ x ∈ outer G u, (directions G u x).card = aCount G u x)
    {x : V} (hx : x ∈ outer G u) : 0 < aCount G u x := by
  by_contra! h
  have hb : bCount G u x = 4 := by have := outer_ab G C.regular hx; omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (nbr G (outer G u) x).card by change 0 < bCount G u x; omega)
  obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
  have hc := (card_le_card (outer_cover G C.close hx hy hxy)).trans (card_union_le _ _)
  rw [layer_one,card_neighborFinset_eq_degree,C.regular u hu,ha x hx,ha y hy] at hc
  have hby : 0 < bCount G u y := card_pos.mpr ⟨x,(mem_nbr G).mpr ⟨hx,hxy.symm⟩⟩
  have := outer_ab G C.regular hy
  omega

private lemma Model208.one_three_count (C : Model208 G) {u v : V}
    (hu : u ∈ active G) (hv : v ∈ layer G u 1)
    (ha : ∀ x ∈ outer G u, (directions G u x).card = aCount G u x)
    (hdis : ∀ {x y : V}, x ∈ outer G u → y ∈ outer G u → G.Adj x y →
      Disjoint (directions G u x) (directions G u y)) :
    3*(byParents G u (dirOuter G u v) 1).card +
      (byParents G u (dirOuter G u v) 3).card = (byParents G u (outer G u) 3).card := by
  let S := byParents G u (dirOuter G u v) 1
  let T := missedTriples G u v
  let U := outer G u
  have hST (x : V) (hx : x ∈ S) : nbr G T x = nbr G U x := by
    obtain ⟨hx,hx₁⟩ := mem_filter.mp hx
    obtain ⟨hx,hvx⟩ := mem_filter.mp hx
    ext y
    constructor
    · intro hy
      obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
      exact (mem_nbr G).mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,hxy⟩
    · intro hy
      obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
      have hc := outer_complement_count G C hu hx hy hxy (hdis hx hy hxy)
      rw [ha x hx,ha y hy] at hc
      change aCount G u x = 1 at hx₁
      exact (mem_nbr G).mpr ⟨mem_filter.mpr
        ⟨mem_filter.mpr ⟨hy,show aCount G u y = 3 by omega⟩,
        Finset.disjoint_left.mp (hdis hx hy hxy) hvx⟩,hxy⟩
  have hTS (y : V) (hy : y ∈ T) : nbr G S y = nbr G U y := by
    obtain ⟨hy,hvy⟩ := mem_filter.mp hy
    obtain ⟨hy,hy₃⟩ := mem_filter.mp hy
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hyx⟩ := (mem_nbr G).mp hx
      exact (mem_nbr G).mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,hyx⟩
    · intro hx
      obtain ⟨hx,hyx⟩ := (mem_nbr G).mp hx
      have hc := outer_complement_count G C hu hy hx hyx (hdis hy hx hyx)
      rw [ha x hx,ha y hy] at hc
      change aCount G u y = 3 at hy₃
      have hn := mem_union.mp (outer_cover G C.close hy hx hyx hv)
      exact (mem_nbr G).mpr ⟨mem_filter.mpr
        ⟨mem_filter.mpr ⟨hx,hn.resolve_left hvy⟩,show aCount G u x = 1 by omega⟩,hyx⟩
  have he := cross_swap G S T
  rw [sum_congr rfl (fun x hx => congrArg card (hST x hx)),
    sum_congr rfl (fun y hy => congrArg card (hTS y hy))] at he
  change (∑ x ∈ S, bCount G u x) = ∑ y ∈ T, bCount G u y at he
  have hb₁ (x : V) (hx : x ∈ S) : bCount G u x = 3 := by
    have h := outer_ab G C.regular (mem_filter.mp (mem_filter.mp hx).1).1
    have h₁ : aCount G u x = 1 := (mem_filter.mp hx).2
    omega
  have hb₃ (x : V) (hx : x ∈ T) : bCount G u x = 1 := by
    have h := outer_ab G C.regular (mem_filter.mp (mem_filter.mp hx).1).1
    have h₃ : aCount G u x = 3 := (mem_filter.mp (mem_filter.mp hx).1).2
    omega
  rw [sum_congr rfl hb₁,sum_congr rfl hb₃,sum_const,sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,mul_one] at he
  have hP : byParents G u (dirOuter G u v) 3 =
      (byParents G u U 3).filter (fun x => v ∈ directions G u x) := by
    ext x
    simp [byParents,dirOuter,U]; tauto
  have hc := card_filter_add_card_filter_not (s := byParents G u U 3)
    (p := fun x => v ∈ directions G u x)
  rw [← hP] at hc
  change _ + T.card = (byParents G u U 3).card at hc
  change 3*S.card + (byParents G u (dirOuter G u v) 3).card = (byParents G u U 3).card
  omega

private lemma four_parent_dir_count (C : Model208 G) {u v : V} (hu : u ∈ active G)
    (hv : v ∈ layer G u 1)
    (ha : ∀ x ∈ outer G u, (directions G u x).card = aCount G u x) :
    byParents G u (dirOuter G u v) 4 = byParents G u (outer G u) 4 := by
  ext x
  simp only [byParents,dirOuter,mem_filter]
  constructor
  · tauto
  · intro ⟨hx,hx₄⟩
    have hL : (layer G u 1).card = 4 := by rw [layer_one,card_neighborFinset_eq_degree,C.regular u hu]
    have hA : (directions G u x).card = 4 := (ha x hx).trans hx₄
    have he : directions G u x = layer G u 1 :=
      eq_of_subset_of_card_le (filter_subset _ _) (hL.trans hA.symm).le
    exact ⟨⟨hx,he.symm ▸ hv⟩,hx₄⟩

private lemma dirOverlap_eq_zero {u v : V}
    (hdis : ∀ {x y : V}, x ∈ outer G u → y ∈ outer G u → G.Adj x y →
      Disjoint (directions G u x) (directions G u y)) :
    dirOverlap G u v = 0 := by
  apply sum_eq_zero
  intro x hx
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
  obtain ⟨hx,hvx⟩ := mem_filter.mp hx
  obtain ⟨hy,hvy⟩ := mem_filter.mp hy
  exact Finset.disjoint_left.mp (hdis hx hy hxy) hvx hvy

private lemma Model208.large_girth_local (C : Model208 G) {u : V} (hu : u ∈ active G)
    (unique : ∀ r ∈ active G, ∀ i < 3, ∀ x ∈ layer G r (i+1),
      (nbr G (layer G r i) x).card = 1)
    (noWithin : ∀ v, within G v 3 = 0) :
    weightedOuter G u = 384 := by
  let U := outer G u
  let L := layer G u 1
  let n := fun i => (byParents G u U i).card
  let r := fun v => (byParents G u (dirOuter G u v) 1).card
  let t := fun v => (byParents G u (dirOuter G u v) 3).card
  have ha (x : V) (hx : x ∈ U) : (directions G u x).card = aCount G u x :=
    directions_eq_aCount G hu unique hx
  have hpos (x : V) (hx : x ∈ U) : 0 < aCount G u x := C.outer_pos_unique G hu ha hx
  have hdis {x y : V} (_hx : x ∈ U) (_hy : y ∈ U) (hxy : G.Adj x y) :
      Disjoint (directions G u x) (directions G u y) :=
    direction_disjoint G (fun v _ => noWithin v) hxy
  obtain ⟨h₁,h₂,_⟩ := C.shallow G hu
  obtain ⟨hU,hA,hB⟩ := outer_stats G C.regular hu h₁ h₂ (unique u hu)
  rw [C.active_card G] at hU
  rw [noWithin u] at hA hB
  rw [C.size] at hB
  change 104 = 53 + U.card at hU
  change (∑ x ∈ U, aCount G u x) + 0 = 108 at hA
  have hB' : (∑ x ∈ U, bCount G u x) = 96 := by
    change 2*208 + 0 = 320 + (∑ x ∈ U, bCount G u x) at hB
    omega
  obtain ⟨hp,_,_⟩ := parent_counting G C.regular hpos (Subset.rfl : U ⊆ U)
  change (∑ x ∈ U, aCount G u x) + n 1 = 2*U.card + n 3 + 2*n 4 at hp
  have hcross (v : V) (hv : v ∈ L) : 3*r v + t v = n 3 := C.one_three_count G hu hv ha hdis
  have hdir (v : V) (hv : v ∈ L) : 4*r v + 6 = n 3 + 2*n 4 := by
    have htot := direction_total_unique G C unique hv
    have hl : dirLoss G u v = 0 := sum_eq_zero (fun x hx =>
      sum_eq_zero_iff.mp (noWithin u) x (mem_filter.mp hx).1)
    rw [hl] at htot
    have hw := dir_weight G C.close hv
    rw [dirOverlap_eq_zero G hdis,hB'] at hw
    obtain ⟨_,_,hq⟩ := parent_counting G C.regular hpos (filter_subset _ _ : dirOuter G u v ⊆ U)
    change (∑ x ∈ dirOuter G u v, bCount G u x) + t v +
      2*(byParents G u (dirOuter G u v) 4).card = 2*(dirOuter G u v).card + r v at hq
    rw [four_parent_dir_count G C hu hv ha] at hq
    change _ + t v + 2*n 4 = _ at hq
    have := hcross v hv
    omega
  have hsum (i : ℕ) :
      (∑ v ∈ L, (byParents G u (dirOuter G u v) i).card) = n i * i := by
    rw [direction_parent_sum G]
    change (∑ x ∈ byParents G u U i, (directions G u x).card) = _
    have he (x : V) (hx : x ∈ byParents G u U i) : (directions G u x).card = i := by
      obtain ⟨hx,hxi⟩ := mem_filter.mp hx
      exact (ha x hx).trans hxi
    rw [sum_congr rfl he,sum_const,Nat.nsmul_eq_mul]
  have hR : (∑ v ∈ L, r v) = n 1 := by simpa only [mul_one] using hsum 1
  have hL : L.card = 4 := by
    rw [show L = layer G u 1 by rfl,layer_one,card_neighborFinset_eq_degree,C.regular u hu]
  have hR₄ (v : V) (hv : v ∈ L) : n 1 = 4*r v := by
    rw [← hR,sum_congr rfl (g := fun _ => r v) (fun w hw => by
      have := hdir v hv
      have := hdir w hw
      omega),sum_const,Nat.nsmul_eq_mul,hL]
  have hT : (∑ v ∈ L, t v) = n 3 * 3 := hsum 3
  have hbound : n 3 = 3*n 1 := by
    have h := sum_congr (s₁ := L) rfl hcross
    simp only [sum_add_distrib,← mul_sum,hR,hT,sum_const,Nat.nsmul_eq_mul,hL] at h
    omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < L.card by omega)
  have := hR₄ v hv
  have hn₁ : n 1 = 0 := by omega
  have hn₃ : n 3 = 0 := by omega
  have hval (x y : V) (hx : x ∈ U) (hy : y ∈ nbr G U x) :
      outerPaths G u x * outerPaths G u y = 4 := by
    obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
    have hval' (z w : V) (hz : z ∈ U) (hw : w ∈ U) (hzw : G.Adj z w) : aCount G u z = 2 := by
      have h₁ : aCount G u z ≠ 1 := fun h => notMem_empty z
        (card_eq_zero.mp hn₁ ▸ mem_filter.mpr ⟨hz,h⟩)
      have h₃ : aCount G u z ≠ 3 := fun h => notMem_empty z
        (card_eq_zero.mp hn₃ ▸ mem_filter.mpr ⟨hz,h⟩)
      have hpos := hpos z hz
      have hb : 0 < bCount G u z := card_pos.mpr ⟨w,(mem_nbr G).mpr ⟨hw,hzw⟩⟩
      have := outer_ab G C.regular hz
      omega
    rw [← aCount_eq_outerPaths G (unique u hu) hx,← aCount_eq_outerPaths G (unique u hu) hy,
      hval' x y hx hy hxy,hval' y x hy hx hxy.symm]
  unfold weightedOuter
  rw [sum_congr (s₁ := U) rfl (fun x hx => sum_congr rfl (hval x · hx ·))]
  simp only [sum_const,Nat.nsmul_eq_mul,← sum_mul]
  change (∑ x ∈ U, bCount G u x)*4 = 384
  rw [hB']

private lemma Model208.excludes_large_girth (C : Model208 G)
    (noSix : IsEmpty (Cycle6 G)) (noSeven : IsEmpty (Cycle7 G)) : False := by
  have hno := C.no_within_three G noSeven
  have hunique := fun u hu => C.third_parents_of_no_six G noSix (u := u) hu
  obtain ⟨h3,_,h5⟩ := no_short_cycles_of_edge_count G C.close C.regular (by have := C.size; omega)
  obtain ⟨q,hq⟩ := nine_count_dvd G (fun p => no_short_odd_walk G h3 h5 noSeven p)
  rw [sum_congr rfl (fun u hu => C.large_girth_local G hu hunique hno),
    sum_const,Nat.nsmul_eq_mul,C.active_card G] at hq
  omega

private lemma Model208.has_six_or_seven (C : Model208 G) :
    Nonempty (Cycle6 G) ∨ Nonempty (Cycle7 G) := by
  by_contra! h
  exact C.excludes_large_girth G h.1 h.2

/-! ### Seven-cycles and directions -/

private lemma Model208.active_reachable (C : Model208 G) {u v : V}
    (hu : u ∈ active G) (hv : v ∈ active G) : G.Reachable u v := by
  obtain ⟨a,ha⟩ := card_pos.mp (by simp [card_neighborFinset_eq_degree,C.regular u hu] :
    0 < (G.neighborFinset u).card)
  obtain ⟨b,hb⟩ := card_pos.mp (by simp [card_neighborFinset_eq_degree,C.regular v hv] :
    0 < (G.neighborFinset v).card)
  have hua := (mem_neighborFinset G _ _).mp ha
  have hvb := (mem_neighborFinset G _ _).mp hb
  obtain ⟨x,hx,y,hy,hclose⟩ := close_edges G C.close hua hvb
  obtain ⟨p,_⟩ := exists_walk_of_edist_ne_top (hclose.trans_le le_top).ne
  have hl : G.Reachable u x := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨Walk.nil⟩
    · exact ⟨hua.toWalk⟩
  have hr : G.Reachable y v := by
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨Walk.nil⟩
    · exact ⟨hvb.symm.toWalk⟩
  exact hl.trans ((show G.Reachable x y from ⟨p⟩).trans hr)

private lemma Model208.cycle7_layers (C : Model208 G) (c : Cycle7 G) :
    c.1 1 ∈ layer G (c.1 0) 1 ∧ c.1 2 ∈ layer G (c.1 0) 2 ∧
    c.1 3 ∈ layer G (c.1 0) 3 ∧ c.1 4 ∈ layer G (c.1 0) 3 ∧
    c.1 5 ∈ layer G (c.1 0) 2 ∧ c.1 6 ∈ layer G (c.1 0) 1 := by
  have ⟨ha,hb,hc⟩ := C.three G (c.2.2 0) (c.2.2 1) (c.2.2 2)
    (c.2.1.ne (by decide)) (c.2.1.ne (by decide))
  have ⟨hf,he,hd⟩ := C.three G (c.2.2 6).symm (c.2.2 5).symm (c.2.2 4).symm
    (c.2.1.ne (by decide)) (c.2.1.ne (by decide))
  exact ⟨ha,hb,hc,hd,he,hf⟩

private lemma Model208.third_dir_of_chain (C : Model208 G) {u a b x : V}
    (e₀ : G.Adj u a) (e₁ : G.Adj a b) (e₂ : G.Adj b x)
    (h₀ : u ≠ b) (h₁ : a ≠ x) : x ∈ thirdDir G u a := by
  obtain ⟨ha,_,hx⟩ := C.three G e₀ e₁ e₂ h₀ h₁
  have hx' := two_steps_of_edge_count G C.close C.regular (by have := C.size; omega) e₁ e₂ h₁
  exact (third_dir_iff G ha).mpr ⟨hx,hx'⟩

private lemma Model208.cycle7_h_positive (C : Model208 G) (c : Cycle7 G) :
    0 < within G (c.1 0) 3 := by
  obtain ⟨_,_,hx,hy,_,_⟩ := C.cycle7_layers G c
  have h := card_pos.mpr ⟨c.1 4,(mem_nbr G).mpr ⟨hy,c.2.2 3⟩⟩
  exact h.trans_le (single_le_sum (f := fun x => (nbr G (layer G (c.1 0) 3) x).card)
    (fun _ _ => Nat.zero_le _) hx)

private lemma Model208.cycle7_loss_pos (C : Model208 G) (c : Cycle7 G) :
    0 < dirLoss G (c.1 0) (c.1 1) := by
  have h := C.third_dir_of_chain G (c.2.2 0) (c.2.2 1) (c.2.2 2)
    (c.2.1.ne (by decide)) (c.2.1.ne (by decide))
  have hy := (C.cycle7_layers G c).2.2.2.1
  exact (card_pos.mpr ⟨c.1 4,(mem_nbr G).mpr ⟨hy,c.2.2 3⟩⟩).trans_le
    (single_le_sum (f := fun x => (nbr G (layer G (c.1 0) 3) x).card)
      (fun _ _ => Nat.zero_le _) h)

private lemma Model208.third_dir_independent (C : Model208 G) {u v x y : V}
    (hv : v ∈ layer G u 1) (hx : x ∈ thirdDir G u v) (hy : y ∈ thirdDir G u v)
    (hxy : G.Adj x y) : False :=
  within_zero_adj G (C.shallow G ((mem_layer G).mp hv).1).2.1
    ((third_dir_iff G hv).mp hx).2 ((third_dir_iff G hv).mp hy).2 hxy

private abbrev ThirdUniqueSeven : Prop :=
  ∀ u, 0 < within G u 3 → ∀ x ∈ layer G u 3, (nbr G (layer G u 2) x).card = 1

private lemma Model208.cycle7_arc_unique (C : Model208 G)
    (unique : ThirdUniqueSeven G) {c d : Cycle7 G}
    (h0 : c.1 0 = d.1 0) (h3 : c.1 3 = d.1 3) :
    c.1 1 = d.1 1 ∧ c.1 2 = d.1 2 := by
  obtain ⟨hc1,hc2,hc3,_,_,_⟩ := C.cycle7_layers G c
  obtain ⟨hd1,hd2,_,_,_,_⟩ := C.cycle7_layers G d
  rw [← h0] at hd1 hd2
  have hu := adj_active G (c.2.2 0)
  have h2 : c.1 2 = d.1 2 := parent_ident G
    (unique _ (C.cycle7_h_positive G c) _ hc3) hc2 hd2
    (c.2.2 2).symm (h3 ▸ (d.2.2 2).symm)
  have h1 : c.1 1 = d.1 1 := parent_ident G
    ((C.shallow G hu).2.2 1 (by decide) _ hc2) hc1 hd1
    (c.2.2 1).symm (h2 ▸ (d.2.2 1).symm)
  exact ⟨h1,h2⟩

private lemma Model208.cycle7_eq_of_opposite (C : Model208 G)
    (unique : ThirdUniqueSeven G) {c d : Cycle7 G}
    (h0 : c.1 0 = d.1 0) (h3 : c.1 3 = d.1 3) (h4 : c.1 4 = d.1 4) :
    c = d := by
  obtain ⟨h1,h2⟩ := C.cycle7_arc_unique G unique h0 h3
  have hRev := C.cycle7_arc_unique G unique
    (c := indexedCycleReindex G c (0,true)) (d := indexedCycleReindex G d (0,true)) h0 h4
  have h6 : c.1 6 = d.1 6 := hRev.1
  have h5 : c.1 5 = d.1 5 := hRev.2
  apply Subtype.ext
  funext i
  fin_cases i <;> assumption

private lemma Model208.third_dir_unique (C : Model208 G) (unique : ThirdUniqueSeven G)
    {u v w x : V} (hu : u ∈ active G) (hH : 0 < within G u 3)
    (hv : v ∈ layer G u 1) (hw : w ∈ layer G u 1)
    (hxv : x ∈ thirdDir G u v) (hxw : x ∈ thirdDir G u w) : v = w := by
  obtain ⟨hx,hxv⟩ := (third_dir_iff G hv).mp hxv
  obtain ⟨_,hxw⟩ := (third_dir_iff G hw).mp hxw
  have hs := branch_sum G hu hx
  rw [paths_three_eq_parents G hu (C.shallow G hu).2.2,unique u hH x hx] at hs
  have hposV := paths_pos G hxv
  have hposW := paths_pos G hxw
  rw [← branch_eq_paths G hv hx hxv] at hposV
  rw [← branch_eq_paths G hw hx hxw] at hposW
  by_contra hne
  have hsub : ({v,w} : Finset V) ⊆ layer G u 1 := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨hv,hw⟩
  have h := sum_le_sum_of_subset_of_nonneg hsub
    (f := fun y => branch G u y 2 x) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (notMem_singleton.mpr hne),sum_singleton,hs] at h
  omega

private lemma Model208.dirLoss_le (C : Model208 G) {u v : V} (hv : v ∈ layer G u 1) :
    2 * dirLoss G u v ≤ within G u 3 := by
  let S := layer G u 3
  let T := thirdDir G u v
  have hTS : T ⊆ S := filter_subset _ _
  have hInd (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ T) : ¬ G.Adj x y :=
    C.third_dir_independent G hv hx hy
  have h := internalCount_sdiff G S T hTS hInd
  change within G u 3 = internalCount G (S \ T) + 2 * dirLoss G u v at h
  omega

private abbrev RootedSeven (u : V) := { c : Cycle7 G // c.1 0 = u }

private abbrev EdgeSeven (u v : V) := { c : Cycle7 G // c.1 0 = u ∧ c.1 1 = v }

private def Model208.rootedSevenEquiv (C : Model208 G) (unique : ThirdUniqueSeven G)
    (u : V) : RootedSeven G u ≃ ↥(adjPairs G (layer G u 3) (layer G u 3)) := by
  let f (c : RootedSeven G u) : ↥(adjPairs G (layer G u 3) (layer G u 3)) := by
    obtain ⟨_,_,hx,hy,_,_⟩ := C.cycle7_layers G c.1
    rw [c.2] at hx hy
    exact ⟨(c.1.1 3,c.1.1 4),(mem_adjPairs G).mpr ⟨hx,hy,c.1.2.2 3⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro c d hd
    apply Subtype.ext
    exact C.cycle7_eq_of_opposite G unique (c.2.trans d.2.symm)
      (congrArg (fun x => x.val.1) hd) (congrArg (fun x => x.val.2) hd)
  · intro p
    obtain ⟨hx,hy,hxy⟩ := (mem_adjPairs G).mp p.2
    obtain ⟨c,h0,h3,h4⟩ := cycle7_of_third_edge G C.close C.regular (by have := C.size; omega) hx hy hxy
    exact ⟨⟨c,h0⟩,Subtype.ext (Prod.ext h3 h4)⟩

private def Model208.edgeSevenEquiv (C : Model208 G) (unique : ThirdUniqueSeven G)
    {u v : V} (hv : v ∈ layer G u 1) :
    EdgeSeven G u v ≃ ↥(adjPairs G (thirdDir G u v) (layer G u 3)) := by
  let f (c : EdgeSeven G u v) : ↥(adjPairs G (thirdDir G u v) (layer G u 3)) := by
    have hx := C.third_dir_of_chain G (c.1.2.2 0) (c.1.2.2 1) (c.1.2.2 2)
      (c.1.2.1.ne (by decide)) (c.1.2.1.ne (by decide))
    have hy := (C.cycle7_layers G c.1).2.2.2.1
    change c.1.1 3 ∈ thirdDir G (c.1.1 0) (c.1.1 1) at hx
    rw [c.2.1,c.2.2] at hx
    rw [c.2.1] at hy
    exact ⟨(c.1.1 3,c.1.1 4),(mem_adjPairs G).mpr ⟨hx,hy,c.1.2.2 3⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro c d hd
    apply Subtype.ext
    exact C.cycle7_eq_of_opposite G unique (c.2.1.trans d.2.1.symm)
      (congrArg (fun x => x.val.1) hd) (congrArg (fun x => x.val.2) hd)
  · intro p
    obtain ⟨hx,hy,hxy⟩ := (mem_adjPairs G).mp p.2
    obtain ⟨c,h0,h3,h4⟩ := cycle7_of_third_edge G C.close C.regular (by have := C.size; omega)
      (mem_filter.mp hx).1 hy hxy
    have hc := C.third_dir_of_chain G (c.2.2 0) (c.2.2 1) (c.2.2 2)
      (c.2.1.ne (by decide)) (c.2.1.ne (by decide))
    have hc' : p.1.1 ∈ thirdDir G u (c.1 1) := h0 ▸ h3 ▸ hc
    have hv' : c.1 1 ∈ layer G u 1 := h0 ▸ (C.cycle7_layers G c).1
    have hH : 0 < within G u 3 := h0 ▸ C.cycle7_h_positive G c
    have hu := adj_active G ((layer_one_adj G).mp hv)
    have h1 := C.third_dir_unique G unique hu hH hv' hv hc' hx
    exact ⟨⟨c,h0,h1⟩,Subtype.ext (Prod.ext h3 h4)⟩

private lemma Model208.dirLoss_symm (C : Model208 G) (unique : ThirdUniqueSeven G)
    {u v : V} (huv : G.Adj u v) : dirLoss G u v = dirLoss G v u := by
  let f (a b : V) (c : EdgeSeven G a b) : EdgeSeven G b a :=
    ⟨indexedCycleReindex G c.1 (1,true),c.2.2,c.2.1⟩
  have hInv (a b : V) (c : EdgeSeven G a b) : f b a (f a b c) = c := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change c.1.1 (indexedCycleIndex (1,true) (indexedCycleIndex (1,true) i)) = c.1.1 i
    simp [indexedCycleIndex]
  let eqv : EdgeSeven G u v ≃ EdgeSeven G v u := ⟨f u v,f v u,hInv u v,hInv v u⟩
  have hc := Fintype.card_congr eqv
  rw [Fintype.card_congr (C.edgeSevenEquiv G unique ((layer_one_adj G).mpr huv)),
    Fintype.card_congr (C.edgeSevenEquiv G unique ((layer_one_adj G).mpr huv.symm)),
    Fintype.card_coe,Fintype.card_coe,adjPairs_card G,adjPairs_card G] at hc
  exact hc

private lemma Model208.overlap_upper (C : Model208 G) (unique : ThirdUniqueSeven G)
    {u v : V} (huv : G.Adj u v) :
    dirOverlap G u v + 2 * dirLoss G u v ≤ within G v 3 := by
  let S := layer G v 3
  let T := thirdDir G v u
  let U := dirOuter G u v
  have hv := (layer_one_adj G).mpr huv.symm
  have hTS : T ⊆ S := filter_subset _ _
  have hU : U ⊆ S \ T := by
    intro x hx
    have ⟨_,hx₄,hx₃⟩ := (mem_directions_iff G).mp (mem_filter.mp hx).2
    exact mem_sdiff.mpr ⟨hx₃,fun ht =>
      layer_ne G (by decide) hx₄ ((third_dir_iff G hv).mp ht).2 rfl⟩
  have hInd (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ T) : ¬ G.Adj x y :=
    C.third_dir_independent G hv hx hy
  have hs := internalCount_sdiff G S T hTS hInd
  have hm : internalCount G U ≤ internalCount G (S \ T) := by
    have hn (x : V) : nbr G U x ⊆ nbr G (S \ T) x := by
      intro y hy
      obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
      exact (mem_nbr G).mpr ⟨hU hy,hxy⟩
    apply (sum_le_sum (fun x _ => card_le_card (hn x))).trans
    exact sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => Nat.zero_le _)
  rw [C.dirLoss_symm G unique huv]
  change dirOverlap G u v + 2 * dirLoss G v u ≤ within G v 3
  change within G v 3 = internalCount G (S \ T) + 2 * dirLoss G v u at hs
  change dirOverlap G u v ≤ internalCount G (S \ T) at hm
  omega

omit [DecidableEq V] in
private lemma internalCount_even (S : Finset V) : 2 ∣ internalCount G S := by
  let E := adjPairs G S S
  let rank := Fintype.equivFin V
  let less := fun p : V × V => rank p.1 < rank p.2
  have hswap (p : V × V) : p.swap ∈ E ↔ p ∈ E := by
    simp only [E,mem_adjPairs,Prod.fst_swap,Prod.snd_swap,G.adj_comm]
    tauto
  have hne (p : V × V) (hp : p ∈ E) : rank p.1 ≠ rank p.2 :=
    rank.injective.ne ((mem_adjPairs G).mp hp).2.2.ne
  have hcard : (E.filter less).card = (E.filter (fun p => ¬ less p)).card := by
    apply card_bij (fun p _ => p.swap)
    · intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(hswap p).mpr hp,not_lt_of_ge (le_of_lt hp')⟩
    · intro p _ q _ h
      exact Prod.swap_injective h
    · intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      exact ⟨p.swap,mem_filter.mpr ⟨(hswap p).mpr hp,
        lt_of_le_of_ne (le_of_not_gt hp') (hne p hp).symm⟩,Prod.swap_swap _⟩
  have h := card_filter_add_card_filter_not (s := E) (p := less)
  have he : E.card = internalCount G S := adjPairs_card G S S
  omega

private lemma Model208.seven_count_dvd (C : Model208 G) (unique : ThirdUniqueSeven G) :
    14 ∣ ∑ u ∈ active G, within G u 3 := by
  let f (c : Cycle7 G) : Σ u : ↥(active G), RootedSeven G u.1 :=
    ⟨⟨c.1 0,adj_active G (c.2.2 0)⟩,c,rfl⟩
  let e : Cycle7 G ≃ (Σ u : ↥(active G), RootedSeven G u.1) := by
    refine ⟨f,fun p => p.2.1,fun _ => rfl,?_⟩
    rintro ⟨⟨u,hu⟩,c,hc⟩
    change c.1 0 = u at hc
    subst u
    rfl
  have hc := card_indexedCycles_dvd G (n := 7) (by decide)
  rw [Fintype.card_congr e,Fintype.card_sigma] at hc
  have h (u : ↥(active G)) : Fintype.card (RootedSeven G u.1) = within G u.1 3 := by
    rw [Fintype.card_congr (C.rootedSevenEquiv G unique u.1),Fintype.card_coe,adjPairs_card G]
    rfl
  simp only [h] at hc
  rw [← sum_subtype (active G) (fun _ => Iff.rfl) (fun x => within G x 3)] at hc
  exact hc

private lemma Model208.outer_defect_balance (C : Model208 G) {u : V} (hu : u ∈ active G) :
    let U := outer G u
    let w := outerPaths G u
    let a := aCount G u
    let b := bCount G u
    let A := directions G u
    2*(∑ x ∈ U, sqDef G u x) + 2*(∑ x ∈ U, (w x - (A x).card)*b x) +
      (∑ v ∈ layer G u 1, dirOverlap G u v) + 4*(∑ x ∈ U, b x) =
      8*U.card + 2*(∑ x ∈ U, (w x - a x)*b x) := by
  dsimp only
  let U := outer G u
  let L := layer G u 1
  let w := outerPaths G u
  let a := aCount G u
  let b := bCount G u
  let A := directions G u
  have hL : L.card = 4 := by rw [show L = layer G u 1 by rfl,layer_one,card_neighborFinset_eq_degree,C.regular u hu]
  have hsum := sum_congr (s₁ := L) rfl (fun v hv => dir_weight G C.close hv)
  rw [← mul_sum,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,hL] at hsum
  have hd : (∑ v ∈ L, ∑ x ∈ dirOuter G u v, b x) = ∑ x ∈ U, (A x).card*b x := by
    simp only [dirOuter,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_ite_of_subset L (A x) (filter_subset _ _) (fun _ => b x)]
    simp
  change 2*(∑ v ∈ L, ∑ x ∈ dirOuter G u v, b x) =
    4*(∑ x ∈ U, b x) + (∑ v ∈ L, dirOverlap G u v) at hsum
  rw [hd] at hsum
  have ht (x : V) (hx : x ∈ U) :
      sqDef G u x + (w x - (A x).card)*b x + (A x).card*b x =
        4 + (w x - a x)*b x := by
    have ha : a x ≤ w x := outerPaths_parent G hx
    have hA : (A x).card ≤ w x := directions_le G hu
    have hab : a x*b x ≤ 4 := (outer_product_eq_four (outer_ab G C.regular hx)).1
    unfold sqDef
    change (4-a x*b x) + (w x - (A x).card)*b x + (A x).card*b x = _
    rw [add_assoc,← Nat.add_mul,Nat.sub_add_cancel hA]
    have hl : w x*b x = (w x-a x)*b x + a x*b x := by
      rw [← Nat.add_mul,Nat.sub_add_cancel ha]
    omega
  have he := sum_congr (s₁ := U) rfl ht
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at he
  change 2*(∑ x ∈ U, sqDef G u x) + 2*(∑ x ∈ U, (w x - (A x).card)*b x) +
    (∑ v ∈ L, dirOverlap G u v) + 4*(∑ x ∈ U, b x) =
    8*U.card + 2*(∑ x ∈ U, (w x - a x)*b x)
  omega

private lemma Model208.sum_dirLoss_of_unique (C : Model208 G) {u : V} (hu : u ∈ active G)
    (unique : ∀ x ∈ layer G u 3, (nbr G (layer G u 2) x).card = 1) :
    (∑ v ∈ layer G u 1, dirLoss G u v) = within G u 3 := by
  simp only [dirLoss,thirdDir,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have hp : (∑ v ∈ layer G u 1, branch G u v 2 x) = 1 :=
    (branch_sum G hu hx).trans ((paths_three_eq_parents G hu (C.shallow G hu).2.2).trans (unique x hx))
  calc
    _ = ∑ v ∈ layer G u 1, (nbr G (layer G u 3) x).card * branch G u v 2 x := by
      apply sum_congr rfl
      intro v hv
      have h := (single_le_sum (f := fun v => branch G u v 2 x)
        (fun _ _ => Nat.zero_le _) hv).trans_eq hp
      by_cases h' : 0 < branch G u v 2 x
      · have hb : branch G u v 2 x = 1 := by omega
        simp [hb]
      · have hb : branch G u v 2 x = 0 := by omega
        simp [hb]
    _ = _ := by rw [← mul_sum,hp,mul_one]

private structure NoSix208 : Prop where
  model : Model208 G
  noSix : IsEmpty (Cycle6 G)

private lemma NoSix208.unique (C : NoSix208 G) {u : V} (hu : u ∈ active G) :
    ∀ i < 3, ∀ x ∈ layer G u (i+1), (nbr G (layer G u i) x).card = 1 :=
  C.model.third_parents_of_no_six G C.noSix hu

private lemma NoSix208.seven_unique (C : NoSix208 G) : ThirdUniqueSeven G := by
  intro u h x hx
  exact C.unique G (layer_root_active G hx (by decide)) 2 (by decide) x hx

private lemma NoSix208.direction_card (C : NoSix208 G) {u x : V}
    (hu : u ∈ active G) (hx : x ∈ outer G u) : (directions G u x).card = aCount G u x :=
  directions_eq_aCount G hu (fun _ => C.unique G) hx

private lemma NoSix208.outer_pos (C : NoSix208 G) {u x : V}
    (hu : u ∈ active G) (hx : x ∈ outer G u) : 0 < aCount G u x :=
  C.model.outer_pos_unique G hu (fun _ => C.direction_card G hu) hx

private lemma NoSix208.stats (C : NoSix208 G) {u : V} (hu : u ∈ active G) :
    (outer G u).card = 51 ∧
    (∑ x ∈ outer G u, aCount G u x) + within G u 3 = 108 ∧
    (∑ x ∈ outer G u, bCount G u x) = 96 + within G u 3 := by
  obtain ⟨h₁,h₂,_⟩ := C.model.shallow G hu
  obtain ⟨hU,hA,hB⟩ := outer_stats G C.model.regular hu h₁ h₂ (C.unique G hu)
  rw [C.model.active_card G] at hU
  rw [C.model.size] at hB
  exact ⟨by omega,hA,by omega⟩

private lemma NoSix208.parent_budget (C : NoSix208 G) {u : V} (hu : u ∈ active G) :
    let n := fun i => (byParents G u (outer G u) i).card
    n 3 + 2*n 4 + within G u 3 = 6 + n 1 ∧
    2*(n 1 + n 3 + 4*n 4) + (∑ v ∈ layer G u 1, dirOverlap G u v) +
      4*within G u 3 = 24 := by
  dsimp only
  let U := outer G u
  let n := fun i => (byParents G u U i).card
  obtain ⟨hU,hA,hB⟩ := C.stats G hu
  obtain ⟨hp,hd,_⟩ := parent_counting G C.model.regular (fun _ => C.outer_pos G hu)
    (Subset.rfl : U ⊆ U)
  have hdef := C.model.outer_defect_balance G hu
  dsimp only at hdef
  have hd₁ (x : V) (hx : x ∈ U) : (outerPaths G u x - (directions G u x).card)*bCount G u x = 0 := by
    rw [C.direction_card G hu hx,aCount_eq_outerPaths G (C.unique G hu) hx,Nat.sub_self,zero_mul]
  have hd₂ (x : V) (hx : x ∈ U) : (outerPaths G u x - aCount G u x)*bCount G u x = 0 := by
    rw [aCount_eq_outerPaths G (C.unique G hu) hx,Nat.sub_self,zero_mul]
  rw [sum_eq_zero hd₁,sum_eq_zero hd₂,hd,hU,hB] at hdef
  change n 3 + 2*n 4 + within G u 3 = 6 + n 1 ∧
    2*(n 1 + n 3 + 4*n 4) + (∑ v ∈ layer G u 1, dirOverlap G u v) +
      4*within G u 3 = 24
  change (∑ x ∈ U, aCount G u x) + n 1 = 2*U.card + n 3 + 2*n 4 at hp
  change U.card = 51 at hU
  change (∑ x ∈ U, aCount G u x) + within G u 3 = 108 at hA
  change 2*(n 1 + n 3 + 4*n 4) + _ + (∑ v ∈ layer G u 1, dirOverlap G u v)
    + 4*(96+within G u 3) = _ at hdef
  exact ⟨by omega,by omega⟩

private lemma NoSix208.direction_eq (C : NoSix208 G) {u v : V} (hv : v ∈ layer G u 1) :
    let n := fun i => (byParents G u (dirOuter G u v) i).card
    dirOverlap G u v + within G u 3 + 4*dirLoss G u v + 2*n 3 + 4*n 4 = 12 + 2*n 1 := by
  let T := dirOuter G u v
  let n := fun i => (byParents G u T i).card
  have hu := adj_active G ((layer_one_adj G).mp hv)
  have htot := direction_total_unique G C.model (fun _ => C.unique G) hv
  have hw := dir_weight G C.model.close hv
  rw [(C.stats G hu).2.2] at hw
  obtain ⟨_,_,hn⟩ := parent_counting G C.model.regular (fun _ => C.outer_pos G hu)
    (filter_subset _ _ : T ⊆ outer G u)
  change _ + n 3 + 2*n 4 = 2*T.card + n 1 at hn
  change dirOverlap G u v + within G u 3 + 4*dirLoss G u v + 2*n 3 + 4*n 4 = 12 + 2*n 1
  change 2*(∑ x ∈ T, bCount G u x) = _ at hw
  change T.card + dirLoss G u v = 27 at htot
  change (∑ x ∈ T, bCount G u x) + n 3 + 2*n 4 = 2*T.card + n 1 at hn
  omega

private lemma NoSix208.zero_overlap_dir_eq (C : NoSix208 G) {u v : V} (hv : v ∈ layer G u 1)
    (hz : (∑ w ∈ layer G u 1, dirOverlap G u w) = 0) :
    8*(byParents G u (dirOuter G u v) 1).card + within G u 3 =
      2*(byParents G u (outer G u) 1).card + 4*dirLoss G u v := by
  have hu := adj_active G ((layer_one_adj G).mp hv)
  have hd := C.direction_eq G hv
  dsimp only at hd
  change _ + _ + _ + 2*(byParents G u (dirOuter G u v) 3).card +
      4*(byParents G u (dirOuter G u v) 4).card =
      12 + 2*(byParents G u (dirOuter G u v) 1).card at hd
  have ha (x : V) (hx : x ∈ outer G u) := C.direction_card G hu hx
  rw [sum_eq_zero_iff.mp hz v hv,four_parent_dir_count G C.model hu hv ha] at hd
  have hdis {x y : V} (hx : x ∈ outer G u) (hy : y ∈ outer G u) (hxy : G.Adj x y) :
      Disjoint (directions G u x) (directions G u y) := by
    apply Finset.disjoint_left.mpr
    intro w hwx hwy
    have hw := (mem_filter.mp hwx).1
    have ht := sum_eq_zero_iff.mp hz w hw
    have hxt : x ∈ dirOuter G u w := mem_filter.mpr ⟨hx,hwx⟩
    have hyt : y ∈ dirOuter G u w := mem_filter.mpr ⟨hy,hwy⟩
    have he : (nbr G (dirOuter G u w) x).card = 0 := sum_eq_zero_iff.mp ht x hxt
    exact notMem_empty y (card_eq_zero.mp he ▸ (mem_nbr G).mpr ⟨hyt,hxy⟩)
  have hs := C.model.one_three_count G hu hv ha hdis
  have hb := (C.parent_budget G hu).1
  dsimp only at hb
  omega

omit [DecidableEq V] in
private lemma Model208.neighbor_card (C : Model208 G) {u : V} (hu : u ∈ active G) :
    (layer G u 1).card = 4 := by
  rw [layer_one,card_neighborFinset_eq_degree,C.regular u hu]

omit [DecidableEq V] in
private lemma Model208.exists_dir (C : Model208 G) {u : V} (hu : u ∈ active G) :
    (layer G u 1).Nonempty :=
  card_pos.mp (by rw [C.neighbor_card G hu]; decide)

private lemma parent_dir_le {u v : V} (i : ℕ) :
    (byParents G u (dirOuter G u v) i).card ≤ (byParents G u (outer G u) i).card :=
  byParents_mono G (filter_subset _ _) i

private lemma parent_dir_sum_of_eq {u : V} (i : ℕ)
    (heq : ∀ x ∈ byParents G u (outer G u) i, (directions G u x).card = i) :
    (∑ v ∈ layer G u 1, (byParents G u (dirOuter G u v) i).card) =
      (byParents G u (outer G u) i).card * i := by
  rw [direction_parent_sum G,sum_congr rfl heq,sum_const,Nat.nsmul_eq_mul]

private lemma NoSix208.parent_dir_sum (C : NoSix208 G) {u : V}
    (hu : u ∈ active G) (i : ℕ) :
    (∑ v ∈ layer G u 1, (byParents G u (dirOuter G u v) i).card) =
      (byParents G u (outer G u) i).card * i :=
  parent_dir_sum_of_eq G i (fun _ hx => (C.direction_card G hu (mem_filter.mp hx).1).trans (mem_filter.mp hx).2)

private lemma NoSix208.at_most_two_seven (C : NoSix208 G) {u : V} (hu : u ∈ active G) :
    within G u 3 ≤ 4 := by
  obtain ⟨hA,hD⟩ := C.parent_budget G hu
  dsimp only at hA hD
  have hpar : 2 ∣ within G u 3 := internalCount_even G (layer G u 3)
  by_contra! h
  have hw : within G u 3 = 6 := by omega
  have hz : (∑ v ∈ layer G u 1, dirOverlap G u v) = 0 := by omega
  obtain ⟨v,hv⟩ := C.model.exists_dir G hu
  have hb := C.zero_overlap_dir_eq G hv hz
  omega

private lemma Model208.single_direction_neighbors (C : Model208 G) {u v x : V}
    (hu : u ∈ active G) (hx : x ∈ outer G u)
    (hxA : directions G u x = {v})
    (hdir : ∀ y ∈ outer G u, (directions G u y).card ≤ aCount G u y) :
    bCount G u x + (byParents G u (dirOuter G u v) 3).card ≤ (byParents G u (outer G u) 3).card := by
  let T := nbr G (outer G u) x
  let S := byParents G u (dirOuter G u v) 3
  have hT (y : V) (hy : y ∈ T) : aCount G u y = 3 ∧ v ∉ directions G u y := by
    obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
    have hab := outer_ab G C.regular hy
    have hb : 0 < bCount G u y := card_pos.mpr ⟨x,(mem_nbr G).mpr ⟨hx,hxy.symm⟩⟩
    have hc := outer_cover G C.close hx hy hxy
    have hLc := C.neighbor_card G hu
    have hD := hdir y hy
    rw [hxA] at hc
    have hle := (card_le_card hc).trans (card_union_le ({v} : Finset V) (directions G u y))
    rw [card_singleton,hLc] at hle
    refine ⟨by omega,?_⟩
    intro hn
    have he : ({v} : Finset V) ∪ directions G u y = directions G u y :=
      union_eq_right.mpr (singleton_subset_iff.mpr hn)
    have h' := card_le_card hc
    rw [he,hLc] at h'
    omega
  have hsub : T ∪ S ⊆ byParents G u (outer G u) 3 := by
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · exact mem_filter.mpr ⟨((mem_nbr G).mp hy).1,(hT y hy).1⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩
  have hdis : Disjoint T S := Finset.disjoint_left.mpr (fun y hy hy' =>
    (hT y hy).2 (mem_filter.mp (mem_filter.mp hy').1).2)
  have h := card_le_card hsub
  rw [card_union_of_disjoint hdis] at h
  exact h

private lemma Model208.one_parent_neighbors (C : Model208 G) {u v x : V}
    (hu : u ∈ active G) (hv : v ∈ directions G u x) (hx : x ∈ outer G u)
    (ha : aCount G u x = 1)
    (hdir : ∀ y ∈ outer G u, (directions G u y).card ≤ aCount G u y) :
    3 + (byParents G u (dirOuter G u v) 3).card ≤ (byParents G u (outer G u) 3).card := by
  have hxA : directions G u x = {v} := by
    symm
    refine eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) ?_
    have h := hdir x hx
    rw [card_singleton]
    omega
  have h := C.single_direction_neighbors G hu hx hxA hdir
  have hb := outer_ab G C.regular hx
  omega

private lemma NoSix208.no_one_parent_of_seven (C : NoSix208 G) {u : V}
    (hu : u ∈ active G) (hH : 0 < within G u 3) :
    (byParents G u (outer G u) 1).card = 0 := by
  let U := outer G u
  let n := fun i => (byParents G u U i).card
  let ov := ∑ v ∈ layer G u 1, dirOverlap G u v
  obtain ⟨hA,hD⟩ := C.parent_budget G hu
  change n 3 + 2*n 4 + within G u 3 = 6+n 1 at hA
  change 2*(n 1+n 3+4*n 4) + ov + 4*within G u 3 = 24 at hD
  have hmax := C.at_most_two_seven G hu
  have hpar : 2 ∣ within G u 3 := internalCount_even G (layer G u 3)
  obtain ⟨v,hv⟩ := C.model.exists_dir G hu
  by_contra! hne
  change n 1 ≠ 0 at hne
  by_cases hz : ov = 0
  · have hb := C.zero_overlap_dir_eq G hv hz
    change 8*(byParents G u (dirOuter G u v) 1).card + within G u 3 =
      2*n 1 + 4*dirLoss G u v at hb
    have hcases : (within G u 3 = 4 ∧ n 1 = 1) ∨ (within G u 3 = 2 ∧ n 1 = 2) ∨
        (within G u 3 = 2 ∧ n 1 = 1) := by omega
    rcases hcases with h | h | h
    · omega
    · omega
    · have hs := C.model.sum_dirLoss_of_unique G hu (C.seven_unique G u hH)
      obtain ⟨w,hw,hwb⟩ : ∃ w ∈ layer G u 1, 0 < dirLoss G u w := by
        by_contra! hh
        have hzero := sum_eq_zero (s := layer G u 1) (fun w hw => Nat.eq_zero_of_le_zero (hh w hw))
        omega
      have hb' := C.zero_overlap_dir_eq G hw hz
      change 8*(byParents G u (dirOuter G u w) 1).card + within G u 3 =
        2*n 1 + 4*dirLoss G u w at hb'
      have hle := C.model.dirLoss_le G hw
      omega
  · have hw : within G u 3 = 2 ∧ n 1 = 1 ∧ n 3 = 5 ∧ n 4 = 0 := by omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < n 1 by omega)
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    have ha' : aCount G u x = 1 := ha
    obtain ⟨w,hwd⟩ := card_pos.mp (by rw [C.direction_card G hu hx, ha']; decide :
      0 < (directions G u x).card)
    have hw' := (mem_filter.mp hwd).1
    have hs := C.model.one_parent_neighbors G hu hwd hx ha'
      (fun y hy => (C.direction_card G hu hy).le)
    change 3 + _ ≤ n 3 at hs
    have hr : 0 < (byParents G u (dirOuter G u w) 1).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hwd⟩,ha'⟩⟩
    have hD₄ : (byParents G u (dirOuter G u w) 4).card = 0 := by
      have hk := parent_dir_le G (u := u) (v := w) 4
      change _ ≤ n 4 at hk
      omega
    have he := C.direction_eq G hw'
    change _ + _ + _ + 2*(byParents G u (dirOuter G u w) 3).card +
      4*(byParents G u (dirOuter G u w) 4).card =
      12+2*(byParents G u (dirOuter G u w) 1).card at he
    have hb := C.model.dirLoss_le G hw'
    have ho := C.model.overlap_upper G (C.seven_unique G) ((layer_one_adj G).mp hw')
    have hm := C.at_most_two_seven G ((mem_layer G).mp hw').1
    omega

private lemma NoSix208.parent_ge_two (C : NoSix208 G) {u x : V} (hu : u ∈ active G)
    (hH : 0 < within G u 3) (hx : x ∈ outer G u) : 2 ≤ aCount G u x := by
  have hp := C.outer_pos G hu hx
  by_contra! h
  have hm : x ∈ byParents G u (outer G u) 1 := mem_filter.mpr ⟨hx,by omega⟩
  have he := C.no_one_parent_of_seven G hu hH
  exact notMem_empty x (card_eq_zero.mp he ▸ hm)

private lemma NoSix208.dirLoss_two_distinct (C : NoSix208 G) {u v w : V}
    (hv : v ∈ layer G u 1) (hw : w ∈ layer G u 1)
    (hbv : 2 ≤ dirLoss G u v) (hbw : 2 ≤ dirLoss G u w) : v = w := by
  have hu := adj_active G ((layer_one_adj G).mp hv)
  have hH := C.model.dirLoss_le G hv
  have hM := C.at_most_two_seven G hu
  have hW : within G u 3 = 4 := by omega
  let U := outer G u
  let n := fun i => (byParents G u U i).card
  obtain ⟨hA,hD⟩ := C.parent_budget G hu
  change n 3 + 2*n 4 + within G u 3 = 6 + n 1 at hA
  change 2*(n 1+n 3+4*n 4) + _ + 4*within G u 3 = 24 at hD
  have h₁ : n 1 = 0 := C.no_one_parent_of_seven G hu (by omega)
  have hneq : n 4 = 0 := by
    by_contra! hf
    have hF : n 4 = 1 := by omega
    have he := C.direction_eq G hv
    change _ + _ + _ + 2*(byParents G u (dirOuter G u v) 3).card +
      4*(byParents G u (dirOuter G u v) 4).card =
      12+2*(byParents G u (dirOuter G u v) 1).card at he
    rw [four_parent_dir_count G C.model hu hv (fun _ => C.direction_card G hu)] at he
    have hr := parent_dir_le G (u := u) (v := v) 1
    change _ ≤ n 1 at hr
    change _ + _ + _ + _ + 4*n 4 = _ at he
    omega
  have hT : n 3 = 2 := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < n 3 by omega)
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  have hmiss {z : V} (hz : z ∈ layer G u 1) (hb : 2 ≤ dirLoss G u z) :
      z ∉ directions G u x := by
    have he := C.direction_eq G hz
    change _ + _ + _ + 2*(byParents G u (dirOuter G u z) 3).card +
      4*(byParents G u (dirOuter G u z) 4).card =
      12+2*(byParents G u (dirOuter G u z) 1).card at he
    have hr := parent_dir_le G (u := u) (v := z) 1
    change _ ≤ n 1 at hr
    intro hs
    have hm : 0 < (byParents G u (dirOuter G u z) 3).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hs⟩,ha⟩⟩
    omega
  have hL := C.model.neighbor_card G hu
  have hA₃ := (C.direction_card G hu hx).trans ha
  by_contra hne
  have hsub : ({v,w} : Finset V) ⊆ layer G u 1 \ directions G u x := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_sdiff.mpr ⟨hv,hmiss hv hbv⟩,mem_sdiff.mpr ⟨hw,hmiss hw hbw⟩⟩
  have h := card_le_card hsub
  have hs : directions G u x ⊆ layer G u 1 := filter_subset _ _
  rw [card_pair hne,card_sdiff_of_subset hs,hL,hA₃] at h
  omega

private abbrev SevenWedgeUnique : Prop :=
    ∀ c d : Cycle7 G, c.1 0 = d.1 0 → c.1 1 = d.1 1 → c.1 6 = d.1 6 → c = d

private lemma Model208.dirLoss_ge_two_of_cycles (C : Model208 G) (unique : ThirdUniqueSeven G)
    {u v : V} (hv : v ∈ layer G u 1) {c d : EdgeSeven G u v} (hne : c ≠ d) :
    2 ≤ dirLoss G u v := by
  let e := C.edgeSevenEquiv G unique hv
  have hc : Fintype.card (EdgeSeven G u v) = dirLoss G u v := by
    rw [Fintype.card_congr e,Fintype.card_coe,adjPairs_card G]
    rfl
  by_contra! h
  have hsub := Fintype.card_le_one_iff_subsingleton.mp (show Fintype.card (EdgeSeven G u v) ≤ 1 by omega)
  exact hne (hsub.elim c d)

private lemma Model208.wedge_unique_of_dirLoss (C : Model208 G) (unique : ThirdUniqueSeven G)
    (hn : ∀ {u v w}, v ∈ layer G u 1 → w ∈ layer G u 1 →
      2 ≤ dirLoss G u v → 2 ≤ dirLoss G u w → v = w) :
    SevenWedgeUnique G := by
  intro c d h0 h1 h6
  by_contra hne
  have h := C.cycle7_layers G c
  have h₁ := C.dirLoss_ge_two_of_cycles G unique h.1
    (c := ⟨c,rfl,rfl⟩) (d := ⟨d,h0.symm,h1.symm⟩) (fun he => hne (congrArg Subtype.val he))
  have h₆ := C.dirLoss_ge_two_of_cycles G unique h.2.2.2.2.2
    (c := ⟨indexedCycleReindex G c (0,true),rfl,rfl⟩)
    (d := ⟨indexedCycleReindex G d (0,true),h0.symm,h6.symm⟩) (by
      intro he
      apply hne
      apply Subtype.ext
      funext i
      have hh := congrArg (fun p : EdgeSeven G (c.1 0) (c.1 6) => p.1.1 (-i)) he
      change c.1 (indexedCycleIndex (0,true) (-i)) = d.1 (indexedCycleIndex (0,true) (-i)) at hh
      simpa [indexedCycleIndex] using hh)
  exact c.2.1.ne (by decide) (hn h.1 h.2.2.2.2.2 h₁ h₆)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma eq_seven_of_prefix (unique : SevenWedgeUnique G) {c d : Cycle7 G}
    (h0 : c.1 0 = d.1 0) (h1 : c.1 1 = d.1 1) (h2 : c.1 2 = d.1 2) : c = d := by
  have eqr := unique (indexedCycleReindex G c (1,false)) (indexedCycleReindex G d (1,false)) h1 h2 h0
  apply Subtype.ext
  funext i
  have hh := congrArg (fun p : Cycle7 G => p.1 (i-1)) eqr
  change c.1 (indexedCycleIndex (1,false) (i-1)) = d.1 (indexedCycleIndex (1,false) (i-1)) at hh
  have he : indexedCycleIndex (1,false) (i-1) = i := by simp [indexedCycleIndex]
  simpa only [he] using hh

private lemma Model208.third_edge_outer (C : Model208 G)
    (unique : ThirdUniqueSeven G) (wedge : SevenWedgeUnique G) {u v x y : V}
    (huv : G.Adj u v) (hx : x ∈ layer G v 3) (hy : y ∈ layer G v 3)
    (hx' : x ∉ thirdDir G v u) (hy' : y ∉ thirdDir G v u) (hxy : G.Adj x y) :
    y ∈ layer G u 4 := by
  have hvu := (layer_one_adj G).mpr huv.symm
  have hm : 208 ≤ G.edgeFinset.card := by have := C.size; omega
  obtain ⟨i,hi,hlo,hhi⟩ := two_roots_layer G huv hy
  have cases : i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl | rfl | rfl
  · exact (hy' ((third_dir_iff G hvu).mpr ⟨hy,hi⟩)).elim
  · exfalso
    obtain ⟨b,hb⟩ := parent G hi
    obtain ⟨hb,hyb⟩ := (mem_nbr G).mp hb
    obtain ⟨a,ha⟩ := parent G hb
    obtain ⟨ha,hba⟩ := (mem_nbr G).mp ha
    have h₀ : u ∈ layer G u 0 := (mem_layer G).mpr ⟨adj_active G huv,edist_self⟩
    have hav : a ≠ v := by
      intro he
      subst a
      exact layer_ne G (by decide) hy
        (two_steps_of_edge_count G C.close C.regular hm hba.symm hyb.symm (layer_ne G (by decide) ha hi)) rfl
    have hb' := C.third_dir_of_chain G huv.symm ((layer_one_adj G).mp ha) hba.symm
      hav.symm (layer_ne G (by decide) h₀ hb)
    have hbx : b ≠ x := fun e => hx' (e ▸ hb')
    obtain ⟨c,hc0,hc3,hc4⟩ := cycle7_of_third_edge G C.close C.regular hm hy hx hxy.symm
    obtain ⟨d,hd0,hd3,hd4⟩ := cycle7_of_third_edge G C.close C.regular hm hy (mem_filter.mp hb').1 hyb
    have h0 := hc0.trans hd0.symm
    have ⟨h1,h2⟩ := C.cycle7_arc_unique G unique h0 (hc3.trans hd3.symm)
    have he := congrArg (fun e : Cycle7 G => e.1 4) (eq_seven_of_prefix G wedge h0 h1 h2)
    exact hbx (hd4.symm.trans (he.symm.trans hc4))
  · exact hi

private lemma Model208.overlap_exact (C : Model208 G)
    (unique : ThirdUniqueSeven G) (wedge : SevenWedgeUnique G) {u v : V} (huv : G.Adj u v) :
    dirOverlap G u v + 2*dirLoss G u v = within G v 3 := by
  let S := layer G v 3
  let T := thirdDir G v u
  let U := dirOuter G u v
  have hv := (layer_one_adj G).mpr huv.symm
  have hTS : T ⊆ S := filter_subset _ _
  have hU : U ⊆ S \ T := by
    intro x hx
    have ⟨_,hx₄,hx₃⟩ := (mem_directions_iff G).mp (mem_filter.mp hx).2
    exact mem_sdiff.mpr ⟨hx₃,fun ht =>
      layer_ne G (by decide) hx₄ ((third_dir_iff G hv).mp ht).2 rfl⟩
  have hU' {x y : V} (hx : x ∈ S \ T) (hy : y ∈ S \ T) (hxy : G.Adj x y) : x ∈ U := by
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
    have hz := C.third_edge_outer G unique wedge huv hy hx hy' hx' hxy.symm
    exact mem_filter.mpr ⟨layer4_outer G hz,
      (mem_directions_iff G).mpr ⟨(layer_one_adj G).mpr huv,hz,hx⟩⟩
  have hInd (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ T) : ¬ G.Adj x y :=
    C.third_dir_independent G hv hx hy
  have hs := internalCount_sdiff G S T hTS hInd
  rw [internalCount_reduce G (S \ T) U hU (fun {_ _} hx hy => hU' hx hy)] at hs
  change within G v 3 = dirOverlap G u v + 2*dirLoss G v u at hs
  rw [C.dirLoss_symm G unique huv]
  exact hs.symm

private lemma Model208.one_seven_dirs (C : Model208 G) (unique : ThirdUniqueSeven G)
    (c : Cycle7 G) (hW : within G (c.1 0) 3 = 2)
    {v : V} (hv : v ∈ layer G (c.1 0) 1) :
    dirLoss G (c.1 0) v = if v = c.1 1 ∨ v = c.1 6 then 1 else 0 := by
  have h₁ := C.cycle7_loss_pos G c
  have h₆ : 0 < dirLoss G (c.1 0) (c.1 6) := C.cycle7_loss_pos G (indexedCycleReindex G c (0,true))
  have hle := C.dirLoss_le G hv
  have ⟨hv₁,_,_,_,_,hv₆⟩ := C.cycle7_layers G c
  split
  · rename_i hz
    rcases hz with rfl | rfl <;> omega
  · rename_i hz
    push Not at hz
    have hsub : ({v,c.1 1,c.1 6} : Finset V) ⊆ layer G (c.1 0) 1 := by
      rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
      exact ⟨hv,hv₁,hv₆⟩
    have hs := sum_le_sum_of_subset_of_nonneg hsub (f := dirLoss G (c.1 0)) (fun _ _ _ => Nat.zero_le _)
    rw [C.sum_dirLoss_of_unique G (adj_active G (c.2.2 0)) (unique _ (by omega))] at hs
    have hn : v ∉ ({c.1 1,c.1 6} : Finset V) := by
      simpa only [mem_insert,mem_singleton,not_or] using hz
    change (∑ w ∈ insert v ({c.1 1,c.1 6} : Finset V), dirLoss G (c.1 0) w) ≤ _ at hs
    rw [sum_insert hn,sum_insert (notMem_singleton.mpr (c.2.1.ne (by decide))),sum_singleton] at hs
    omega

private lemma Model208.parent_sum_two_roots (C : Model208 G) {u v x : V}
    (huv : G.Adj u v) (hxu : x ∈ layer G u 4) (hxv : x ∈ layer G v 4) :
    aCount G u x + aCount G v x =
      4 + (nbr G (layer G u 3) x ∩ nbr G (layer G v 3) x).card := by
  have he : nbr G (layer G u 3) x ∪ nbr G (layer G v 3) x = G.neighborFinset x := by
    apply Subset.antisymm (union_subset (nbr_subset G) (nbr_subset G))
    intro y hy
    have ha := (mem_neighborFinset G _ _).mp hy
    obtain ⟨i,hyi,hil,hih⟩ := adj_layer_bounds G hxu ha
    obtain ⟨j,hyj,hjl,hjh⟩ := adj_layer_bounds G hxv ha
    obtain ⟨a,ha₁,b,hb,hd⟩ := close_edges G C.close huv ha
    simp only [mem_insert,mem_singleton] at ha₁ hb
    rcases ha₁ with rfl | rfl <;> rcases hb with rfl | rfl
    · rw [(mem_layer G).mp hxu |>.2] at hd
      exact (lt_irrefl _ hd).elim
    · rw [(mem_layer G).mp hyi |>.2] at hd
      have : i < 4 := ENat.natCast_lt_natCast.mp hd
      have hi : i = 3 := by omega
      exact mem_union_left _ ((mem_nbr G).mpr ⟨hi ▸ hyi,ha⟩)
    · rw [(mem_layer G).mp hxv |>.2] at hd
      exact (lt_irrefl _ hd).elim
    · rw [(mem_layer G).mp hyj |>.2] at hd
      have : j < 4 := ENat.natCast_lt_natCast.mp hd
      have hj : j = 3 := by omega
      exact mem_union_right _ ((mem_nbr G).mpr ⟨hj ▸ hyj,ha⟩)
  have h := card_union_add_card_inter (nbr G (layer G u 3) x) (nbr G (layer G v 3) x)
  rw [he,card_neighborFinset_eq_degree,C.regular x ((mem_layer G).mp hxu).1] at h
  exact h.symm

omit [DecidableEq V] in
private lemma outer_layer4_of_parent {u x : V} (hx : x ∈ outer G u)
    (h : 0 < aCount G u x) : x ∈ layer G u 4 := by
  obtain ⟨y,hy⟩ := card_pos.mp h
  obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
  exact outer_four G hx hy hxy

private lemma Model208.no_small_odd (C : Model208 G) {u : V} (p : G.Walk u u)
    (hp : p.length ≤ 5) (ho : Odd p.length) : False := by
  obtain ⟨h3,_,h5⟩ := no_short_cycles_of_edge_count G C.close C.regular (by have := C.size; omega)
  have H (n : ℕ) : ∀ v (w : G.Walk v v), w.length = n → n ≤ 5 → Odd n → False := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v w hw hn ho
      by_cases hinj : Set.InjOn w.getVert (Set.Iio w.length)
      · have hc : n = 1 ∨ n = 3 ∨ n = 5 := by rw [Nat.odd_iff] at ho; omega
        rcases hc with rfl | rfl | rfl
        · let c := indexedCycleOfWalk G w hw hinj
          have he : (0 : ZMod 1)+1 = 0 := by decide
          exact G.irrefl (he ▸ c.2.2 0)
        · exact h3.false (indexedCycleOfWalk G w hw hinj)
        · exact h5.false (indexedCycleOfWalk G w hw hinj)
      · obtain ⟨v',q,hq,ho'⟩ := odd_walk_repeat G w (hw.symm ▸ ho) hinj
        exact ih q.length (by omega) v' q rfl (by omega) ho'
  exact H p.length u p rfl hp ho

private lemma Model208.seven_walk_injective (C : Model208 G) {u : V} (p : G.Walk u u)
    (hp : p.length = 7) : Set.InjOn p.getVert (Set.Iio p.length) := by
  by_contra h
  have ho : Odd p.length := by rw [hp,Nat.odd_iff]
  obtain ⟨v,q,hq,ho'⟩ := odd_walk_repeat G p ho h
  have hl : q.length ≤ 5 := by rw [Nat.odd_iff] at ho'; omega
  exact C.no_small_odd G q hl ho'

omit [DecidableEq V] in
private lemma walk_of_layer {u x : V} {i : ℕ} (h : x ∈ layer G u i) :
    ∃ p : G.Walk u x, p.length = i := by
  have hd := (mem_layer G).mp h |>.2
  obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top (hd.trans_ne (by simp))
  exact ⟨p,ENat.natCast_inj.mp (hp.trans hd)⟩

private lemma Model208.seven_of_common_third (C : Model208 G) {u v z : V}
    (huv : G.Adj u v) (hzu : z ∈ layer G u 3) (hzv : z ∈ layer G v 3) :
    ∃ c : Cycle7 G, c.1 0 = u ∧ c.1 1 = v ∧ c.1 4 = z := by
  obtain ⟨p,hp⟩ := walk_of_layer G hzv
  obtain ⟨q,hq⟩ := walk_of_layer G hzu
  let r := (Walk.cons huv p).append q.reverse
  have hr : r.length = 7 := by simp [r,hp,hq]
  let c := indexedCycleOfWalk G r hr (C.seven_walk_injective G r hr)
  have hpre : (Walk.cons huv p).length = 4 := by simp [hp]
  refine ⟨c,rfl,?_,?_⟩
  · change r.getVert 1 = v
    rw [show r = (Walk.cons huv p).append q.reverse by rfl,Walk.getVert_append',
      ite_eq_left (by omega : 1 ≤ (Walk.cons huv p).length)]
    simp
  · change r.getVert 4 = z
    rw [show r = (Walk.cons huv p).append q.reverse by rfl,Walk.getVert_append',ite_eq_left hpre.ge,
      ← hpre,Walk.getVert_length]

private lemma NoSix208.wedge_unique (C : NoSix208 G) : SevenWedgeUnique G :=
  C.model.wedge_unique_of_dirLoss G (C.seven_unique G) (fun hv hw => C.dirLoss_two_distinct G hv hw)

private lemma Model208.overlap_at_three (C : Model208 G) {u v : V} (hu : u ∈ active G)
    (h : 0 < dirOverlap G u v)
    (ha : ∀ x ∈ outer G u, (directions G u x).card ≤ aCount G u x) :
    ∃ x ∈ dirOuter G u v, ∃ y ∈ dirOuter G u v, G.Adj x y ∧ aCount G u x = 3 := by
  obtain ⟨x,hx,y,hy,hxy⟩ := dirOverlap_edge G h
  have hxo := (mem_filter.mp hx).1
  have hyo := (mem_filter.mp hy).1
  have hxc := (mem_filter.mp hx).2
  have hyc := (mem_filter.mp hy).2
  have habx := outer_ab G C.regular hxo
  have haby := outer_ab G C.regular hyo
  have hbx : 0 < bCount G u x := card_pos.mpr ⟨y,(mem_nbr G).mpr ⟨hyo,hxy⟩⟩
  have hby : 0 < bCount G u y := card_pos.mpr ⟨x,(mem_nbr G).mpr ⟨hxo,hxy.symm⟩⟩
  have hcov := card_le_card (outer_cover G C.close hxo hyo hxy)
  rw [C.neighbor_card G hu] at hcov
  have hcard := card_union_add_card_inter (directions G u x) (directions G u y)
  have hint := card_pos.mpr ⟨v, mem_inter.mpr ⟨hxc,hyc⟩⟩
  have hax := ha x hxo
  have hay := ha y hyo
  by_cases hax' : aCount G u x = 3
  · exact ⟨x,hx,y,hy,hxy,hax'⟩
  · exact ⟨y,hy,x,hx,hxy.symm,by omega⟩

private lemma NoSix208.seven_neighbors_positive (C : NoSix208 G) {u v : V}
    (hv : v ∈ layer G u 1) (hW : within G u 3 = 2) : 0 < within G v 3 := by
  have hu := adj_active G ((layer_one_adj G).mp hv)
  let n := fun i => (byParents G u (outer G u) i).card
  let k := fun i => (byParents G u (dirOuter G u v) i).card
  have hA := (C.parent_budget G hu).1
  change n 3+2*n 4+within G u 3 = 6+n 1 at hA
  have hz : n 1 = 0 := C.no_one_parent_of_seven G hu (by omega)
  have h₁ : k 1 ≤ n 1 := parent_dir_le G 1
  have h₃ : k 3 ≤ n 3 := parent_dir_le G 3
  have h₄ : k 4 ≤ n 4 := parent_dir_le G 4
  have he := C.direction_eq G hv
  change dirOverlap G u v + within G u 3 + 4*dirLoss G u v + 2*k 3 + 4*k 4 = 12+2*k 1 at he
  have hb := C.model.overlap_upper G (C.seven_unique G) ((layer_one_adj G).mp hv)
  omega

private lemma NoSix208.missing_direction_cycle (C : NoSix208 G) {u v x : V}
    (hv : v ∈ layer G u 1) (hW : within G u 3 = 2) (hx : x ∈ outer G u)
    (ha : aCount G u x = 3) (hmiss : v ∉ directions G u x) :
    ∃ c : Cycle7 G, c.1 0 = u ∧ c.1 1 = v ∧ G.Adj x (c.1 4) := by
  have huv := (layer_one_adj G).mp hv
  have hu := adj_active G huv
  have hv' := adj_active G huv.symm
  have hxv : x ∈ outer G v := (mem_outer G).mpr ⟨((mem_outer G).mp hx).1,by
    by_contra! h
    exact hmiss (direction_of_near G hv hx h)⟩
  have hpos := C.seven_neighbors_positive G hv hW
  have hav := C.parent_ge_two G hv' hpos hxv
  have hxu₄ := outer_layer4_of_parent G hx (by omega)
  have hxv₄ := outer_layer4_of_parent G hxv (by omega)
  have he := C.model.parent_sum_two_roots G huv hxu₄ hxv₄
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (nbr G (layer G u 3) x ∩ nbr G (layer G v 3) x).card by omega)
  obtain ⟨hzu,hzv⟩ := mem_inter.mp hz
  obtain ⟨hzu,hxz⟩ := (mem_nbr G).mp hzu
  obtain ⟨hzv,_⟩ := (mem_nbr G).mp hzv
  obtain ⟨c,hc₀,hc₁,hc₄⟩ := C.model.seven_of_common_third G huv hzu hzv
  exact ⟨c,hc₀,hc₁,hc₄.symm ▸ hxz⟩

private lemma NoSix208.seven_direction_disjoint (C : NoSix208 G) {u v : V}
    (hv : v ∈ layer G u 1) (hW : within G u 3 = 2)
    (hL : 0 < dirLoss G u v) : dirOverlap G u v = 0 := by
  by_contra! ho
  have huv := (layer_one_adj G).mp hv
  have hu := adj_active G huv
  obtain ⟨x,hx,y,hy,hxy,ha⟩ := C.model.overlap_at_three G hu (Nat.pos_of_ne_zero ho)
    (fun z hz => (C.direction_card G hu hz).le)
  obtain ⟨_,hx₄,hx₃⟩ := (mem_directions_iff G).mp (mem_filter.mp hx).2
  obtain ⟨_,_,hy₃⟩ := (mem_directions_iff G).mp (mem_filter.mp hy).2
  have hsub : directions G u x ⊆ layer G u 1 := filter_subset _ _
  have hc := (C.direction_card G hu (mem_filter.mp hx).1).trans ha
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (layer G u 1 \ directions G u x).card by
    rw [card_sdiff_of_subset hsub,C.model.neighbor_card G hu,hc]; decide)
  obtain ⟨hw,hmiss⟩ := mem_sdiff.mp hw
  have hwv : w ≠ v := fun h => hmiss (h.symm ▸ (mem_filter.mp hx).2)
  obtain ⟨c,hc₀,hc₁,hxz⟩ := C.missing_direction_cycle G hw hW (mem_filter.mp hx).1 ha hmiss
  have hW' : within G (c.1 0) 3 = 2 := hc₀.symm ▸ hW
  have hv' : v ∈ layer G (c.1 0) 1 := hc₀.symm ▸ hv
  have h := C.model.one_seven_dirs G (C.seven_unique G) c hW' hv'
  rw [hc₀,hc₁] at h
  have hcv : c.1 6 = v := by
    by_contra hn
    rw [ite_eq_right (by push Not; exact ⟨hwv.symm,Ne.symm hn⟩)] at h
    omega
  have h54 := (c.2.2 4).symm
  have hv5 : G.Adj v (c.1 5) := hcv ▸ (c.2.2 5).symm
  have hvz : v ≠ c.1 4 := hcv ▸ c.2.1.ne (by decide)
  have hc5 : c.1 5 ∈ layer G u 2 := hc₀ ▸ (C.model.cycle7_layers G c).2.2.2.2.1
  have h5x := layer_ne G (by decide : (2 : ℕ) ≠ 4) hc5 hx₄
  obtain ⟨h5,h4,_⟩ := C.model.three G hv5 h54 hxz.symm hvz h5x
  obtain ⟨d,hd₀,hd₃,hd₄⟩ := cycle7_of_third_edge G C.model.close C.model.regular
    (by have := C.model.size; omega) hx₃ hy₃ hxy
  obtain ⟨hd1,hd2,hd3,_,_,_⟩ := C.model.cycle7_layers G d
  rw [hd₀] at hd1 hd2 hd3
  have huniq := C.unique G (adj_active G hv5)
  have hd₂ : d.1 2 = c.1 4 := parent_ident G (huniq 2 (by decide) _ hd3)
    hd2 h4 (d.2.2 2).symm (hd₃.symm ▸ hxz)
  have hd₁ : d.1 1 = c.1 5 := parent_ident G (huniq 1 (by decide) _ hd2)
    hd1 h5 (d.2.2 1).symm (hd₂.symm ▸ h54.symm)
  have he := eq_seven_of_prefix G (C.wedge_unique G)
    (c := indexedCycleReindex G c (6,true)) (d := d)
    (hcv.trans hd₀.symm) hd₁.symm hd₂.symm
  have he3 := congrArg (fun e : Cycle7 G => e.1 3) he
  change c.1 3 = d.1 3 at he3
  have hc3 : c.1 3 = x := he3.trans hd₃
  have hc₃ : c.1 3 ∈ layer G u 3 := hc₀ ▸ (C.model.cycle7_layers G c).2.2.1
  exact layer_ne G (by decide : (3 : ℕ) ≠ 4) hc₃ hx₄ hc3

private lemma NoSix208.no_two_seven (C : NoSix208 G) {u : V} (hu : u ∈ active G) :
    within G u 3 ≠ 4 := by
  intro hW
  let U := outer G u
  let L := layer G u 1
  let n := fun i => (byParents G u U i).card
  let t := fun v => (byParents G u (dirOuter G u v) 3).card
  let b := dirLoss G u
  have h₁ : n 1 = 0 := C.no_one_parent_of_seven G hu (by omega)
  obtain ⟨hA,hD⟩ := C.parent_budget G hu
  change n 3+2*n 4+within G u 3 = 6+n 1 at hA
  change 2*(n 1+n 3+4*n 4) + (∑ v ∈ L, dirOverlap G u v) + 4*within G u 3 = 24 at hD
  have hdir (v : V) (hv : v ∈ L) :
      dirOverlap G u v + 4*b v + 2*t v + 4*n 4 = 8 := by
    have h := C.direction_eq G hv
    change dirOverlap G u v + within G u 3 + 4*b v + 2*t v +
      4*(byParents G u (dirOuter G u v) 4).card =
      12+2*(byParents G u (dirOuter G u v) 1).card at h
    rw [four_parent_dir_count G C.model hu hv (fun _ => C.direction_card G hu)] at h
    change _ + 4*n 4 = _ at h
    have hp := parent_dir_le G (u := u) (v := v) 1
    change _ ≤ n 1 at hp
    omega
  have hv₄ (v : V) (hv : v ∈ L) (hb : 0 < b v) : within G v 3 = 4 := by
    have huv := (layer_one_adj G).mp hv
    have hv' := adj_active G huv.symm
    have hb' := C.model.dirLoss_symm G (C.seven_unique G) huv
    change b v = dirLoss G v u at hb'
    have hL' := C.model.dirLoss_le G ((layer_one_adj G).mpr huv.symm)
    have hM := C.at_most_two_seven G hv'
    have hpar : 2 ∣ within G v 3 := internalCount_even G (layer G v 3)
    by_contra! hne
    have hW' : within G v 3 = 2 := by omega
    have ho := C.seven_direction_disjoint G ((layer_one_adj G).mpr huv.symm) hW' (by omega)
    have ht := C.model.overlap_exact G (C.seven_unique G) (C.wedge_unique G) huv.symm
    omega
  by_cases hf : n 4 = 0
  · have ht : n 3 = 2 := by omega
    have he (v : V) (hv : v ∈ L) : t v + b v = 2 := by
      have huv := (layer_one_adj G).mp hv
      have h := C.model.overlap_exact G (C.seven_unique G) (C.wedge_unique G) huv
      change dirOverlap G u v + 2*b v = within G v 3 at h
      have hm := C.at_most_two_seven G (adj_active G huv.symm)
      have hb := hdir v hv
      have ht' : t v ≤ n 3 := parent_dir_le G 3
      by_cases hb' : 0 < b v
      · have := hv₄ v hv hb'
        omega
      · omega
    have hs := sum_congr (s₁ := L) rfl he
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,C.model.neighbor_card G hu] at hs
    have hb : (∑ v ∈ L, b v) = within G u 3 :=
      C.model.sum_dirLoss_of_unique G hu (C.unique G hu 2 (by decide))
    have hts : (∑ v ∈ L, t v) = n 3*3 := C.parent_dir_sum G hu 3
    omega
  · have hf' : n 4 = 1 := by omega
    have hz : (∑ v ∈ L, dirOverlap G u v) = 0 := by omega
    obtain ⟨v,hv⟩ := C.model.exists_dir G hu
    have h := hdir v hv
    have hov := sum_eq_zero_iff.mp hz v hv
    have ht : t v ≤ n 3 := parent_dir_le G 3
    have hb : b v = 1 := by omega
    have he := C.model.overlap_exact G (C.seven_unique G) (C.wedge_unique G) ((layer_one_adj G).mp hv)
    change dirOverlap G u v + 2*b v = within G v 3 at he
    have := hv₄ v hv (by omega)
    omega

private lemma NoSix208.excludes_seven (C : NoSix208 G) (c : Cycle7 G) : False := by
  have hp := C.model.cycle7_h_positive G c
  have hu := adj_active G (c.2.2 0)
  have hval {u : V} (hu : u ∈ active G) (hp : 0 < within G u 3) : within G u 3 = 2 := by
    have hm := C.at_most_two_seven G hu
    have hn := C.no_two_seven G hu
    have hh : 2 ∣ within G u 3 := internalCount_even G (layer G u 3)
    omega
  have hprop {a b : V} (p : G.Walk a b) : 0 < within G a 3 → 0 < within G b 3 := by
    induction p with
    | nil => exact id
    | cons e _ ih =>
      intro h
      exact ih (C.seven_neighbors_positive G ((layer_one_adj G).mpr e) (hval (adj_active G e) h))
  have hall (v : V) (hv : v ∈ active G) : within G v 3 = 2 := by
    obtain ⟨p⟩ := C.model.active_reachable G hu hv
    exact hval hv (hprop p hp)
  obtain ⟨k,hk⟩ := C.model.seven_count_dvd G (C.seven_unique G)
  rw [sum_congr rfl hall,sum_const,Nat.nsmul_eq_mul,C.model.active_card G] at hk
  omega

private lemma Model208.has_six (C : Model208 G) : Nonempty (Cycle6 G) := by
  rcases C.has_six_or_seven G with h | hc
  · exact h
  · obtain ⟨c⟩ := hc
    by_contra h
    exact (NoSix208.excludes_seven G ⟨C,not_nonempty_iff.mp h⟩ c)

/-! ### The third layer when six-cycles are allowed -/

private lemma Model208.third_counts (C : Model208 G)
    {u : V} (hu : u ∈ active G) :
    let P := fun x => (nbr G (layer G u 2) x).card
    (∀ x ∈ layer G u 3, P x = 1 ∨ P x = 2) ∧
    2 * within G u 3 + 6 * (doubleThird G u).card ≤ 12 := by
  classical
  dsimp only
  obtain ⟨_, _, _, hb₀⟩ := shallow_layers G C.close C.regular (by have := C.size; omega) hu
  have hb : 2 * within G u 3 + 3 * parentExcess G u 2 ≤ 12 := by have := C.size; omega
  let P := fun x => (nbr G (layer G u 2) x).card
  let f := fun x => paths G u 3 x * (P x - 1)
  have hsum : (∑ x ∈ layer G u 3, f x) = parentExcess G u 2 := rfl
  have hp (x) : P x ≤ paths G u 3 x := parents_le_paths G u x 2
  have hterm (x) (k : ℕ) (h : k ≤ P x) :
      k * (k-1) ≤ f x :=
    Nat.mul_le_mul (h.trans (hp x)) (Nat.sub_le_sub_right h 1)
  change (∀ x ∈ layer G u 3, P x = 1 ∨ P x = 2) ∧
    2 * within G u 3 + 6 * (doubleThird G u).card ≤ 12
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := parent G hx
    have hpos : 1 ≤ P x := card_pos.mpr ⟨y,hy⟩
    have hle : f x ≤ parentExcess G u 2 :=
      (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hx).trans_eq hsum
    have ht (h : 3 ≤ P x) : 6 ≤ f x := hterm x 3 h
    by_cases h : 3 ≤ P x
    · have := ht h
      omega
    · omega
  · have hc : 2 * ((layer G u 3).filter (fun x => P x = 2)).card ≤
        parentExcess G u 2 := by
      rw [← hsum]
      calc
        _ = ∑ _x ∈ (layer G u 3).filter (fun x => P x = 2), 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ x ∈ (layer G u 3).filter (fun x => P x = 2), f x :=
          sum_le_sum (fun x hx => hterm x 2 (by rw [(mem_filter.mp hx).2]))
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    change 2 * (doubleThird G u).card ≤ parentExcess G u 2 at hc
    omega

private lemma Model208.outer_stats (C : Model208 G)
    {u : V} (hu : u ∈ active G) :
    let k := ((layer G u 3).filter (fun x => (nbr G (layer G u 2) x).card = 2)).card
    (outer G u).card = 51 + k ∧
    (∑ x ∈ outer G u, aCount G u x) + 4*k + within G u 3 = 108 ∧
    (∑ x ∈ outer G u, bCount G u x) = 96 + 8*k + within G u 3 := by
  classical
  dsimp only
  let P := fun x => (nbr G (layer G u 2) x).card
  let k := ((layer G u 3).filter (fun x => P x = 2)).card
  obtain ⟨h₁,h₂,unique,_⟩ := shallow_layers G C.close C.regular (by have := C.size; omega) hu
  have hp := (C.third_counts G hu).1
  have hc₀ := crossing_eq_card G (unique 0 (by decide))
  have hc₁ := crossing_eq_card G (unique 1 (by decide))
  have hv₀ := (crossing_zero G hu).trans (C.regular u hu)
  have hd (i : ℕ) : 4*(layer G u (i+1)).card =
      crossing G u i + within G u (i+1) + crossing G u (i+1) := by
    rw [← layer_degree_sum G u i]
    simp [sum_congr rfl (fun x hx => C.regular x ((mem_layer G).mp hx).1), Nat.mul_comm]
  have hd₀ := hd 0
  have hd₁ := hd 1
  have hd₂ := hd 2
  norm_num at hd₀ hd₁ hd₂ hc₀ hc₁
  have hc₂ : crossing G u 2 = (layer G u 3).card + k := by
    unfold crossing
    change (∑ x ∈ layer G u 3, P x) = _
    have he (x) (hx : x ∈ layer G u 3) : P x = 1 + (if P x = 2 then 1 else 0) := by
      have hp' : P x = 1 ∨ P x = 2 := hp x hx
      rcases hp' with h | h <;> simp [h]
    rw [sum_congr rfl he, sum_add_distrib]
    simp [k]
  have ha := sum_partition G u (fun _ => 1)
  simp only [sum_const, Nat.nsmul_eq_mul, mul_one, layer_zero G hu, card_singleton] at ha
  have hN := C.active_card G
  have hm := C.size
  have houter := outer_crossing G u
  have ht := total_edges G hu
  change (∑ x ∈ outer G u, aCount G u x) = _ at houter
  change _ = _ + _ + (∑ x ∈ outer G u, bCount G u x) at ht
  change (outer G u).card = 51 + k ∧
    (∑ x ∈ outer G u, aCount G u x) + 4*k + within G u 3 = 108 ∧
    (∑ x ∈ outer G u, bCount G u x) = 96 + 8*k + within G u 3
  exact ⟨by omega, by omega, by omega⟩

private lemma Model208.outer_paths (C : Model208 G)
    {u : V} (hu : u ∈ active G) :
    ∀ x ∈ outer G u, outerPaths G u x = aCount G u x + (nbr G (doubleThird G u) x).card := by
  classical
  let P := fun z => (nbr G (layer G u 2) z).card
  let D := (layer G u 3).filter (fun z => P z = 2)
  have unique := (C.shallow G hu).2.2
  have hp := (C.third_counts G hu).1
  have h₁ (x) (hx : x ∈ outer G u) :
      outerPaths G u x = aCount G u x + (nbr G D x).card := by
    rw [outer_paths_210 G hu hx unique]
    change (∑ z ∈ nbr G (layer G u 3) x, P z) = _
    have hsplit (z) (hz : z ∈ nbr G (layer G u 3) x) :
        P z = 1 + (if P z = 2 then 1 else 0) := by
      have hh : P z = 1 ∨ P z = 2 := hp z (mem_nbr G |>.mp hz).1
      rcases hh with h | h <;> simp [h]
    have he : (nbr G (layer G u 3) x).filter (fun z => P z = 2) = nbr G D x := by
      ext z
      simp only [D,mem_filter,mem_nbr]
      tauto
    rw [sum_congr rfl hsplit, sum_add_distrib, ← sum_filter, he]
    simp [aCount]
  exact h₁

private lemma Model208.double_out_degree (C : Model208 G) {u z : V} (hz : z ∈ doubleThird G u) :
    (nbr G (layer G u 3) z).card + bCount G u z = 2 := by
  obtain ⟨hz₃,hpz⟩ := mem_filter.mp hz
  have hd := (nbr_degree_partition G hz₃).trans (C.regular z ((mem_layer G).mp hz₃).1)
  have he : nbr G (layer G u 4) z = nbr G (outer G u) z := by
    ext x
    simp only [mem_nbr]
    constructor
    · rintro ⟨hx,hzx⟩
      exact ⟨layer4_outer G hx,hzx⟩
    · rintro ⟨hx,hzx⟩
      exact ⟨outer_four G hx hz₃ hzx.symm,hzx⟩
  rw [he,hpz] at hd
  change 2 + (nbr G (layer G u 3) z).card + bCount G u z = 4 at hd
  omega

private lemma Model208.sum_extra_paths_bound (C : Model208 G) (u : V) :
    (∑ x ∈ outer G u, (nbr G (doubleThird G u) x).card) ≤ 2*(doubleThird G u).card := by
  rw [cross_swap G]
  calc
    _ ≤ ∑ _z ∈ doubleThird G u, 2 := sum_le_sum (fun z hz => by
      have h := C.double_out_degree G hz
      change bCount G u z ≤ 2
      omega)
    _ = _ := by simp [Nat.mul_comm]

private lemma Model208.extra_path_weight_bound (C : Model208 G) {u x : V} (hx : x ∈ outer G u) :
    (nbr G (doubleThird G u) x).card * bCount G u x ≤ 3*(nbr G (doubleThird G u) x).card := by
  let Q := (nbr G (doubleThird G u) x).card
  have hQ : Q ≤ aCount G u x := card_le_card (fun y hy => (mem_nbr G).mpr
    ⟨(mem_filter.mp ((mem_nbr G).mp hy).1).1,((mem_nbr G).mp hy).2⟩)
  have hab := outer_ab G C.regular hx
  by_cases hq : Q = 0
  · simp [show (nbr G (doubleThird G u) x).card = 0 from hq]
  · exact Nat.mul_comm 3 Q ▸ Nat.mul_le_mul_left Q (show bCount G u x ≤ 3 by omega)

private lemma Model208.sqDef_add_parents (C : Model208 G) {u x : V} (hx : x ∈ outer G u) :
    2 ≤ sqDef G u x + aCount G u x ∧
    (sqDef G u x + aCount G u x = 2 → aCount G u x = 1 ∨ aCount G u x = 2) := by
  have hab := outer_ab G C.regular hx
  have ha : aCount G u x ≤ 4 := by omega
  unfold sqDef
  interval_cases he : aCount G u x <;> constructor <;> omega

private lemma Model208.refined_defect (C : Model208 G) {u : V} (hu : u ∈ active G) :
    let U := outer G u
    let w := outerPaths G u
    let b := bCount G u
    let A := directions G u
    let Q := fun x => (nbr G (doubleThird G u) x).card
    let k := (doubleThird G u).card
    2*(∑ x ∈ U, sqDef G u x) + 2*(∑ x ∈ U, (w x - (A x).card)*b x) +
      (∑ v ∈ layer G u 1, dirOverlap G u v) + 24*k + 4*within G u 3 =
      24 + 2*(∑ x ∈ U, Q x*b x) := by
  have h := C.outer_defect_balance G hu
  dsimp only at h
  have hq (x : V) (hx : x ∈ outer G u) :
      outerPaths G u x - aCount G u x = (nbr G (doubleThird G u) x).card := by
    rw [C.outer_paths G hu x hx,Nat.add_sub_cancel_left]
  have he := sum_congr (s₁ := outer G u) rfl (fun x hx =>
    congrArg (fun q => q * bCount G u x) (hq x hx))
  rw [he] at h
  obtain ⟨hU,_,hB⟩ := C.outer_stats G hu
  change (outer G u).card = 51 + (doubleThird G u).card at hU
  change _ = 96+8*(doubleThird G u).card+within G u 3 at hB
  rw [hU,hB] at h
  dsimp only
  omega

private lemma Model208.double_le (C : Model208 G) {u : V} (hu : u ∈ active G) :
    (doubleThird G u).card ≤ 1 := by
  let U := outer G u
  let Q := fun x => (nbr G (doubleThird G u) x).card
  let k := (doubleThird G u).card
  have hb := (C.third_counts G hu).2
  change 2*within G u 3 + 6*k ≤ 12 at hb
  by_contra! hk
  obtain ⟨hU,hA,_⟩ := C.outer_stats G hu
  change U.card = 51+k at hU
  change (∑ x ∈ U, aCount G u x) + 4*k + within G u 3 = 108 at hA
  have hD : 2*U.card ≤ (∑ x ∈ U, sqDef G u x) + ∑ x ∈ U, aCount G u x := by
    rw [← sum_add_distrib]
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := U) (f := fun _ => 2) (fun x hx => (C.sqDef_add_parents G hx).1))
  have hq := C.sum_extra_paths_bound G u
  change (∑ x ∈ U, Q x) ≤ 2*k at hq
  have hqw : (∑ x ∈ U, Q x*bCount G u x) ≤ 3*(∑ x ∈ U, Q x) := by
    rw [mul_sum]
    exact sum_le_sum (fun _ hx => C.extra_path_weight_bound G hx)
  have he := C.refined_defect G hu
  change 2*(∑ x ∈ U, sqDef G u x) + _ + _ + 24*k + 4*within G u 3 =
    24 + 2*(∑ x ∈ U, Q x*bCount G u x) at he
  omega

omit [Fintype V] [DecidableEq V] in
private lemma equal_of_sum_equal_of_le (S : Finset V) {f g : V → ℕ}
    (hle : ∀ x ∈ S, f x ≤ g x) (he : (∑ x ∈ S, f x) = ∑ x ∈ S, g x)
    {x : V} (hx : x ∈ S) : f x = g x := by
  by_contra hn
  have hs := sum_lt_sum hle ⟨x,hx,lt_of_le_of_ne (hle x hx) hn⟩
  omega

private lemma Model208.double_independent (C : Model208 G) {u : V}
    (hd : (doubleThird G u).Nonempty) : within G u 3 = 0 := by
  obtain ⟨z,hz⟩ := hd
  have hu := layer_root_active G (mem_filter.mp hz).1 (by decide)
  let U := outer G u
  let D := doubleThird G u
  let Q := fun x => (nbr G D x).card
  let A := directions G u
  let w := outerPaths G u
  let a := aCount G u
  let b := bCount G u
  have hk : D.card = 1 := le_antisymm (C.double_le G hu) (card_pos.mpr ⟨z,hz⟩)
  have hDz : D = {z} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hz)
    rw [card_singleton,hk]
  have hb := (C.third_counts G hu).2
  change 2*within G u 3 + 6*D.card ≤ 12 at hb
  have hpar : 2 ∣ within G u 3 := internalCount_even G (layer G u 3)
  by_contra! hn
  have hW : within G u 3 = 2 := by omega
  obtain ⟨hU,hA,hB⟩ := C.outer_stats G hu
  change U.card = 51+D.card at hU
  change (∑ x ∈ U, a x) + 4*D.card+within G u 3 = 108 at hA
  change (∑ x ∈ U, b x) = 96+8*D.card+within G u 3 at hB
  have hD : 2*U.card ≤ (∑ x ∈ U, sqDef G u x) + ∑ x ∈ U, a x := by
    rw [← sum_add_distrib]
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := U) (f := fun _ => 2) (fun x hx => (C.sqDef_add_parents G hx).1))
  have hq := C.sum_extra_paths_bound G u
  change (∑ x ∈ U, Q x) ≤ 2*D.card at hq
  have hqw : (∑ x ∈ U, Q x*b x) ≤ 3*(∑ x ∈ U, Q x) := by
    rw [mul_sum]
    exact sum_le_sum (fun _ hx => C.extra_path_weight_bound G hx)
  have he := C.refined_defect G hu
  change 2*(∑ x ∈ U, sqDef G u x) + 2*(∑ x ∈ U, (w x-(A x).card)*b x) +
    (∑ v ∈ layer G u 1, dirOverlap G u v) + 24*D.card + 4*within G u 3 =
      24 + 2*(∑ x ∈ U, Q x*b x) at he
  have hA2 : (∑ x ∈ U, (sqDef G u x + a x)) = ∑ _x ∈ U, 2 := by
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul]
    omega
  have hap (x : V) (hx : x ∈ U) : a x = 1 ∨ a x = 2 :=
    (C.sqDef_add_parents G hx).2
      (equal_of_sum_equal_of_le U (fun _ hx => (C.sqDef_add_parents G hx).1) hA2.symm hx).symm
  have hQeq : (∑ x ∈ U, Q x*b x) = ∑ x ∈ U, 3*Q x := by
    rw [← mul_sum]
    omega
  have hQone (x : V) (hx : x ∈ U) (h : 0 < Q x) : a x = 1 := by
    have hab := outer_ab G C.regular hx
    have hh := equal_of_sum_equal_of_le U (fun _ hx => C.extra_path_weight_bound G hx) hQeq hx
    change Q x*b x = 3*Q x at hh
    by_contra! hne
    have hb' : b x = 2 := by have := hap x hx; change a x + b x = 4 at hab; omega
    rw [hb',Nat.mul_comm (Q x) 2] at hh
    omega
  let T := U.filter (fun x => 0 < Q x)
  have hQle (x : V) : Q x ≤ 1 := by
    have hsub : nbr G D x ⊆ D := filter_subset _ _
    exact (card_le_card hsub).trans_eq hk
  have hT : T.card = 2 := by
    have hE (x : V) (_hx : x ∈ U) : Q x = if 0 < Q x then 1 else 0 := by
      have := hQle x
      split <;> omega
    have hsum : (∑ x ∈ U, Q x) = T.card := by
      rw [sum_congr rfl hE,← sum_filter, sum_const,Nat.nsmul_eq_mul,mul_one]
    omega
  have h2T (x : V) (hx : x ∈ U) : a x = 1 ↔ x ∈ T := by
    constructor
    · intro ha
      have hsub : T ⊆ byParents G u U 1 := by
        intro y hy
        obtain ⟨hy,hyq⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hy,hQone y hy hyq⟩
      have hcard : (byParents G u U 1).card = 2 := by
        have heq (y : V) (hy : y ∈ U) : a y + (if a y = 1 then 1 else 0) = 2 := by
          rcases hap y hy with h | h <;> simp [h]
        have hsum := sum_congr (s₁ := U) rfl heq
        rw [sum_add_distrib,← sum_filter,sum_const,sum_const,Nat.nsmul_eq_mul,
          Nat.nsmul_eq_mul,mul_one] at hsum
        change (∑ x ∈ U, a x) + (byParents G u U 1).card = U.card*2 at hsum
        omega
      have hEq := eq_of_subset_of_card_le hsub (by omega)
      exact hEq.symm ▸ mem_filter.mpr ⟨hx,ha⟩
    · intro h
      exact hQone x hx (mem_filter.mp h).2
  have hAt (x : V) (hx : x ∈ T) :
      A x = (layer G u 1).filter (fun v => 0 < branch G u v 2 z) := by
    obtain ⟨hx,hqx⟩ := mem_filter.mp hx
    have ha := hQone x hx hqx
    have hQx : z ∈ nbr G (layer G u 3) x := by
      obtain ⟨z',hz'⟩ := card_pos.mp hqx
      obtain ⟨hzz',hadj⟩ := (mem_nbr G).mp hz'
      rw [hDz,mem_singleton] at hzz'
      subst z'
      exact (mem_nbr G).mpr ⟨(mem_filter.mp hz).1,hadj⟩
    have hP : nbr G (layer G u 3) x = {z} := by
      symm
      refine eq_of_subset_of_card_le (singleton_subset_iff.mpr hQx) ?_
      rw [card_singleton]
      change a x ≤ 1
      omega
    have h₄ := outer_four G hx ((mem_nbr G).mp hQx).1 ((mem_nbr G).mp hQx).2
    ext v
    change (v ∈ directions G u x) ↔ _
    simp only [directions,mem_filter,h₄,and_true]
    change (_ ∧ 0 < ∑ y ∈ nbr G (layer G u 3) x, branch G u v 2 y) ↔ _
    rw [hP,sum_singleton]
  obtain ⟨v,hv⟩ := C.exists_dir G hu
  let S := dirOuter G u v
  have hsub (x : V) (hx : x ∈ S) : b x = 2 + (if x ∈ T then 1 else 0) := by
    have hxo := (mem_filter.mp hx).1
    have hab := outer_ab G C.regular hxo
    change a x+b x = 4 at hab
    by_cases h : x ∈ T
    · have := (h2T x hxo).mpr h
      simp [h]
      omega
    · have hne : a x ≠ 1 := fun he => h ((h2T x hxo).mp he)
      have hp := hap x hxo
      simp [h]
      omega
  have hsum : (∑ x ∈ S, b x) = 2*S.card + (S ∩ T).card := by
    rw [sum_congr rfl hsub,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,
      ← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one,filter_mem_eq_inter,Nat.mul_comm 2]
  have hEven : (S ∩ T).card = 0 ∨ (S ∩ T).card = 2 := by
    by_cases h : v ∈ (layer G u 1).filter (fun v => 0 < branch G u v 2 z)
    · right
      have heq : S ∩ T = T := inter_eq_right.mpr (fun x hx => by
        have hvx : v ∈ directions G u x := by
          change v ∈ A x
          rw [hAt x hx]
          exact h
        exact mem_filter.mpr ⟨(mem_filter.mp hx).1,hvx⟩)
      rw [heq,hT]
    · left
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxS,hxT⟩ := mem_inter.mp hx
      apply h
      rw [← hAt x hxT]
      exact (mem_filter.mp hxS).2
  have hdv := dir_weight G C.close hv
  have hov : (∑ v ∈ layer G u 1, dirOverlap G u v) = 0 := by omega
  rw [sum_eq_zero_iff.mp hov v hv] at hdv
  change 2*(∑ x ∈ S, b x) = (∑ x ∈ U, b x) + 0 at hdv
  omega

/-! ### Six-cycles and reversal of shortest paths -/

private lemma Model208.third_unique (C : Model208 G) {u z : V}
    (hz : z ∈ layer G u 3) (hn : z ∉ doubleThird G u) :
    (nbr G (layer G u 2) z).card = 1 := by
  rcases (C.third_counts G (layer_root_active G hz (by decide))).1 z hz with h | h
  · exact h
  · exact (hn (mem_filter.mpr ⟨hz,h⟩)).elim

private lemma Model208.seven_unique (C : Model208 G) : ThirdUniqueSeven G := by
  intro u hH z hz
  apply C.third_unique G hz
  intro hd
  have h := C.double_independent G ⟨z,hd⟩
  omega

private lemma Model208.double_mem (C : Model208 G) {u a b d e z : V}
    (ua : G.Adj u a) (ab : G.Adj a b) (bz : G.Adj b z)
    (ud : G.Adj u d) (de : G.Adj d e) (ez : G.Adj e z)
    (ub : u ≠ b) (ue : u ≠ e) (az : a ≠ z) (dz : d ≠ z) (be : b ≠ e) :
    z ∈ doubleThird G u := by
  obtain ⟨_,hb,hz⟩ := C.three G ua ab bz ub az
  obtain ⟨_,he,_⟩ := C.three G ud de ez ue dz
  have h₂ := Finset.card_le_card (s := {b,e})
    (t := nbr G (layer G u 2) z) (by simp [insert_subset_iff, mem_nbr, hb,he,bz.symm,ez.symm])
  rw [Finset.card_pair be] at h₂
  have hr := (C.third_counts G (adj_active G ua)).1 z hz
  dsimp only at hr
  exact mem_filter.mpr ⟨hz,by omega⟩

private lemma Model208.double_chain (C : Model208 G) {u z : V}
    (hz : z ∈ doubleThird G u) :
    ∃ a b e d : V, G.Adj u a ∧ G.Adj a b ∧ G.Adj b z ∧
      G.Adj z e ∧ G.Adj e d ∧ G.Adj d u ∧
      a ∈ layer G u 1 ∧ b ∈ layer G u 2 ∧ z ∈ layer G u 3 ∧
      e ∈ layer G u 2 ∧ d ∈ layer G u 1 ∧ a ≠ d ∧ b ≠ e := by
  obtain ⟨hz,hp⟩ := mem_filter.mp hz
  obtain ⟨b,e,hbe,hp⟩ := Finset.card_eq_two.mp hp
  have hb : b ∈ nbr G (layer G u 2) z := by simp [hp]
  have he : e ∈ nbr G (layer G u 2) z := by simp [hp]
  obtain ⟨hb,hzb⟩ := (mem_nbr G).mp hb
  obtain ⟨he,hze⟩ := (mem_nbr G).mp he
  obtain ⟨a,ha⟩ := parent G hb
  obtain ⟨d,hd⟩ := parent G he
  obtain ⟨ha,hba⟩ := (mem_nbr G).mp ha
  obtain ⟨hd,hed⟩ := (mem_nbr G).mp hd
  have had : a ≠ d := by
    intro h
    subst d
    have hz₂ := two_steps_of_edge_count G C.close C.regular (by have := C.size; omega) hba.symm hzb.symm
      (layer_ne G (by decide) ha hz)
    exact hbe (parent_ident G ((C.shallow G ((mem_layer G).mp ha).1).2.2 1 (by decide) z hz₂)
      ((layer_one_adj G).mpr hba.symm) ((layer_one_adj G).mpr hed.symm) hzb hze)
  exact ⟨a,b,e,d,(layer_one_adj G).mp ha,hba.symm,hzb.symm,hze,hed,
    ((layer_one_adj G).mp hd).symm,ha,hb,hz,he,hd,had,hbe⟩

private lemma Model208.double_reverse (C : Model208 G) {u z : V}
    (hz : z ∈ doubleThird G u) : u ∈ doubleThird G z := by
  obtain ⟨a,b,e,d,e₀,e₁,e₂,e₃,e₄,e₅,ha,hb,hz,he,hd,had,_⟩ := C.double_chain G hz
  have h₀ : u ∈ layer G u 0 := (mem_layer G).mpr ⟨adj_active G e₀,edist_self⟩
  exact C.double_mem G e₂.symm e₁.symm e₀.symm e₃ e₄ e₅
    (layer_ne G (by decide) hz ha) (layer_ne G (by decide) hz hd)
    (layer_ne G (by decide) hb h₀) (layer_ne G (by decide) he h₀) had

private lemma Model208.double_outer (C : Model208 G) {u z x : V}
    (hz : z ∈ doubleThird G u) (hzx : G.Adj z x) (hx : x ∉ layer G u 2) :
    x ∈ layer G u 4 := by
  have hz₃ := (mem_filter.mp hz).1
  obtain ⟨i,hi,hl,hh⟩ := adj_layer_bounds G hz₃ hzx
  have h_cases : i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h_cases with rfl | rfl | rfl
  · exact (hx hi).elim
  · exact (within_zero_adj G (C.double_independent G ⟨z,hz⟩) hz₃ hi hzx).elim
  · exact hi

private lemma Model208.cycle6_chain (C : Model208 G) (c : IndexedCycle G 6) :
    c.1 3 ∈ doubleThird G (c.1 0) :=
  C.double_mem G (c.2.2 0) (c.2.2 1) (c.2.2 2)
    (c.2.2 5).symm (c.2.2 4).symm (c.2.2 3).symm
    (c.2.1.ne (by decide)) (c.2.1.ne (by decide)) (c.2.1.ne (by decide))
    (c.2.1.ne (by decide)) (c.2.1.ne (by decide))

private lemma Model208.cycle6_layers (C : Model208 G) (c : Cycle6 G) :
    c.1 1 ∈ layer G (c.1 0) 1 ∧ c.1 2 ∈ layer G (c.1 0) 2 ∧
    c.1 3 ∈ layer G (c.1 0) 3 ∧ c.1 4 ∈ layer G (c.1 0) 2 ∧
    c.1 5 ∈ layer G (c.1 0) 1 := by
  have ⟨ha,hb,hz⟩ := C.three G (c.2.2 0) (c.2.2 1) (c.2.2 2)
    (c.2.1.ne (by decide)) (c.2.1.ne (by decide))
  have ⟨hd,he,_⟩ := C.three G (c.2.2 5).symm (c.2.2 4).symm (c.2.2 3).symm
    (c.2.1.ne (by decide)) (c.2.1.ne (by decide))
  exact ⟨ha,hb,hz,he,hd⟩

private lemma Model208.cycle6_parents (C : Model208 G) (c : Cycle6 G) :
    nbr G (layer G (c.1 0) 2) (c.1 3) = {c.1 2,c.1 4} := by
  obtain ⟨_,h2,_,h4,_⟩ := C.cycle6_layers G c
  have hc := (mem_filter.mp (C.cycle6_chain G c)).2
  symm
  apply eq_of_subset_of_card_le
  · rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨(mem_nbr G).mpr ⟨h2,(c.2.2 2).symm⟩,(mem_nbr G).mpr ⟨h4,c.2.2 3⟩⟩
  · rw [hc,card_pair (c.2.1.ne (by decide))]

private lemma Model208.cycle6_mem (C : Model208 G) (c : IndexedCycle G 6) (i : ZMod 6) :
    c.1 i ∈ sixRoots G := by
  have h := C.cycle6_chain G (indexedCycleReindex G c (i,false))
  exact (mem_sixRoots G).mpr ⟨_,by simpa [indexedCycleReindex,indexedCycleIndex] using h⟩

private lemma Model208.double_cycle (C : Model208 G) {u z : V}
    (hz : z ∈ doubleThird G u) :
    ∃ c : IndexedCycle G 6, c.1 0 = u ∧ c.1 3 = z := by
  obtain ⟨a,b,e,d,e₀,e₁,e₂,e₃,e₄,e₅,ha,hb,hz,he,hd,had,hbe⟩ := C.double_chain G hz
  let q : ZMod 6 → V := ![u,a,b,z,e,d]
  let depth : ZMod 6 → ℕ := ![0,1,2,3,2,1]
  have hlevel (i : ZMod 6) : q i ∈ layer G u (depth i) := by
    have h₀ : u ∈ layer G u 0 := (mem_layer G).mpr ⟨adj_active G e₀,edist_self⟩
    fin_cases i <;> assumption
  have hinj : Function.Injective q := by
    intro i j hij
    have hdepth : depth i = depth j := by
      by_contra h
      exact layer_ne G h (hlevel i) (hlevel j) hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals try solve | exfalso; exact had hij | exfalso; exact had hij.symm
    all_goals try solve | exfalso; exact hbe hij | exfalso; exact hbe hij.symm
    all_goals exfalso; revert hdepth; decide
  have hadj (i : ZMod 6) : G.Adj (q i) (q (i+1)) := by
    fin_cases i <;> assumption
  exact ⟨⟨q,hinj,hadj⟩,rfl,rfl⟩

private lemma Model208.double_parents_six (C : Model208 G) {u z x : V}
    (hz : z ∈ doubleThird G u) (hx : x ∈ layer G u 2) (hzx : G.Adj z x) :
    x ∈ sixRoots G := by
  obtain ⟨c,rfl,rfl⟩ := C.double_cycle G hz
  have h : x ∈ ({c.1 2,c.1 4} : Finset V) :=
    C.cycle6_parents G c ▸ (mem_nbr G).mpr ⟨hx,hzx⟩
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl | rfl
  · exact C.cycle6_mem G c 2
  · exact C.cycle6_mem G c 4

private lemma Model208.double_of_neighbor (C : Model208 G) {u v x : V}
    (huv : G.Adj u v) (hx : x ∈ doubleThird G v) (hu : u ∉ layer G x 2) :
    x ∈ layer G u 4 := by
  exact layer_rev G ((mem_layer G).mp (mem_filter.mp hx).1).1 (C.double_outer G (C.double_reverse G hx) huv.symm hu)

private lemma Model208.from_six_direction (C : Model208 G) {u v z : V}
    (hu : u ∉ sixRoots G) (huv : G.Adj u v) (hz : z ∈ doubleThird G v) :
    z ∈ layer G u 4 := by
  apply C.double_of_neighbor G huv hz
  intro hu'
  exact hu (C.double_parents_six G (C.double_reverse G hz) hu' huv.symm)

private lemma Model208.cycle6_eq_of_parents (C : Model208 G) {c d : Cycle6 G}
    (h0 : c.1 0 = d.1 0) (h2 : c.1 2 = d.1 2) (h3 : c.1 3 = d.1 3) (h4 : c.1 4 = d.1 4) :
    c = d := by
  obtain ⟨hc1,hc2,_,hc4,hc5⟩ := C.cycle6_layers G c
  obtain ⟨hd1,_,_,_,hd5⟩ := C.cycle6_layers G d
  rw [← h0] at hd1 hd5
  have hu := adj_active G (c.2.2 0)
  have h1 : c.1 1 = d.1 1 := parent_ident G ((C.shallow G hu).2.2 1 (by decide) _ hc2)
    hc1 hd1 (c.2.2 1).symm (h2 ▸ (d.2.2 1).symm)
  have h5 : c.1 5 = d.1 5 := parent_ident G ((C.shallow G hu).2.2 1 (by decide) _ hc4)
    hc5 hd5 (c.2.2 4) (h4 ▸ d.2.2 4)
  apply Subtype.ext
  funext i
  fin_cases i <;> assumption

private lemma Model208.cycle6_same_root (C : Model208 G) {c d : Cycle6 G} (h0 : c.1 0 = d.1 0) :
    cycleVerts G c = cycleVerts G d := by
  have hc := C.cycle6_chain G c
  have hd := C.cycle6_chain G d
  rw [← h0] at hd
  have hD := C.double_le G (adj_active G (c.2.2 0))
  have h3 : c.1 3 = d.1 3 := by
    by_contra h
    have hs : {c.1 3,d.1 3} ⊆ doubleThird G (c.1 0) := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨hc,hd⟩
    have hh := card_le_card hs
    rw [card_pair h] at hh
    omega
  have hcd := C.cycle6_parents G c
  rw [h0,h3,C.cycle6_parents G d] at hcd
  have h2 : d.1 2 = c.1 2 ∨ d.1 2 = c.1 4 := by
    have hh : d.1 2 ∈ ({c.1 2,c.1 4} : Finset V) := hcd ▸ mem_insert_self _ _
    simpa only [mem_insert,mem_singleton] using hh
  have h4 : d.1 4 = c.1 2 ∨ d.1 4 = c.1 4 := by
    have hh : d.1 4 ∈ ({c.1 2,c.1 4} : Finset V) :=
      hcd ▸ mem_insert_of_mem (mem_singleton_self _)
    simpa only [mem_insert,mem_singleton] using hh
  rcases h2 with h2 | h2
  · have h4' : d.1 4 = c.1 4 := h4.resolve_left
      (fun h => d.2.1.ne (by decide : (2 : ZMod 6) ≠ 4) (h2.trans h.symm))
    rw [C.cycle6_eq_of_parents G h0 h2.symm h3 h4'.symm]
  · have h4' : d.1 4 = c.1 2 := h4.resolve_right
      (fun h => d.2.1.ne (by decide : (2 : ZMod 6) ≠ 4) (h2.trans h.symm))
    have he : d = indexedCycleReindex G c (0,true) :=
      C.cycle6_eq_of_parents G h0.symm h2 h3.symm h4'
    rw [he,cycleVerts_reindex G]

private lemma Model208.cycle6_same_support (C : Model208 G) {c d : Cycle6 G} {x : V}
    (hx : x ∈ cycleVerts G c) (hy : x ∈ cycleVerts G d) : cycleVerts G c = cycleVerts G d := by
  obtain ⟨i,_,hi⟩ := mem_image.mp hx
  obtain ⟨j,_,hj⟩ := mem_image.mp hy
  let c' := indexedCycleReindex G c (i,false)
  let d' := indexedCycleReindex G d (j,false)
  have h₀ : c'.1 0 = d'.1 0 := by
    change c.1 (indexedCycleIndex (i,false) 0) = d.1 (indexedCycleIndex (j,false) 0)
    simpa [indexedCycleIndex] using hi.trans hj.symm
  exact (cycleVerts_reindex G c (i,false)).symm.trans
    ((C.cycle6_same_root G h₀).trans (cycleVerts_reindex G d (j,false)))

private lemma Model208.sixRoots_dvd (C : Model208 G) : 6 ∣ (sixRoots G).card := by
  let B := (univ : Finset (Cycle6 G)).image (cycleVerts G)
  have hdis : (↑B : Set (Finset V)).PairwiseDisjoint id := by
    intro S hS T hT hne
    obtain ⟨c,_,rfl⟩ := mem_image.mp hS
    obtain ⟨d,_,rfl⟩ := mem_image.mp hT
    exact Finset.disjoint_left.mpr (fun _ hx hy => hne (C.cycle6_same_support G hx hy))
  have hU : B.biUnion id = sixRoots G := by
    ext x
    simp only [mem_biUnion,id_eq]
    constructor
    · rintro ⟨S,hS,hx⟩
      obtain ⟨c,_,rfl⟩ := mem_image.mp hS
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact C.cycle6_mem G c i
    · intro hx
      obtain ⟨z,hz⟩ := (mem_sixRoots G).mp hx
      obtain ⟨c,hc,_⟩ := C.double_cycle G hz
      exact ⟨cycleVerts G c,mem_image_of_mem _ (mem_univ c),hc ▸ cycleVerts_mem G c 0⟩
  have hterm : (∑ S ∈ B, (id S).card) = ∑ _S ∈ B, 6 := by
    apply sum_congr rfl
    intro S hS
    obtain ⟨c,_,rfl⟩ := mem_image.mp hS
    exact cycleVerts_card G c
  have h := card_biUnion hdis
  rw [hU,hterm,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at h
  exact ⟨B.card,h⟩

private lemma Model208.branch_three (C : Model208 G) {u v x : V}
    (hv : v ∈ layer G u 1) (hx : x ∈ layer G u 4) :
    branch G u v 3 x = (if v ∈ directions G u x then 1 else 0) +
      (if x ∈ doubleThird G v then 1 else 0) := by
  simp only [mem_directions_iff, hv, hx, true_and]
  by_cases hx' : x ∈ layer G v 3
  · rw [ite_eq_left hx', branch_eq_paths G hv hx hx',
      paths_three_eq_parents G ((mem_layer G).mp hv).1 (C.shallow G ((mem_layer G).mp hv).1).2.2]
    by_cases hd : x ∈ doubleThird G v
    · rw [ite_eq_left hd, (mem_filter.mp hd).2]
    · rw [ite_eq_right hd, C.third_unique G hx' hd]
  · have hn : x ∉ doubleThird G v := fun hd => hx' (mem_filter.mp hd).1
    rw [ite_eq_right hx',ite_eq_right hn]
    exact Nat.eq_zero_of_not_pos (fun h => hx' (branch_layer G hv hx h))

private lemma Model208.directions_card_defect (C : Model208 G) {u x : V}
    (hu : u ∈ active G) :
    outerPaths G u x = (directions G u x).card +
      ((layer G u 1).filter (fun v => x ∈ layer G u 4 ∧ x ∈ doubleThird G v)).card := by
  by_cases h₄ : x ∈ layer G u 4
  · rw [outerPaths, ite_eq_left h₄, ← branch_sum G hu h₄,
      sum_congr rfl (fun v hv => C.branch_three G hv h₄),sum_add_distrib]
    simp only [card_eq_sum_ones, sum_filter, h₄, true_and]
    congr 1
    rw [← sum_filter]
    congr 1
    ext v
    have hs : directions G u x ⊆ layer G u 1 := filter_subset _ _
    simp only [mem_filter]
    exact ⟨And.right, fun hv => ⟨hs hv,hv⟩⟩
  · simp [h₄,outerPaths,directions]

private def opposite (u : V) : V :=
  if h : (doubleThird G u).Nonempty then h.choose else u

omit [DecidableEq V] in
private lemma opposite_mem {u : V} (hu : u ∈ sixRoots G) :
    opposite G u ∈ doubleThird G u := by
  have h := (mem_sixRoots G).mp hu
  rw [opposite,dite_eq_left h]
  exact h.choose_spec

private lemma Model208.double_singleton (C : Model208 G) {u : V} (hu : u ∈ sixRoots G) :
    doubleThird G u = {opposite G u} := by
  have h := opposite_mem G hu
  apply Eq.symm
  apply eq_of_subset_of_card_le (singleton_subset_iff.mpr h)
  rw [card_singleton]
  exact C.double_le G (mem_filter.mp hu).1

private lemma Model208.opposite_six (C : Model208 G) {u : V} (hu : u ∈ sixRoots G) :
    opposite G u ∈ sixRoots G :=
  (mem_sixRoots G).mpr ⟨u,C.double_reverse G (opposite_mem G hu)⟩

private lemma Model208.opposite_opposite (C : Model208 G) {u : V} (hu : u ∈ sixRoots G) :
    opposite G (opposite G u) = u := by
  have h := C.double_reverse G (opposite_mem G hu)
  rw [C.double_singleton G (C.opposite_six G hu),mem_singleton] at h
  exact h.symm

private def sixDirs (u : V) : Finset V := nbr G (layer G (opposite G u) 2) u

omit [DecidableEq V] in
private lemma sixDirs_subset (u : V) : sixDirs G u ⊆ layer G u 1 := by
  intro v hv
  exact (layer_one_adj G).mpr ((mem_nbr G).mp hv).2

private lemma Model208.sixDirs_card (C : Model208 G) {u : V} (hu : u ∈ sixRoots G) :
    (sixDirs G u).card = 2 :=
  (mem_filter.mp (C.double_reverse G (opposite_mem G hu))).2

private lemma Model208.sixDirs_six (C : Model208 G) {u v : V} (hu : u ∈ sixRoots G)
    (hv : v ∈ sixDirs G u) : v ∈ sixRoots G :=
  C.double_parents_six G (C.double_reverse G (opposite_mem G hu))
    ((mem_nbr G).mp hv).1 ((mem_nbr G).mp hv).2

private lemma Model208.sixDirs_of_cycle (C : Model208 G) (c : Cycle6 G) :
    opposite G (c.1 0) = c.1 3 ∧ sixDirs G (c.1 0) = {c.1 1,c.1 5} := by
  have hmem := C.cycle6_chain G c
  have hu := C.cycle6_mem G c 0
  rw [C.double_singleton G hu,mem_singleton] at hmem
  refine ⟨hmem.symm,?_⟩
  have h := C.cycle6_parents G (indexedCycleReindex G c (3,false))
  change nbr G (layer G (c.1 3) 2) (c.1 0) = {c.1 5,c.1 1} at h
  unfold sixDirs
  rw [← hmem,h,pair_comm]

private lemma Model208.outside_six_distance (C : Model208 G) {u v : V} (hu : u ∈ sixRoots G)
    (hv : v ∈ layer G u 1) (hv' : v ∉ sixDirs G u) :
    v ∈ layer G (opposite G u) 4 ∧ opposite G u ∈ layer G v 4 := by
  have huv := (layer_one_adj G).mp hv
  have h := C.double_outer G (C.double_reverse G (opposite_mem G hu)) huv
    (fun h => hv' ((mem_nbr G).mpr ⟨h,huv⟩))
  exact ⟨h,layer_rev G ((mem_filter.mp (C.opposite_six G hu)).1) h⟩

private lemma Model208.dirDouble_le (C : Model208 G) {u v : V} (hv : v ∈ layer G u 1) :
    (dirDouble G u v).card ≤ 1 :=
  (card_le_card (filter_subset _ _)).trans (C.double_le G ((mem_layer G).mp hv).1)

private lemma Model208.dirDouble_eq (C : Model208 G) {u v : V} (hv : v ∈ layer G u 1) :
    dirDouble G u v =
      if v ∈ sixRoots G ∧ u ∉ sixDirs G v then {opposite G v} else ∅ := by
  have huv := (layer_one_adj G).mp hv
  by_cases h : v ∈ sixRoots G
  · rw [dirDouble,C.double_singleton G h]
    by_cases h' : u ∈ sixDirs G v
    · have hl := ((mem_nbr G).mp h').1
      have hn : opposite G v ∉ layer G u 4 :=
        fun h4 => layer_ne G (by decide : (2 : ℕ) ≠ 4) hl
          (layer_rev G (adj_active G huv) h4) rfl
      simp [h,h',hn,filter_singleton]
    · have h4 := (C.outside_six_distance G h ((layer_one_adj G).mpr huv.symm) h').2
      simp [h,h',h4,filter_singleton]
  · have he : doubleThird G v = ∅ := not_nonempty_iff_eq_empty.mp (fun hd => h ((mem_sixRoots G).mpr hd))
    simp [dirDouble,h,he]

private lemma directions_reverse {u x : V}
    (hx : x ∈ layer G u 4) : directions G u x = nbr G (layer G x 3) u := by
  ext v
  simp only [mem_directions_iff,mem_nbr,hx,true_and,layer_one_adj G]
  have hRev (hv : G.Adj u v) : x ∈ layer G v 3 ↔ v ∈ layer G x 3 :=
    ⟨layer_rev G (adj_active G hv.symm),layer_rev G ((mem_layer G).mp hx).1⟩
  constructor
  · rintro ⟨hv,hvx⟩
    exact ⟨(hRev hv).mp hvx,hv⟩
  · rintro ⟨hvx,hv⟩
    exact ⟨hv,(hRev hv).mpr hvx⟩

private lemma Model208.dup_rev (C : Model208 G) {u x : V} (hx : x ∈ layer G u 4) :
    dupDirs G u x = nbr G (doubleThird G x) u := by
  ext v
  simp only [dupDirs,mem_filter,hx,true_and,mem_nbr,layer_one_adj G]
  exact ⟨fun ⟨hv,hd⟩ => ⟨C.double_reverse G hd,hv⟩,
    fun ⟨hd,hv⟩ => ⟨hv,C.double_reverse G hd⟩⟩

private lemma Model208.dup_le (C : Model208 G) {u x : V} :
    (dupDirs G u x).card ≤ 1 := by
  by_cases hx : x ∈ layer G u 4
  · rw [C.dup_rev G hx]
    exact (card_le_card (filter_subset _ _)).trans (C.double_le G ((mem_layer G).mp hx).1)
  · simp [dupDirs,hx]

private lemma Model208.paths_eq_directions_add (C : Model208 G) {u x : V} (hu : u ∈ active G) :
    outerPaths G u x = (directions G u x).card + (dupDirs G u x).card :=
  C.directions_card_defect G hu

private lemma Model208.outer_no_double (C : Model208 G) {u : V} (hu : u ∈ active G)
    (hD : (doubleThird G u).card = 0) {x : V} (hx : x ∈ outer G u) :
    outerPaths G u x = aCount G u x := by
  have h := C.outer_paths G hu x hx
  rw [card_eq_zero.mp hD] at h
  simpa [nbr] using h

private lemma Model208.outer_pos (C : Model208 G) {u x : V} (hu : u ∈ active G)
    (hx : x ∈ outer G u) : 0 < aCount G u x := by
  by_contra! h
  have ha : aCount G u x = 0 := by omega
  have hQ : (nbr G (doubleThird G u) x).card ≤ aCount G u x :=
    card_le_card (fun y hy => (mem_nbr G).mpr
      ⟨(mem_filter.mp ((mem_nbr G).mp hy).1).1,((mem_nbr G).mp hy).2⟩)
  have hW := C.outer_paths G hu x hx
  have hA := directions_le G (x := x) hu
  have he : directions G u x = ∅ := card_eq_zero.mp (by omega)
  let S := nbr G (outer G u) x
  have hs : S.card = 4 := by
    have h := outer_ab G C.regular hx
    change aCount G u x + S.card = 4 at h
    omega
  have hneighbor (y : V) (hy : y ∈ S) : 1 ≤ (nbr G (doubleThird G u) y).card := by
    obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
    have hc := card_le_card (outer_cover G C.close hx hy hxy)
    rw [he,empty_union,C.neighbor_card G hu] at hc
    have hb : 0 < bCount G u y := card_pos.mpr ⟨x,(mem_nbr G).mpr ⟨hx,hxy.symm⟩⟩
    have hd := outer_ab G C.regular hy
    have hpy := C.outer_paths G hu y hy
    have hAy := directions_le G (x := y) hu
    omega
  have hb := (sum_le_sum (s := S) hneighbor).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _ : S ⊆ outer G u) (fun _ _ _ => Nat.zero_le _))
  rw [sum_const,Nat.nsmul_eq_mul,mul_one,hs] at hb
  have hq := C.sum_extra_paths_bound G u
  have hd := C.double_le G hu
  omega

private lemma Model208.outer_is_layer4 (C : Model208 G) {u : V} (hu : u ∈ active G) :
    outer G u = layer G u 4 := by
  exact Subset.antisymm (fun _ hx => outer_layer4_of_parent G hx (C.outer_pos G hu hx))
    (fun _ hx => layer4_outer G hx)

private lemma Model208.not_six_of_seven (C : Model208 G) {u : V} (h : 0 < within G u 3) :
    u ∉ sixRoots G := fun hu => h.ne' (C.double_independent G ((mem_sixRoots G).mp hu))

omit [DecidableEq V] in
private lemma double_eq_zero_of_not_six {u : V} (h : u ∉ sixRoots G) :
    (doubleThird G u).card = 0 :=
  Nat.eq_zero_of_not_pos (fun hp => h ((mem_sixRoots G).mpr (card_pos.mp hp)))

omit [DecidableEq V] in
private lemma sixDirs_empty_of_not_six {u : V} (hu : u ∉ sixRoots G) : sixDirs G u = ∅ := by
  have h : ¬ (doubleThird G u).Nonempty := fun hd => hu ((mem_sixRoots G).mpr hd)
  rw [eq_empty_iff_forall_notMem]
  intro v hv
  have h₁ := sixDirs_subset G u hv
  have h₂ := ((mem_nbr G).mp hv).1
  rw [opposite,dite_eq_right h] at h₂
  exact layer_ne G (by decide : (1 : ℕ) ≠ 2) h₁ h₂ rfl

private lemma sixDirs_iff {u v : V} (hu : u ∈ sixRoots G)
    (hv : v ∈ layer G u 1) :
    v ∈ sixDirs G u ↔ opposite G u ∈ thirdDir G u v := by
  have hx := (mem_filter.mp (opposite_mem G hu)).1
  rw [third_dir_iff G hv]
  constructor
  · intro h
    obtain ⟨hv₂,hvu⟩ := (mem_nbr G).mp h
    exact ⟨hx,layer_rev G ((mem_layer G).mp hx).1 hv₂⟩
  · rintro ⟨_,hv'⟩
    exact (mem_nbr G).mpr ⟨layer_rev G ((mem_layer G).mp hv).1 hv', (layer_one_adj G).mp hv⟩

private lemma Model208.branch_two_indicator (C : Model208 G) {u v x : V}
    (hv : v ∈ layer G u 1) (hx : x ∈ layer G u 3) :
    branch G u v 2 x = if x ∈ thirdDir G u v then 1 else 0 := by
  simp only [third_dir_iff G hv,hx,true_and]
  by_cases h : x ∈ layer G v 2
  · rw [ite_eq_left h,branch_eq_paths G hv hx h]
    change (∑ y ∈ nbr G (layer G v 1) x, paths G v 1 y) = 1
    have hv' := ((mem_layer G).mp hv).1
    rw [sum_congr rfl (fun y hy => paths_one G hv' ((mem_nbr G).mp hy).1)]
    simpa only [sum_const,Nat.nsmul_eq_mul,mul_one] using
      (C.shallow G hv').2.2 1 (by decide) x h
  · rw [ite_eq_right h]
    exact Nat.eq_zero_of_not_pos (fun hp => h (branch_layer G hv hx hp))

private lemma Model208.direction_total (C : Model208 G) {u v : V} (hv : v ∈ layer G u 1) :
    (dirOuter G u v).card + (dirDouble G u v).card + dirLoss G u v +
      (if v ∈ sixDirs G u then 1 else 0) = 27 := by
  let S := layer G u 3
  let D := doubleThird G u
  let B := branch G u v 2
  let e : ℕ := if v ∈ sixDirs G u then 1 else 0
  have hu := adj_active G ((layer_one_adj G).mp hv)
  have hnext (x : V) (hx : x ∈ S) :
      (nbr G (layer G u 4) x).card + (nbr G S x).card + (if x ∈ D then 1 else 0) = 3 := by
    have hd := (nbr_degree_partition G hx).trans (C.regular x ((mem_layer G).mp hx).1)
    change (nbr G (layer G u 2) x).card + (nbr G S x).card + (nbr G (layer G u 4) x).card = 4 at hd
    by_cases hxD : x ∈ D
    · have hp : (nbr G (layer G u 2) x).card = 2 := (mem_filter.mp hxD).2
      simp only [hxD,ite_true]
      omega
    · have hp := C.third_unique G hx hxD
      simp only [hxD,ite_false]
      omega
  have hloss : dirLoss G u v = ∑ x ∈ S, (nbr G S x).card * B x := by
    change (∑ x ∈ thirdDir G u v, (nbr G S x).card) = _
    rw [show thirdDir G u v = S.filter (fun x => 0 < B x) from rfl,sum_filter]
    apply sum_congr rfl
    intro x hx
    have hb : B x = if x ∈ thirdDir G u v then 1 else 0 := C.branch_two_indicator G hv hx
    by_cases h : x ∈ thirdDir G u v <;> simp [h,hb]
  have hE : (∑ x ∈ S, (if x ∈ D then 1 else 0) * B x) = e := by
    simp only [ite_mul,one_mul,zero_mul]
    have he := sum_ite_of_subset S D (filter_subset _ _) B
    rw [he]
    change (∑ x ∈ doubleThird G u, B x) = e
    by_cases h : u ∈ sixRoots G
    · rw [C.double_singleton G h,sum_singleton]
      rw [show B (opposite G u) = _ from C.branch_two_indicator G hv (mem_filter.mp (opposite_mem G h)).1]
      unfold e
      simp only [sixDirs_iff G h hv]
    · have hD := card_eq_zero.mp (double_eq_zero_of_not_six G h)
      simp [hD,e,sixDirs_empty_of_not_six G h]
  have htot : (∑ x ∈ layer G u 4, branch G u v 3 x) + dirLoss G u v + e = 27 := by
    rw [sum_branch_succ G,hloss,← hE,← sum_add_distrib,← sum_add_distrib]
    calc
      _ = ∑ x ∈ S, 3*B x := sum_congr rfl (fun x hx => by rw [← Nat.add_mul,← Nat.add_mul,hnext x hx])
      _ = _ := by
        rw [← mul_sum]
        change 3*(∑ x ∈ layer G u 3, branch G u v 2 x) = 27
        rw [branch_total_shallow G C.close C.regular (by have := C.size; omega) hv]
  have h₁ : (layer G u 4).filter (fun x => v ∈ directions G u x) = dirOuter G u v := by
    ext x
    simp only [dirOuter,mem_filter]
    exact ⟨fun ⟨hx,hv⟩ => ⟨layer4_outer G hx,hv⟩,
      fun ⟨_,hv⟩ => ⟨((mem_directions_iff G).mp hv).2.1,hv⟩⟩
  have h₂ : (layer G u 4).filter (fun x => x ∈ doubleThird G v) = dirDouble G u v := by
    ext x
    simp [dirDouble,and_comm]
  rw [sum_congr rfl (fun x hx => C.branch_three G hv hx),sum_add_distrib,
      ← sum_filter, ← sum_filter,h₁,h₂] at htot
  simpa only [sum_const,Nat.nsmul_eq_mul,mul_one] using htot

private lemma Model208.dirDouble_card_of_not_six (C : Model208 G) {u v : V}
    (hu : u ∉ sixRoots G) (hv : v ∈ layer G u 1) :
    (dirDouble G u v).card = if v ∈ sixRoots G then 1 else 0 := by
  rw [C.dirDouble_eq G hv]
  by_cases h : v ∈ sixRoots G
  · have h' : u ∉ sixDirs G v := fun hm => hu (C.sixDirs_six G h hm)
    simp [h,h']
  · simp [h]

private lemma Model208.dirDouble_zero_of_loss (C : Model208 G) {u v : V}
    (hv : v ∈ layer G u 1) (h : 0 < dirLoss G u v) :
    (dirDouble G u v).card = 0 := by
  have huv := (layer_one_adj G).mp hv
  have hb := C.dirLoss_symm G (C.seven_unique G) huv
  have hp := C.dirLoss_le G ((layer_one_adj G).mpr huv.symm)
  have hn := C.not_six_of_seven G (show 0 < within G v 3 by omega)
  rw [C.dirDouble_eq G hv]
  simp [hn]

private lemma dup_mem_iff {u v x : V} (hv : v ∈ layer G u 1) :
    v ∈ dupDirs G u x ↔ x ∈ dirDouble G u v := by
  simp [dupDirs,dirDouble,hv,and_comm]

private lemma dup_subset_directions {u x : V} : dupDirs G u x ⊆ directions G u x := by
  intro v hv
  obtain ⟨hv,hx,hd⟩ := mem_filter.mp hv
  exact (mem_directions_iff G).mpr ⟨hv,hx,(mem_filter.mp hd).1⟩

private lemma Model208.directions_nonempty (C : Model208 G) {u x : V}
    (hu : u ∈ active G) (hx : x ∈ outer G u) : (directions G u x).Nonempty := by
  apply card_pos.mp
  have hp := C.outer_pos G hu hx
  have hw := outerPaths_parent G hx
  change aCount G u x ≤ outerPaths G u x at hw
  have he := C.paths_eq_directions_add G (x := x) hu
  have hd := card_le_card (dup_subset_directions G (u := u) (x := x))
  omega

private lemma Model208.dup_eq_zero_of_not_six (C : Model208 G) {u x : V}
    (h : x ∉ sixRoots G) : (dupDirs G u x).card = 0 := by
  by_cases hx : x ∈ layer G u 4
  · rw [C.dup_rev G hx,card_eq_zero.mp (double_eq_zero_of_not_six G h)]
    simp [nbr]
  · simp [dupDirs,hx]

private lemma sum_dup_dirs (u : V) :
    (∑ x ∈ outer G u, (dupDirs G u x).card) =
      ∑ v ∈ layer G u 1, (dirDouble G u v).card := by
  let L := layer G u 1
  let U := outer G u
  have h (v : V) (hv : v ∈ L) : U.filter (fun x => v ∈ dupDirs G u x) = dirDouble G u v := by
    ext x
    rw [mem_filter,dup_mem_iff G hv]
    exact ⟨And.right,fun hx => ⟨layer4_outer G (mem_filter.mp hx).2,hx⟩⟩
  calc
    _ = ∑ x ∈ U, ∑ v ∈ L, if v ∈ dupDirs G u x then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      rw [sum_ite_of_subset L (dupDirs G u x) (filter_subset _ _)]
      simp
    _ = ∑ v ∈ L, ∑ x ∈ U, if v ∈ dupDirs G u x then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro v hv
      rw [← sum_filter,h v hv]
      simp

private lemma Model208.nonSix_parent_budget (C : Model208 G) {u : V} (hu : u ∈ active G)
    (hD : (doubleThird G u).card = 0) :
    let n := fun i => (byParents G u (outer G u) i).card
    n 3 + 2*n 4 + within G u 3 = 6 + n 1 ∧
    2*(n 1+n 3+4*n 4) + 2*(∑ x ∈ outer G u, (dupDirs G u x).card*bCount G u x) +
      (∑ v ∈ layer G u 1, dirOverlap G u v) + 4*within G u 3 = 24 := by
  dsimp only
  let U := outer G u
  let n := fun i => (byParents G u U i).card
  obtain ⟨hU,hA,_⟩ := C.outer_stats G hu
  change U.card = 51 + (doubleThird G u).card at hU
  change (∑ x ∈ U, aCount G u x) + 4*(doubleThird G u).card + within G u 3 = 108 at hA
  obtain ⟨hp,hd,_⟩ := parent_counting G C.regular (fun _ => C.outer_pos G hu)
    (Subset.rfl : U ⊆ U)
  change (∑ x ∈ U, aCount G u x) + n 1 = 2*U.card + n 3 + 2*n 4 at hp
  change (∑ x ∈ U, sqDef G u x) = n 1+n 3+4*n 4 at hd
  have he := C.refined_defect G hu
  dsimp only at he
  have hx (x : V) (hx : x ∈ U) : (nbr G (doubleThird G u) x).card*bCount G u x = 0 := by
    rw [card_eq_zero.mp hD]
    simp [nbr]
  have hd' (x : V) (_hx : x ∈ U) : (outerPaths G u x - (directions G u x).card)*bCount G u x =
      (dupDirs G u x).card*bCount G u x := by
    rw [C.paths_eq_directions_add G hu,Nat.add_sub_cancel_left]
  rw [sum_eq_zero hx,sum_congr (s₁ := U) rfl hd',hd,hD] at he
  change n 3 + 2*n 4 + within G u 3 = 6+n 1 ∧
    2*(n 1+n 3+4*n 4) + 2*(∑ x ∈ U, (dupDirs G u x).card*bCount G u x) +
      (∑ v ∈ layer G u 1, dirOverlap G u v) + 4*within G u 3 = 24
  exact ⟨by omega,by omega⟩

private lemma Model208.nonSix_direction_eq (C : Model208 G) {u v : V} (hv : v ∈ layer G u 1)
    (hs : u ∉ sixRoots G) :
    let n := fun i => (byParents G u (dirOuter G u v) i).card
    dirOverlap G u v + within G u 3 + 4*dirLoss G u v + 4*(dirDouble G u v).card +
      2*n 3 + 4*n 4 = 12 + 2*n 1 := by
  let T := dirOuter G u v
  let n := fun i => (byParents G u T i).card
  have hu := adj_active G ((layer_one_adj G).mp hv)
  have ht := C.direction_total G hv
  rw [sixDirs_empty_of_not_six G hs] at ht
  simp only [notMem_empty,ite_false,add_zero] at ht
  have hw := dir_weight G C.close hv
  have hB := (C.outer_stats G hu).2.2
  change (∑ x ∈ outer G u, bCount G u x) =
    96+8*(doubleThird G u).card+within G u 3 at hB
  rw [double_eq_zero_of_not_six G hs] at hB
  rw [hB] at hw
  obtain ⟨_,_,hn⟩ := parent_counting G C.regular (fun _ => C.outer_pos G hu)
    (filter_subset _ _ : T ⊆ outer G u)
  change (∑ x ∈ T, bCount G u x) + n 3 + 2*n 4 = 2*T.card + n 1 at hn
  change 2*(∑ x ∈ T, bCount G u x) = _ at hw
  change T.card+(dirDouble G u v).card+dirLoss G u v = 27 at ht
  change dirOverlap G u v + within G u 3 + 4*dirLoss G u v + 4*(dirDouble G u v).card +
    2*n 3 + 4*n 4 = 12+2*n 1
  omega

private lemma Model208.nonSix_parent_dir_sum (C : Model208 G) {u : V} (hu : u ∈ active G)
    (hn : u ∉ sixRoots G) (i : ℕ) :
    (∑ v ∈ layer G u 1, (byParents G u (dirOuter G u v) i).card) +
      (∑ x ∈ byParents G u (outer G u) i, (dupDirs G u x).card) =
      (byParents G u (outer G u) i).card * i := by
  rw [direction_parent_sum G,← sum_add_distrib]
  calc
    _ = ∑ _x ∈ byParents G u (outer G u) i, i := sum_congr rfl (fun x hx => by
      obtain ⟨hx,hi⟩ := mem_filter.mp hx
      rw [← C.paths_eq_directions_add G hu,C.outer_no_double G hu (double_eq_zero_of_not_six G hn) hx,hi])
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul]

/-! ### Positive seven-cycle counts in the presence of six-cycles -/

private abbrev parentNumber (u : V) (i : ℕ) := (byParents G u (outer G u) i).card

private abbrev parentInDir (u v : V) (i : ℕ) := (byParents G u (dirOuter G u v) i).card

private abbrev dupWeight (u : V) := ∑ x ∈ outer G u, (dupDirs G u x).card * bCount G u x

private abbrev overlapWeight (u : V) := ∑ v ∈ layer G u 1, dirOverlap G u v

private lemma Model208.no_dup_of_zero_weight (C : Model208 G) {u x : V}
    (hd : dupWeight G u = 0) (hx : x ∈ outer G u) (ha : aCount G u x ≠ 4) :
    (dupDirs G u x).card = 0 := by
  have hb := outer_ab G C.regular hx
  exact (Nat.mul_eq_zero.mp (sum_eq_zero_iff.mp hd x hx)).resolve_right (by omega)

private lemma Model208.nonSix_dir_le_parent (C : Model208 G) {u x : V} (hu : u ∈ active G)
    (hn : u ∉ sixRoots G) (hx : x ∈ outer G u) :
    (directions G u x).card ≤ aCount G u x := by
  have h := directions_le G (x := x) hu
  rw [C.outer_no_double G hu (double_eq_zero_of_not_six G hn) hx] at h
  exact h

private lemma disjoint_of_zero_overlap {u x y : V} (hz : overlapWeight G u = 0)
    (hx : x ∈ outer G u) (hy : y ∈ outer G u) (hxy : G.Adj x y) :
    Disjoint (directions G u x) (directions G u y) := by
  apply Finset.disjoint_left.mpr
  intro w hwx hwy
  have hw := (mem_filter.mp hwx).1
  have ht := sum_eq_zero_iff.mp hz w hw
  have hxt : x ∈ dirOuter G u w := mem_filter.mpr ⟨hx,hwx⟩
  have hyt : y ∈ dirOuter G u w := mem_filter.mpr ⟨hy,hwy⟩
  have he : (nbr G (dirOuter G u w) x).card = 0 := sum_eq_zero_iff.mp ht x hxt
  exact notMem_empty y (card_eq_zero.mp he ▸ (mem_nbr G).mpr ⟨hyt,hxy⟩)

private lemma Model208.nonSix_zero_overlap_dir_eq (C : Model208 G) {u v : V}
    (hv : v ∈ layer G u 1) (hn : u ∉ sixRoots G) (hf : parentNumber G u 4 = 0)
    (hd : dupWeight G u = 0) (hz : overlapWeight G u = 0) :
    8*parentInDir G u v 1 + within G u 3 = 2*parentNumber G u 1 + 4*dirLoss G u v := by
  have hu := adj_active G ((layer_one_adj G).mp hv)
  have h₄ (x : V) (hx : x ∈ outer G u) : aCount G u x ≠ 4 := fun h =>
    notMem_empty x (card_eq_zero.mp hf ▸ mem_filter.mpr ⟨hx,h⟩)
  have hdu (x : V) (hx : x ∈ outer G u) : (dupDirs G u x).card = 0 :=
    C.no_dup_of_zero_weight G hd hx (h₄ x hx)
  have ha (x : V) (hx : x ∈ outer G u) : (directions G u x).card = aCount G u x := by
    have h := C.paths_eq_directions_add G (x := x) hu
    rw [C.outer_no_double G hu (double_eq_zero_of_not_six G hn) hx,hdu x hx,add_zero] at h
    exact h.symm
  have ho : dirOverlap G u v = 0 := sum_eq_zero_iff.mp hz v hv
  have hS : (dirDouble G u v).card = 0 := by
    have h := sum_dup_dirs G u
    rw [sum_eq_zero hdu] at h
    exact sum_eq_zero_iff.mp h.symm v hv
  have hp := C.nonSix_direction_eq G hv hn
  change dirOverlap G u v + within G u 3 + 4*dirLoss G u v + 4*(dirDouble G u v).card +
    2*parentInDir G u v 3 + 4*parentInDir G u v 4 = 12 + 2*parentInDir G u v 1 at hp
  have hfv : parentInDir G u v 4 ≤ parentNumber G u 4 := parent_dir_le G 4
  have he := C.one_three_count G hu hv ha (fun hx hy hxy => disjoint_of_zero_overlap G hz hx hy hxy)
  change 3*parentInDir G u v 1 + parentInDir G u v 3 = parentNumber G u 3 at he
  have hB := (C.nonSix_parent_budget G hu (double_eq_zero_of_not_six G hn)).1
  change parentNumber G u 3 + 2*parentNumber G u 4 + within G u 3 = 6 + parentNumber G u 1 at hB
  omega

private lemma Model208.at_most_two_seven (C : Model208 G) {u : V} (hu : u ∈ active G) :
    within G u 3 ≤ 4 := by
  by_contra! h
  have hn := C.not_six_of_seven G (show 0 < within G u 3 by omega)
  obtain ⟨hA,hD⟩ := C.nonSix_parent_budget G hu (double_eq_zero_of_not_six G hn)
  change parentNumber G u 3 + 2*parentNumber G u 4 + within G u 3 = 6+parentNumber G u 1 at hA
  change 2*(parentNumber G u 1+parentNumber G u 3+4*parentNumber G u 4) +
    2*dupWeight G u + overlapWeight G u + 4*within G u 3 = 24 at hD
  have hpar : 2 ∣ within G u 3 := internalCount_even G (layer G u 3)
  have h₄ : parentNumber G u 4 = 0 := by omega
  have hd : dupWeight G u = 0 := by omega
  have hz : overlapWeight G u = 0 := by omega
  obtain ⟨v,hv⟩ := C.exists_dir G hu
  have he := C.nonSix_zero_overlap_dir_eq G hv hn h₄ hd hz
  omega

private lemma Model208.no_one_parent_of_seven (C : Model208 G) {u : V}
    (hu : u ∈ active G) (hH : 0 < within G u 3) :
    parentNumber G u 1 = 0 := by
  let n := parentNumber G u
  have hn := C.not_six_of_seven G hH
  obtain ⟨hA,hD⟩ := C.nonSix_parent_budget G hu (double_eq_zero_of_not_six G hn)
  change n 3+2*n 4+within G u 3 = 6+n 1 at hA
  change 2*(n 1+n 3+4*n 4)+2*dupWeight G u+overlapWeight G u+4*within G u 3 = 24 at hD
  have hmax := C.at_most_two_seven G hu
  have hpar : 2 ∣ within G u 3 := internalCount_even G (layer G u 3)
  change n 1 = 0
  by_contra! h
  by_cases ht : within G u 3 = 4 ∨ n 1 = 2
  · have hf : n 4 = 0 := by omega
    have hd : dupWeight G u = 0 := by omega
    have ho : overlapWeight G u = 0 := by omega
    obtain ⟨v,hv⟩ := C.exists_dir G hu
    have he := C.nonSix_zero_overlap_dir_eq G hv hn hf hd ho
    change 8*parentInDir G u v 1+within G u 3 = 2*n 1+4*dirLoss G u v at he
    omega
  · have hW : within G u 3 = 2 := by omega
    have hr : n 1 = 1 := by omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < n 1 by omega)
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    obtain ⟨v,hvx⟩ := C.directions_nonempty G hu hx
    have hv := (mem_filter.mp hvx).1
    have hb := C.one_parent_neighbors G hu hvx hx ha (fun _ => C.nonSix_dir_le_parent G hu hn)
    change 3 + parentInDir G u v 3 ≤ n 3 at hb
    have hp₄ : parentInDir G u v 4 ≤ n 4 := parent_dir_le G 4
    have hr' : 0 < parentInDir G u v 1 :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hvx⟩,ha⟩⟩
    have he := C.nonSix_direction_eq G hv hn
    change dirOverlap G u v + within G u 3 + 4*dirLoss G u v + 4*(dirDouble G u v).card +
      2*parentInDir G u v 3 + 4*parentInDir G u v 4 = 12+2*parentInDir G u v 1 at he
    have hle := C.dirLoss_le G hv
    have huv := (layer_one_adj G).mp hv
    have hov := C.overlap_upper G (C.seven_unique G) huv
    have hm := C.at_most_two_seven G (adj_active G huv.symm)
    have hs := C.dirDouble_card_of_not_six G hn hv
    by_cases hvS : v ∈ sixRoots G
    · have hw0 := C.double_independent G ((mem_sixRoots G).mp hvS)
      simp only [hvS,ite_true] at hs
      omega
    · simp only [hvS,ite_false] at hs
      omega

private lemma Model208.parent_ge_two (C : Model208 G) {u x : V} (hu : u ∈ active G)
    (hH : 0 < within G u 3) (hx : x ∈ outer G u) : 2 ≤ aCount G u x := by
  have hp := C.outer_pos G hu hx
  by_contra! h
  have hm : x ∈ byParents G u (outer G u) 1 := mem_filter.mpr ⟨hx,by omega⟩
  have he := C.no_one_parent_of_seven G hu hH
  exact notMem_empty x (card_eq_zero.mp he ▸ hm)

private lemma outer_of_missing_direction {u v x : V} (hv : v ∈ layer G u 1)
    (hx : x ∈ outer G u) (hm : v ∉ directions G u x) : x ∈ outer G v :=
  (mem_outer G).mpr ⟨((mem_outer G).mp hx).1,by
    by_contra! h
    exact hm (direction_of_near G hv hx h)⟩

private lemma Model208.parent_sum_no_seven_edge (C : Model208 G) {u v x : V}
    (huv : G.Adj u v) (hb : dirLoss G u v = 0)
    (hxu : x ∈ layer G u 4) (hxv : x ∈ layer G v 4) :
    aCount G u x + aCount G v x = 4 := by
  have he := C.parent_sum_two_roots G huv hxu hxv
  have hz : (nbr G (layer G u 3) x ∩ nbr G (layer G v 3) x).card = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hp
    obtain ⟨z,hz⟩ := card_pos.mp hp
    obtain ⟨hzu,hzv⟩ := mem_inter.mp hz
    obtain ⟨c,h0,h1,h4⟩ := C.seven_of_common_third G huv ((mem_nbr G).mp hzu).1 ((mem_nbr G).mp hzv).1
    have h := C.cycle7_loss_pos G c
    rw [h0,h1,hb] at h
    omega
  omega

private lemma Model208.cycle_of_missing_direction (C : Model208 G) {u v x : V}
    (hv : v ∈ layer G u 1) (hp : 0 < within G v 3) (hx : x ∈ outer G u)
    (ha : aCount G u x = 3) (hm : v ∉ directions G u x) :
    ∃ c : Cycle7 G, c.1 0 = u ∧ c.1 1 = v ∧ G.Adj x (c.1 4) := by
  have huv := (layer_one_adj G).mp hv
  have hxv := outer_of_missing_direction G hv hx hm
  have hv' := adj_active G huv.symm
  have hav := C.parent_ge_two G hv' hp hxv
  have hxu₄ := outer_layer4_of_parent G hx (by omega)
  have hxv₄ := outer_layer4_of_parent G hxv (by omega)
  have he := C.parent_sum_two_roots G huv hxu₄ hxv₄
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (nbr G (layer G u 3) x ∩ nbr G (layer G v 3) x).card by omega)
  obtain ⟨hzu,hzv⟩ := mem_inter.mp hz
  obtain ⟨hzu,hxz⟩ := (mem_nbr G).mp hzu
  obtain ⟨hzv,_⟩ := (mem_nbr G).mp hzv
  obtain ⟨c,hc₀,hc₁,hc₄⟩ := C.seven_of_common_third G huv hzu hzv
  exact ⟨c,hc₀,hc₁,hc₄.symm ▸ hxz⟩

private lemma Model208.dirLoss_two_distinct (C : Model208 G) {u v w : V}
    (hv : v ∈ layer G u 1) (hw : w ∈ layer G u 1)
    (hbv : 2 ≤ dirLoss G u v) (hbw : 2 ≤ dirLoss G u w) : v = w := by
  by_contra hne
  have huv := (layer_one_adj G).mp hv
  have hu := adj_active G huv
  have hle := C.dirLoss_le G hv
  have hm := C.at_most_two_seven G hu
  have hW : within G u 3 = 4 := by omega
  have hH : 0 < within G u 3 := by omega
  have hn := C.not_six_of_seven G hH
  have hA := (C.nonSix_parent_budget G hu (double_eq_zero_of_not_six G hn)).1
  change parentNumber G u 3+2*parentNumber G u 4+within G u 3 = 6+parentNumber G u 1 at hA
  have hr := C.no_one_parent_of_seven G hu hH
  have hmiss (z : V) (hz : z ∈ layer G u 1) (hb : 2 ≤ dirLoss G u z) :
      parentInDir G u z 3 = 0 ∧ parentInDir G u z 4 = 0 := by
    have e := C.nonSix_direction_eq G hz hn
    change dirOverlap G u z + within G u 3+4*dirLoss G u z+4*(dirDouble G u z).card +
      2*parentInDir G u z 3+4*parentInDir G u z 4 = 12+2*parentInDir G u z 1 at e
    have hp : parentInDir G u z 1 ≤ parentNumber G u 1 := parent_dir_le G 1
    exact ⟨by omega,by omega⟩
  have hmiss' (z : V) (hz : z ∈ layer G u 1) (hb : 2 ≤ dirLoss G u z)
      (x : V) (hx : x ∈ outer G u) (ha : aCount G u x = 3 ∨ aCount G u x = 4) :
      z ∉ directions G u x := by
    intro hz'
    rcases ha with ha | ha
    · have h : x ∈ byParents G u (dirOuter G u z) 3 :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hz'⟩,ha⟩
      exact notMem_empty x (card_eq_zero.mp (hmiss z hz hb).1 ▸ h)
    · have h : x ∈ byParents G u (dirOuter G u z) 4 :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hz'⟩,ha⟩
      exact notMem_empty x (card_eq_zero.mp (hmiss z hz hb).2 ▸ h)
  have hf : parentNumber G u 4 = 0 := by
    by_contra! ht
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero ht)
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    have hsub : ({v,w} : Finset V) ⊆ layer G u 1 \ directions G u x := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_sdiff.mpr ⟨hv,hmiss' v hv hbv x hx (Or.inr ha)⟩,
        mem_sdiff.mpr ⟨hw,hmiss' w hw hbw x hx (Or.inr ha)⟩⟩
    have h := card_le_card hsub
    have hA : directions G u x ⊆ layer G u 1 := filter_subset _ _
    rw [card_pair hne,card_sdiff_of_subset hA,C.neighbor_card G hu] at h
    have hd := C.dup_le G (u := u) (x := x)
    have he := C.paths_eq_directions_add G (x := x) hu
    rw [C.outer_no_double G hu (double_eq_zero_of_not_six G hn) hx,ha] at he
    omega
  have ht : 0 < parentNumber G u 3 := by omega
  obtain ⟨x,hx⟩ := card_pos.mp ht
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  have hxv := hmiss' v hv hbv x hx (Or.inl ha)
  have hxw := hmiss' w hw hbw x hx (Or.inl ha)
  have hpv : 0 < within G v 3 := by
    have hb := C.dirLoss_symm G (C.seven_unique G) huv
    have he := C.dirLoss_le G ((layer_one_adj G).mpr huv.symm)
    omega
  obtain ⟨c,h0,h1,hxz⟩ := C.cycle_of_missing_direction G hv hpv hx ha hxv
  have hcv : c.1 6 = w := by
    by_contra hcw
    have hcv : c.1 6 ≠ v := fun he => c.2.1.ne (by decide : (6 : ZMod 7) ≠ 1) (he.trans h1.symm)
    have h6 := (C.cycle7_layers G c).2.2.2.2.2
    rw [h0] at h6
    have hp : 0 < dirLoss G u (c.1 6) := by
      have h := C.cycle7_loss_pos G (indexedCycleReindex G c (0,true))
      change 0 < dirLoss G (c.1 0) (c.1 6) at h
      rwa [h0] at h
    have hsub : ({c.1 6,v,w} : Finset V) ⊆ layer G u 1 := by
      rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
      exact ⟨h6,hv,hw⟩
    have hs := sum_le_sum_of_subset_of_nonneg hsub (f := dirLoss G u) (fun _ _ _ => Nat.zero_le _)
    rw [C.sum_dirLoss_of_unique G hu (C.seven_unique G u hH)] at hs
    have hnot : c.1 6 ∉ ({v,w} : Finset V) := by simp only [mem_insert,mem_singleton,not_or]; exact ⟨hcv,hcw⟩
    rw [sum_insert hnot,sum_insert (notMem_singleton.mpr hne),sum_singleton] at hs
    omega
  have hw5 : G.Adj w (c.1 5) := hcv ▸ (c.2.2 5).symm
  let p : G.Walk w x := Walk.cons hw5 (Walk.cons (c.2.2 4).symm hxz.symm.toWalk)
  have hdist : G.edist w x < 4 := lt_of_le_of_lt p.edist_le (by decide : ((3 : ℕ) : ℕ∞) < 4)
  exact hxw (direction_of_near G hw hx hdist)

private lemma Model208.wedge_unique (C : Model208 G) : SevenWedgeUnique G :=
  C.wedge_unique_of_dirLoss G (C.seven_unique G) (fun hv hw => C.dirLoss_two_distinct G hv hw)

private lemma Model208.overlap_transfer (C : Model208 G) {u v : V} (huv : G.Adj u v) :
    dirOverlap G u v + 2*dirLoss G u v = within G v 3 :=
  C.overlap_exact G (C.seven_unique G) (C.wedge_unique G) huv

private lemma Model208.cycle7_h_at (C : Model208 G) (c : Cycle7 G) (i : ZMod 7) :
    0 < within G (c.1 i) 3 := by
  simpa [indexedCycleReindex,indexedCycleIndex] using (C.cycle7_h_positive G (indexedCycleReindex G c (i,false)))

private lemma Model208.cycle7_not_six (C : Model208 G) (c : Cycle7 G) (i : ZMod 7) :
    c.1 i ∉ sixRoots G :=
  C.not_six_of_seven G (C.cycle7_h_at G c i)

private lemma Model208.nonSix_neighbor_seven_positive (C : Model208 G) {u v : V}
    (hv : v ∈ layer G u 1) (hW : within G u 3 = 2) (hn : v ∉ sixRoots G) :
    0 < within G v 3 := by
  have huv := (layer_one_adj G).mp hv
  have hu := adj_active G huv
  have hH : 0 < within G u 3 := by omega
  have hn' := C.not_six_of_seven G hH
  have hA := (C.nonSix_parent_budget G hu (double_eq_zero_of_not_six G hn')).1
  change parentNumber G u 3+2*parentNumber G u 4+within G u 3 = 6+parentNumber G u 1 at hA
  have hr := C.no_one_parent_of_seven G hu hH
  have h₁ : parentInDir G u v 1 ≤ parentNumber G u 1 := parent_dir_le G 1
  have h₃ : parentInDir G u v 3 ≤ parentNumber G u 3 := parent_dir_le G 3
  have h₄ : parentInDir G u v 4 ≤ parentNumber G u 4 := parent_dir_le G 4
  have he := C.nonSix_direction_eq G hv hn'
  change dirOverlap G u v + within G u 3 + 4*dirLoss G u v + 4*(dirDouble G u v).card +
    2*parentInDir G u v 3 + 4*parentInDir G u v 4 = 12+2*parentInDir G u v 1 at he
  have hs := C.dirDouble_card_of_not_six G hn' hv
  simp only [hn,ite_false] at hs
  have hb := C.overlap_transfer G huv
  omega

private lemma Model208.triple_directions_of_nonSix_loss_zero (C : Model208 G) {u v : V}
    (hv : v ∈ layer G u 1) (hW : within G u 3 = 2) (hn : v ∉ sixRoots G)
    (hL : dirLoss G u v = 0) :
    byParents G u (dirOuter G u v) 3 = byParents G u (outer G u) 3 := by
  ext x
  simp only [byParents,dirOuter,mem_filter]
  constructor
  · tauto
  · rintro ⟨hx,ha⟩
    refine ⟨⟨hx,?_⟩,ha⟩
    by_contra hmiss
    obtain ⟨c,hc₀,hc₁,_⟩ := C.cycle_of_missing_direction G hv
      (C.nonSix_neighbor_seven_positive G hv hW hn) hx ha hmiss
    have h := C.cycle7_loss_pos G c
    rw [hc₀,hc₁,hL] at h
    omega

private lemma Model208.overlap_cannot_miss_six (C : Model208 G) {u v w x y : V}
    (hW : 0 < within G u 3) (hw : w ∈ layer G u 1) (hs : w ∈ sixRoots G)
    (hx : x ∈ dirOuter G u v) (hy : y ∈ dirOuter G u v) (hxy : G.Adj x y)
    (ha : aCount G u x = 3) (hwx : w ∉ directions G u x) : False := by
  have huw := (layer_one_adj G).mp hw
  have hu := adj_active G huw
  have hwu := adj_active G huw.symm
  have hxu := (mem_filter.mp hx).1
  obtain ⟨hv,hx₄,hx₃⟩ := (mem_directions_iff G).mp (mem_filter.mp hx).2
  obtain ⟨_,hy₄,hy₃⟩ := (mem_directions_iff G).mp (mem_filter.mp hy).2
  have hn := C.not_six_of_seven G hW
  have hW₀ := C.double_independent G ((mem_sixRoots G).mp hs)
  have hb : dirLoss G u w = 0 := by have := C.overlap_transfer G huw; omega
  have hxw := outer_of_missing_direction G hw hxu hwx
  have hxw₄ : x ∈ layer G w 4 := C.outer_is_layer4 G hwu ▸ hxw
  have hwa : aCount G w x = 1 := by have := C.parent_sum_no_seven_edge G huw hb hx₄ hxw₄; omega
  obtain ⟨c,_,hc3,hc4⟩ := cycle7_of_third_edge G C.close C.regular
    (by have := C.size; omega) hx₃ hy₃ hxy
  have hHₓ : 0 < within G x 3 := hc3 ▸ C.cycle7_h_at G c 3
  have hHᵧ : 0 < within G y 3 := hc4 ▸ C.cycle7_h_at G c 4
  have hw₄ := layer_rev G hwu hxw₄
  have hxa := C.parent_ge_two G (adj_active G hxy) hHₓ (layer4_outer G hw₄)
  have hwrev := outerPaths_rev G hwu hxw₄
  rw [C.outer_no_double G (adj_active G hxy)
    (double_eq_zero_of_not_six G (C.not_six_of_seven G hHₓ)) (layer4_outer G hw₄)] at hwrev
  have hQ := C.outer_paths G hwu x hxw
  rw [C.double_singleton G hs] at hQ
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (nbr G ({opposite G w} : Finset V) x).card by omega)
  obtain ⟨hz,hxz⟩ := (mem_nbr G).mp hz
  have he : z = opposite G w := mem_singleton.mp hz
  subst z
  have hOut := (C.outside_six_distance G hs ((layer_one_adj G).mpr huw.symm)
    (fun h => hn (C.sixDirs_six G hs h))).2
  have hzne : opposite G w ≠ y := fun he => C.not_six_of_seven G hHᵧ (he ▸ C.opposite_six G hs)
  have hmem₁ : opposite G w ∈ nbr G (outer G u) x := (mem_nbr G).mpr ⟨layer4_outer G hOut,hxz⟩
  have hmem₂ : y ∈ nbr G (outer G u) x := (mem_nbr G).mpr ⟨layer4_outer G hy₄,hxy⟩
  have hle : (nbr G (outer G u) x).card ≤ 1 := by
    change bCount G u x ≤ 1
    have := outer_ab G C.regular hxu
    omega
  exact hzne (card_le_one_iff.mp hle hmem₁ hmem₂)

private lemma Model208.seven_direction_disjoint (C : Model208 G) {u v : V}
    (hv : v ∈ layer G u 1) (hW : within G u 3 = 2)
    (hL : 0 < dirLoss G u v) : dirOverlap G u v = 0 := by
  by_contra! ho
  have huv := (layer_one_adj G).mp hv
  have hu := adj_active G huv
  have hn := C.not_six_of_seven G (show 0 < within G u 3 by omega)
  obtain ⟨x,hx,y,hy,hxy,ha⟩ := C.overlap_at_three G hu (Nat.pos_of_ne_zero ho)
    (fun z hz => C.nonSix_dir_le_parent G hu hn hz)
  obtain ⟨_,hx₄,hx₃⟩ := (mem_directions_iff G).mp (mem_filter.mp hx).2
  obtain ⟨_,_,hy₃⟩ := (mem_directions_iff G).mp (mem_filter.mp hy).2
  have hsub : directions G u x ⊆ layer G u 1 := filter_subset _ _
  have hc := C.nonSix_dir_le_parent G hu hn (mem_filter.mp hx).1
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (layer G u 1 \ directions G u x).card by
    rw [card_sdiff_of_subset hsub,C.neighbor_card G hu]; omega)
  obtain ⟨hw,hmiss⟩ := mem_sdiff.mp hw
  have hwv : w ≠ v := fun h => hmiss (h.symm ▸ (mem_filter.mp hx).2)
  by_cases hs : w ∈ sixRoots G
  · exact C.overlap_cannot_miss_six G (by omega) hw hs hx hy hxy ha hmiss
  obtain ⟨c,hc₀,hc₁,hxz⟩ := C.cycle_of_missing_direction G hw
    (C.nonSix_neighbor_seven_positive G hw hW hs) (mem_filter.mp hx).1 ha hmiss
  have hW' : within G (c.1 0) 3 = 2 := hc₀.symm ▸ hW
  have hv' : v ∈ layer G (c.1 0) 1 := hc₀.symm ▸ hv
  have h := C.one_seven_dirs G (C.seven_unique G) c hW' hv'
  rw [hc₀,hc₁] at h
  have hcv : c.1 6 = v := by
    by_contra hn
    rw [ite_eq_right (by push Not; exact ⟨hwv.symm,Ne.symm hn⟩)] at h
    omega
  have h54 := (c.2.2 4).symm
  have hv5 : G.Adj v (c.1 5) := hcv ▸ (c.2.2 5).symm
  have hvz : v ≠ c.1 4 := hcv ▸ c.2.1.ne (by decide)
  have hc5 : c.1 5 ∈ layer G u 2 := hc₀ ▸ (C.cycle7_layers G c).2.2.2.2.1
  have h5x := layer_ne G (by decide : (2 : ℕ) ≠ 4) hc5 hx₄
  obtain ⟨h5,h4,_⟩ := C.three G hv5 h54 hxz.symm hvz h5x
  obtain ⟨d,hd₀,hd₃,_⟩ := cycle7_of_third_edge G C.close C.regular
    (by have := C.size; omega) hx₃ hy₃ hxy
  obtain ⟨hd1,hd2,hd3,_,_,_⟩ := C.cycle7_layers G d
  rw [hd₀] at hd1 hd2 hd3
  have hpos : 0 < within G v 3 := hd₀ ▸ C.cycle7_h_positive G d
  have hd₂ : d.1 2 = c.1 4 := parent_ident G (C.seven_unique G v hpos _ hd3)
    hd2 h4 (d.2.2 2).symm (hd₃.symm ▸ hxz)
  have hd₁ : d.1 1 = c.1 5 := parent_ident G ((C.shallow G (adj_active G hv5)).2.2 1 (by decide) _ hd2)
    hd1 h5 (d.2.2 1).symm (hd₂.symm ▸ h54.symm)
  have he := eq_seven_of_prefix G (C.wedge_unique G)
    (c := indexedCycleReindex G c (6,true)) (d := d)
    (hcv.trans hd₀.symm) hd₁.symm hd₂.symm
  have he3 := congrArg (fun e : Cycle7 G => e.1 3) he
  change c.1 3 = d.1 3 at he3
  have hc3 : c.1 3 = x := he3.trans hd₃
  have hc₃ : c.1 3 ∈ layer G u 3 := hc₀ ▸ (C.cycle7_layers G c).2.2.1
  exact layer_ne G (by decide : (3 : ℕ) ≠ 4) hc₃ hx₄ hc3

private lemma Model208.seven_parent_numbers (C : Model208 G) {u : V}
    (hu : u ∈ active G) (hW : 0 < within G u 3) :
    parentNumber G u 3 + 2*parentNumber G u 4 + within G u 3 = 6 ∧
    2*(parentNumber G u 3+4*parentNumber G u 4)+2*dupWeight G u+overlapWeight G u+
      4*within G u 3 = 24 := by
  obtain ⟨h₁,h₂⟩ := C.nonSix_parent_budget G hu (double_eq_zero_of_not_six G (C.not_six_of_seven G hW))
  change parentNumber G u 3+2*parentNumber G u 4+within G u 3 = 6+parentNumber G u 1 at h₁
  change 2*(parentNumber G u 1+parentNumber G u 3+4*parentNumber G u 4)+
    2*dupWeight G u+overlapWeight G u+4*within G u 3 = 24 at h₂
  rw [C.no_one_parent_of_seven G hu hW] at h₁ h₂
  exact ⟨by omega,by omega⟩

private lemma Model208.seven_direction_numbers (C : Model208 G) {u v : V}
    (hv : v ∈ layer G u 1) (hW : 0 < within G u 3) :
    dirOverlap G u v + within G u 3 + 4*dirLoss G u v + 4*(dirDouble G u v).card +
      2*parentInDir G u v 3 + 4*parentInDir G u v 4 = 12 := by
  have hu := adj_active G ((layer_one_adj G).mp hv)
  have hr := C.no_one_parent_of_seven G hu hW
  have hr' : parentInDir G u v 1 ≤ parentNumber G u 1 := parent_dir_le G 1
  have h := C.nonSix_direction_eq G hv (C.not_six_of_seven G hW)
  change dirOverlap G u v + within G u 3 + 4*dirLoss G u v + 4*(dirDouble G u v).card +
    2*parentInDir G u v 3 + 4*parentInDir G u v 4 = 12 + 2*parentInDir G u v 1 at h
  omega

private lemma Model208.two_seven_dir_counts (C : Model208 G) {u : V}
    (hu : u ∈ active G) (hW : within G u 3 = 4) :
    ((layer G u 1).filter (fun v => dirLoss G u v = 0)).card ≤ 1 ∧
      ∃ v ∈ layer G u 1, dirLoss G u v = 1 := by
  let L := layer G u 1
  let b := dirLoss G u
  let P := L.filter (fun v => 0 < b v)
  let T := L.filter (fun v => b v = 2)
  let Z := L.filter (fun v => b v = 0)
  have hS : (∑ v ∈ L, b v) = 4 :=
    (C.sum_dirLoss_of_unique G hu (C.seven_unique G u (by omega))).trans hW
  have hl (v : V) (hv : v ∈ L) : b v ≤ 2 := by
    have := C.dirLoss_le G hv
    change 2*b v ≤ within G u 3 at this
    omega
  have hT : T.card ≤ 1 := card_le_one.mpr (fun v hv w hw =>
    C.dirLoss_two_distinct G (mem_filter.mp hv).1 (mem_filter.mp hw).1
      ((mem_filter.mp hv).2.ge) ((mem_filter.mp hw).2.ge))
  have hCount : (∑ v ∈ L, b v) = P.card + T.card := by
    have he (v : V) (hv : v ∈ L) :
        b v = (if 0 < b v then 1 else 0) + (if b v = 2 then 1 else 0) := by
      have := hl v hv
      split_ifs <;> omega
    rw [sum_congr rfl he,sum_add_distrib,← sum_filter,← sum_filter]
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one]
    rfl
  have hPart : P.card+Z.card = 4 := by
    have h := card_filter_add_card_filter_not (s := L) (p := fun v => 0 < b v)
    simp only [not_lt,Nat.le_zero] at h
    rw [show L.card = 4 from C.neighbor_card G hu] at h
    exact h
  change Z.card ≤ 1 ∧ ∃ v ∈ L, b v = 1
  refine ⟨by omega,?_⟩
  by_contra! hn
  have hPT : P ⊆ T := by
    intro v hv
    obtain ⟨hv,hp⟩ := mem_filter.mp hv
    have hm := hl v hv
    have hne := hn v hv
    exact mem_filter.mpr ⟨hv,by omega⟩
  have := card_le_card hPT
  omega

private lemma Model208.no_two_seven (C : Model208 G) {u : V} (hu : u ∈ active G) :
    within G u 3 ≠ 4 := by
  intro hW
  have hpos : 0 < within G u 3 := by omega
  obtain ⟨hA,hD⟩ := C.seven_parent_numbers G hu hpos
  obtain ⟨hzeros,v,hv,hb₁⟩ := C.two_seven_dir_counts G hu hW
  let L := layer G u 1
  let b := dirLoss G u
  let t := fun v => parentInDir G u v 3
  let s := fun v => (dirDouble G u v).card
  have hv₄ (v : V) (hv : v ∈ L) (hb : 0 < b v) : within G v 3 = 4 := by
    have huv := (layer_one_adj G).mp hv
    have hv' := adj_active G huv.symm
    have hb' := C.dirLoss_symm G (C.seven_unique G) huv
    change b v = dirLoss G v u at hb'
    have hL' := C.dirLoss_le G ((layer_one_adj G).mpr huv.symm)
    have hM := C.at_most_two_seven G hv'
    have hpar : 2 ∣ within G v 3 := internalCount_even G (layer G v 3)
    by_contra! hne
    have hW' : within G v 3 = 2 := by omega
    have ho := C.seven_direction_disjoint G ((layer_one_adj G).mpr huv.symm) hW' (by omega)
    have ht := C.overlap_transfer G huv.symm
    omega
  by_cases hf : parentNumber G u 4 = 0
  · have ht : parentNumber G u 3 = 2 := by omega
    have he (w : V) (hw : w ∈ L) : t w + b w = 2 := by
      have huw := (layer_one_adj G).mp hw
      have h := C.overlap_transfer G huw
      change dirOverlap G u w + 2*b w = within G w 3 at h
      have hm := C.at_most_two_seven G (adj_active G huw.symm)
      have hd := C.seven_direction_numbers G hw hpos
      change dirOverlap G u w + within G u 3 + 4*b w + 4*s w +
        2*t w + 4*parentInDir G u w 4 = 12 at hd
      have ht' : t w ≤ parentNumber G u 3 := parent_dir_le G 3
      have hf' : parentInDir G u w 4 ≤ parentNumber G u 4 := parent_dir_le G 4
      by_cases hb : 0 < b w
      · have := hv₄ w hw hb
        have hs : s w = 0 := C.dirDouble_zero_of_loss G hw hb
        omega
      · have hs := C.dirDouble_card_of_not_six G (C.not_six_of_seven G hpos) hw
        change s w = _ at hs
        by_cases hws : w ∈ sixRoots G
        · have hzero := C.double_independent G ((mem_sixRoots G).mp hws)
          simp only [hws,ite_true] at hs
          omega
        · simp only [hws,ite_false] at hs
          omega
    have hs := sum_congr (s₁ := L) rfl he
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,C.neighbor_card G hu] at hs
    have hb : (∑ v ∈ L, b v) = within G u 3 :=
      C.sum_dirLoss_of_unique G hu (C.seven_unique G u hpos)
    have hts := C.nonSix_parent_dir_sum G hu (C.not_six_of_seven G hpos) 3
    change (∑ v ∈ L, t v) + (∑ x ∈ byParents G u (outer G u) 3, (dupDirs G u x).card) =
      parentNumber G u 3*3 at hts
    have hdu := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _ : byParents G u (outer G u) 3 ⊆ outer G u)
      (f := fun x => (dupDirs G u x).card) (fun _ _ _ => Nat.zero_le _)
    rw [sum_dup_dirs G u] at hdu
    change (∑ x ∈ byParents G u (outer G u) 3, (dupDirs G u x).card) ≤ ∑ v ∈ L, s v at hdu
    change (∑ v ∈ L, t v)+(∑ v ∈ L, b v) = 4*2 at hs
    have hsu : (∑ w ∈ L, s w) ≤ (L.filter (fun w => b w = 0)).card := by
      calc
        _ ≤ ∑ w ∈ L, if b w = 0 then 1 else 0 := sum_le_sum (fun w hw => by
          by_cases hh : b w = 0
          · simpa only [hh,ite_true] using C.dirDouble_le G hw
          · have hz : s w = 0 := C.dirDouble_zero_of_loss G hw (Nat.pos_of_ne_zero hh)
            simp [hh,hz])
        _ = _ := by rw [← sum_filter]; simp
    change (L.filter (fun w => b w = 0)).card ≤ 1 at hzeros
    omega
  · have hov : overlapWeight G u = 0 := by omega
    have hO := sum_eq_zero_iff.mp hov v hv
    have h := C.overlap_transfer G ((layer_one_adj G).mp hv)
    have hW' := hv₄ v hv (by change 0 < dirLoss G u v; omega)
    omega

private lemma Model208.seven_count_cases (C : Model208 G) {u : V} (hu : u ∈ active G) :
    within G u 3 = 0 ∨ within G u 3 = 2 := by
  have h := C.at_most_two_seven G hu
  have hn := C.no_two_seven G hu
  have hpar : 2 ∣ within G u 3 := internalCount_even G (layer G u 3)
  omega

private lemma Model208.dup_card_one (C : Model208 G) {u v x : V}
    (hv : v ∈ layer G u 1) (hx : x ∈ dirDouble G u v) : (dupDirs G u x).card = 1 := by
  have h := C.dup_le G (u := u) (x := x)
  have hh := card_pos.mpr ⟨v,(dup_mem_iff G hv).mpr hx⟩
  omega

private lemma Model208.dup_two_parent_neighbors (C : Model208 G) {u v x : V}
    (hv : v ∈ layer G u 1) (hn : u ∉ sixRoots G) (hx : x ∈ dirDouble G u v)
    (ha : aCount G u x = 2) : 2 + parentInDir G u v 3 ≤ parentNumber G u 3 := by
  have hu := adj_active G ((layer_one_adj G).mp hv)
  have hxo := layer4_outer G (mem_filter.mp hx).2
  have hdup := C.dup_card_one G hv hx
  have hdir := C.paths_eq_directions_add G (x := x) hu
  rw [C.outer_no_double G hu (double_eq_zero_of_not_six G hn) hxo,ha,hdup] at hdir
  have hvx : v ∈ directions G u x := dup_subset_directions G ((dup_mem_iff G hv).mpr hx)
  have hA : directions G u x = {v} := by
    symm
    refine eq_of_subset_of_card_le (singleton_subset_iff.mpr hvx) ?_
    rw [card_singleton]
    omega
  have h := C.single_direction_neighbors G hu hxo hA (fun _ => C.nonSix_dir_le_parent G hu hn)
  have hab := outer_ab G C.regular hxo
  change bCount G u x + parentInDir G u v 3 ≤ parentNumber G u 3 at h
  omega

private lemma Model208.seven_type (C : Model208 G) {u : V} (hu : u ∈ active G)
    (hW : within G u 3 = 2) : parentNumber G u 3 = 2 ∧ parentNumber G u 4 = 1 := by
  let L := layer G u 1
  let U := outer G u
  let b := dirLoss G u
  let s := fun v => (dirDouble G u v).card
  let t := fun v => parentInDir G u v 3
  have hpos : 0 < within G u 3 := by omega
  have hn := C.not_six_of_seven G hpos
  obtain ⟨hA,_⟩ := C.seven_parent_numbers G hu hpos
  have hB : (∑ v ∈ L, b v) = 2 :=
    (C.sum_dirLoss_of_unique G hu (C.seven_unique G u hpos)).trans hW
  have hdir (v : V) (hv : v ∈ L) :
      dirOverlap G u v + 4*b v + 4*s v + 2*t v + 4*parentInDir G u v 4 = 10 := by
    have h := C.seven_direction_numbers G hv hpos
    change dirOverlap G u v + within G u 3 + 4*b v + 4*s v +
      2*t v + 4*parentInDir G u v 4 = 12 at h
    omega
  have hposB : ∃ v ∈ L, 0 < b v := by
    by_contra! h
    have hs := sum_eq_zero (s := L) (fun v hv => Nat.eq_zero_of_le_zero (h v hv))
    omega
  have hf₂ : parentNumber G u 4 ≠ 2 := by
    intro hf
    obtain ⟨v,hv,hbv⟩ := hposB
    have hb := C.dirLoss_le G hv
    change 2*b v ≤ within G u 3 at hb
    have hs : s v = 0 := C.dirDouble_zero_of_loss G hv hbv
    have hO := C.seven_direction_disjoint G hv hW hbv
    have ht : t v ≤ parentNumber G u 3 := parent_dir_le G 3
    have h := hdir v hv
    omega
  have hf₀ : parentNumber G u 4 ≠ 0 := by
    intro hf
    have ht : parentNumber G u 3 = 4 := by omega
    have huv' (v : V) (hv : v ∈ L) : t v + b v + s v = 4 := by
      have h := hdir v hv
      have hb := C.dirLoss_le G hv
      change 2*b v ≤ within G u 3 at hb
      have hf' : parentInDir G u v 4 ≤ parentNumber G u 4 := parent_dir_le G 4
      by_cases hbv : 0 < b v
      · have hs : s v = 0 := C.dirDouble_zero_of_loss G hv hbv
        have hO := C.seven_direction_disjoint G hv hW hbv
        omega
      · have hs := C.dirDouble_card_of_not_six G hn hv
        change s v = _ at hs
        by_cases hs' : v ∈ sixRoots G
        · have hW' := C.double_independent G ((mem_sixRoots G).mp hs')
          have hOv := C.overlap_transfer G ((layer_one_adj G).mp hv)
          change dirOverlap G u v + 2*b v = within G v 3 at hOv
          simp only [hs',ite_true] at hs
          omega
        · have h₀ : dirLoss G u v = 0 := by change b v = 0; omega
          have he := C.triple_directions_of_nonSix_loss_zero G hv hW hs' h₀
          have he' : t v = parentNumber G u 3 := congrArg card he
          simp only [hs',ite_false] at hs
          omega
    have hD (x : V) (hx : x ∈ U) (hd : 0 < (dupDirs G u x).card) :
        aCount G u x = 3 := by
      obtain ⟨v,hv⟩ := card_pos.mp hd
      have hv' := (mem_filter.mp hv).1
      have hxD := (dup_mem_iff G hv').mp hv
      have hs : 0 < s v := card_pos.mpr ⟨x,hxD⟩
      have hs' : s v ≤ 1 := C.dirDouble_le G hv'
      have ht' := huv' v hv'
      have hb : b v = 0 := by
        by_contra h
        exact (Nat.ne_of_gt hs) (C.dirDouble_zero_of_loss G hv' (Nat.pos_of_ne_zero h))
      have ha₂ := C.parent_ge_two G hu hpos hx
      have ha₄ := outer_ab G C.regular hx
      have hn₂ : aCount G u x ≠ 2 := by
        intro he
        have h := C.dup_two_parent_neighbors G hv' hn hxD he
        change 2+t v ≤ parentNumber G u 3 at h
        omega
      have hn₄ : aCount G u x ≠ 4 := fun h => notMem_empty x
        (card_eq_zero.mp hf ▸ mem_filter.mpr ⟨hx,h⟩)
      omega
    have hEq : (∑ x ∈ U, (dupDirs G u x).card) =
        ∑ x ∈ byParents G u U 3, (dupDirs G u x).card := by
      rw [byParents,sum_filter]
      apply sum_congr rfl
      intro x hx
      by_cases h : aCount G u x = 3
      · simp [h]
      · have hzero : (dupDirs G u x).card = 0 := Nat.eq_zero_of_not_pos (fun hd => h (hD x hx hd))
        simp [h,hzero]
    have hts := C.nonSix_parent_dir_sum G hu hn 3
    change (∑ v ∈ L, t v)+(∑ x ∈ byParents G u U 3, (dupDirs G u x).card) =
      parentNumber G u 3*3 at hts
    rw [← hEq,sum_dup_dirs G u] at hts
    change (∑ v ∈ L, t v)+(∑ v ∈ L, s v) = _ at hts
    have hsum := sum_congr (s₁ := L) rfl huv'
    rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,C.neighbor_card G hu] at hsum
    omega
  exact ⟨by omega,by omega⟩

private lemma Model208.seven_direction_profile (C : Model208 G) {u v : V}
    (hv : v ∈ layer G u 1) (hW : within G u 3 = 2) :
    parentInDir G u v 4 = 1 ∧
    parentInDir G u v 3 + dirLoss G u v + (dirDouble G u v).card = 2 := by
  have hpos : 0 < within G u 3 := by omega
  have hn := C.not_six_of_seven G hpos
  have huv := (layer_one_adj G).mp hv
  have hu := adj_active G huv
  obtain ⟨ht,hf⟩ := C.seven_type G hu hW
  have hle₃ : parentInDir G u v 3 ≤ parentNumber G u 3 := parent_dir_le G 3
  have hle₄ : parentInDir G u v 4 ≤ parentNumber G u 4 := parent_dir_le G 4
  have h := C.seven_direction_numbers G hv hpos
  have hb := C.dirLoss_le G hv
  have hs := C.dirDouble_card_of_not_six G hn hv
  by_cases hb' : 0 < dirLoss G u v
  · have hs' := C.dirDouble_zero_of_loss G hv hb'
    have ho := C.seven_direction_disjoint G hv hW hb'
    exact ⟨by omega,by omega⟩
  · have hO := C.overlap_transfer G huv
    by_cases hs' : v ∈ sixRoots G
    · have hzero := C.double_independent G ((mem_sixRoots G).mp hs')
      simp only [hs',ite_true] at hs
      exact ⟨by omega,by omega⟩
    · simp only [hs',ite_false] at hs
      have hmax := C.seven_count_cases G (adj_active G huv.symm)
      exact ⟨by omega,by omega⟩

private lemma Model208.seven_dup_vertex (C : Model208 G) {u v x : V}
    (hv : v ∈ layer G u 1) (hW : within G u 3 = 2) (hx : x ∈ dirDouble G u v) :
    aCount G u x = 3 ∧ outerPaths G u x = 3 ∧ (directions G u x).card = 2 := by
  have hpos : 0 < within G u 3 := by omega
  have hn := C.not_six_of_seven G hpos
  have hu := adj_active G ((layer_one_adj G).mp hv)
  have hxo := layer4_outer G (mem_filter.mp hx).2
  obtain ⟨ht,hf⟩ := C.seven_type G hu hW
  have hN := C.seven_direction_profile G hv hW
  have hd : 0 < (dirDouble G u v).card := card_pos.mpr ⟨x,hx⟩
  have hDL := C.dirDouble_le G hv
  have hb : dirLoss G u v = 0 := by
    by_contra h
    have := C.dirDouble_zero_of_loss G hv (Nat.pos_of_ne_zero h)
    omega
  have h₂ := C.parent_ge_two G hu hpos hxo
  have ha : aCount G u x ≠ 2 := by
    intro h
    have := C.dup_two_parent_neighbors G hv hn hx h
    omega
  have ha₄ : aCount G u x ≠ 4 := by
    intro ha₄
    have hx₄ : x ∈ byParents G u (outer G u) 4 := mem_filter.mpr ⟨hxo,ha₄⟩
    have hs (w : V) (hw : w ∈ layer G u 1) : w ∈ directions G u x := by
      have hsub : byParents G u (dirOuter G u w) 4 ⊆ byParents G u (outer G u) 4 := by
        intro y hy
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩
      have he := eq_of_subset_of_card_le hsub (by
        change parentNumber G u 4 ≤ parentInDir G u w 4
        rw [(C.seven_direction_profile G hw hW).1,hf])
      have hy : x ∈ byParents G u (dirOuter G u w) 4 := he.symm ▸ hx₄
      exact (mem_filter.mp (mem_filter.mp hy).1).2
    have h₄ : 4 ≤ (directions G u x).card := (C.neighbor_card G hu).symm.le.trans (card_le_card hs)
    have hw := C.outer_no_double G hu (double_eq_zero_of_not_six G hn) hxo
    have hdup := C.dup_card_one G hv hx
    have he := C.paths_eq_directions_add G (x := x) hu
    omega
  have haMax := outer_ab G C.regular hxo
  have hw := C.outer_no_double G hu (double_eq_zero_of_not_six G hn) hxo
  have hdup := C.dup_card_one G hv hx
  have he := C.paths_eq_directions_add G (x := x) hu
  exact ⟨by omega,by omega,by omega⟩

/-! ### Edges from a seven-cycle to a six-cycle -/

private lemma Model208.exists_seven_at (C : Model208 G) {u : V} (h : 0 < within G u 3) :
    ∃ c : Cycle7 G, c.1 0 = u := by
  obtain ⟨x,hx,hd⟩ : ∃ x ∈ layer G u 3, 0 < (nbr G (layer G u 3) x).card := by
    by_contra! he
    have hz : within G u 3 = 0 :=
      sum_eq_zero (fun x hx => Nat.eq_zero_of_le_zero (he x hx))
    omega
  obtain ⟨y,hy⟩ := card_pos.mp hd
  obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
  obtain ⟨c,h₀,_⟩ := cycle7_of_third_edge G C.close C.regular (by have := C.size; omega) hx hy hxy
  exact ⟨c,h₀⟩

private lemma Model208.cycle7_same_root (C : Model208 G) {c d : Cycle7 G}
    (h0 : c.1 0 = d.1 0) (hH : within G (c.1 0) 3 = 2) :
    d = c ∨ d = indexedCycleReindex G c (0,true) := by
  let S := layer G (c.1 0) 3
  let E := adjPairs G S S
  obtain ⟨_,_,hc3,hc4,_,_⟩ := C.cycle7_layers G c
  obtain ⟨_,_,hd3,hd4,_,_⟩ := C.cycle7_layers G d
  rw [← h0] at hd3 hd4
  have hE : E.card = 2 := (adjPairs_card G S S).trans hH
  have hneq : (c.1 3,c.1 4) ≠ (c.1 4,c.1 3) :=
    fun h => (c.2.2 3).ne (congrArg Prod.fst h)
  have hEq : {(c.1 3,c.1 4),(c.1 4,c.1 3)} = E := by
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨(mem_adjPairs G).mpr ⟨hc3,hc4,c.2.2 3⟩,(mem_adjPairs G).mpr ⟨hc4,hc3,(c.2.2 3).symm⟩⟩
    · rw [hE,card_pair hneq]
  have hd : (d.1 3,d.1 4) ∈ E := (mem_adjPairs G).mpr ⟨hd3,hd4,d.2.2 3⟩
  rw [← hEq,mem_insert,mem_singleton] at hd
  rcases hd with hc | hr
  · exact Or.inl (C.cycle7_eq_of_opposite G (C.seven_unique G) h0.symm
      (congrArg Prod.fst hc) (congrArg Prod.snd hc))
  · exact Or.inr (C.cycle7_eq_of_opposite G (C.seven_unique G) h0.symm
      (congrArg Prod.fst hr) (congrArg Prod.snd hr))

private lemma layer1_sdiff_directions {u q : V}
    (hu : u ∈ active G) (hq : q ∈ layer G u 4) :
    nbr G (outer G q) u = layer G u 1 \ directions G u q := by
  have hu₄ := layer_rev G hu hq
  rw [directions_reverse G hq]
  ext x
  simp only [mem_nbr,mem_sdiff,layer_one_adj G]
  constructor
  · rintro ⟨hx,hux⟩
    exact ⟨hux,fun h => by
      have hl := ((mem_layer G).mp h.1).2
      have hd := ((mem_outer G).mp hx).2
      rw [hl] at hd
      exact (by decide : ¬ (4 : ℕ∞) ≤ 3) hd⟩
  · rintro ⟨hux,h⟩
    refine ⟨?_,hux⟩
    obtain ⟨i,hi,hil,hih⟩ := adj_layer_bounds G hu₄ hux
    have hne : i ≠ 3 := fun he => h ⟨he ▸ hi,hux⟩
    exact (mem_outer G).mpr ⟨adj_active G hux.symm,by
      rw [((mem_layer G).mp hi).2]
      exact ENat.natCast_le_natCast.mpr (by omega : 4 ≤ i)⟩

private lemma six_dirs_in_outer {q x : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ outer G q) (hqx : G.Adj (opposite G q) x) :
    sixDirs G q ⊆ directions G q x := by
  intro v hv
  have hv₁ := sixDirs_subset G q hv
  have hₒ := (mem_filter.mp (opposite_mem G hq)).1
  have hv₂ := ((mem_nbr G).mp hv).1
  have hv₂' := layer_rev G ((mem_layer G).mp hₒ).1 hv₂
  obtain ⟨p,hp⟩ := walk_of_layer G hv₂'
  have hd := (p.append hqx.toWalk).edist_le
  have hlen : (p.append hqx.toWalk).length = 3 := by simp [hp]
  rw [hlen] at hd
  exact direction_of_near G hv₁ hx (hd.trans_lt (by decide))

private structure TripleDirections (q x : V) where
  present : V
  absent : V
  present_outside : present ∈ layer G q 1 \ sixDirs G q
  absent_outside : absent ∈ layer G q 1 \ sixDirs G q
  different : present ≠ absent
  dirs : directions G q x = insert present (sixDirs G q)
  allDirs : layer G q 1 = insert absent (directions G q x)

private def Model208.tripleDirections (C : Model208 G) {q x : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ outer G q) (hqx : G.Adj (opposite G q) x)
    (hcard : (directions G q x).card = 3) : TripleDirections G q x := by
  classical
  have hs := six_dirs_in_outer G hq hx hqx
  have hI := C.sixDirs_card G hq
  have ha : directions G q x ⊆ layer G q 1 := filter_subset _ _
  have hL := C.neighbor_card G (mem_filter.mp hq).1
  have hB : ((directions G q x) \ sixDirs G q).Nonempty := card_pos.mp (by
    rw [card_sdiff_of_subset hs,hcard,hI]
    decide)
  have hC : (layer G q 1 \ directions G q x).Nonempty := card_pos.mp (by
    rw [card_sdiff_of_subset ha,hL,hcard]
    decide)
  let b := hB.choose
  let c := hC.choose
  have hb := mem_sdiff.mp hB.choose_spec
  have hc := mem_sdiff.mp hC.choose_spec
  have he : insert b (sixDirs G q) = directions G q x := by
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff]
      exact ⟨hb.1,hs⟩
    · rw [card_insert_of_notMem hb.2,hI,hcard]
  have he' : insert c (directions G q x) = layer G q 1 := by
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff]
      exact ⟨hc.1,ha⟩
    · rw [card_insert_of_notMem hc.2,hcard,hL]
  exact ⟨b,c,mem_sdiff.mpr ⟨ha hb.1,hb.2⟩,mem_sdiff.mpr ⟨hc.1,fun h => hc.2 (hs h)⟩,
    (fun h => hc.2 (by change c ∈ directions G q x; rw [← h]; exact hb.1)),he.symm,he'.symm⟩

private lemma dirOverlap_degree_bound {q b x : V}
    (hx : x ∈ dirOuter G q b) :
    2*(nbr G (dirOuter G q b) x).card ≤ dirOverlap G q b := by
  let S := dirOuter G q b
  have h := internalCount_sdiff G S {x} (singleton_subset_iff.mpr hx) (by simp)
  rw [sum_singleton] at h
  change dirOverlap G q b = _ + 2*(nbr G (dirOuter G q b) x).card at h
  omega

private lemma Model208.six_overlap_zero (C : Model208 G) {q v : V}
    (hv : v ∈ layer G q 1) (hs : v ∈ sixRoots G) :
    dirOverlap G q v = 0 := by
  have h := C.overlap_transfer G ((layer_one_adj G).mp hv)
  have h₀ := C.double_independent G ((mem_sixRoots G).mp hs)
  omega

private lemma no_common_when_overlap_zero {q b x y : V} (hz : dirOverlap G q b = 0)
    (hx : x ∈ outer G q) (hy : y ∈ outer G q) (hxy : G.Adj x y)
    (hx' : b ∈ directions G q x) : b ∉ directions G q y := by
  intro hy'
  have hxs : x ∈ dirOuter G q b := mem_filter.mpr ⟨hx,hx'⟩
  have hys : y ∈ dirOuter G q b := mem_filter.mpr ⟨hy,hy'⟩
  have h₀ := sum_eq_zero_iff.mp hz x hxs
  have hp := card_pos.mpr ⟨y,(mem_nbr G).mpr ⟨hys,hxy⟩⟩
  omega

private lemma Model208.outer_adj_triple_dirs (C : Model208 G) {q x y : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ outer G q) (hy : y ∈ outer G q) (hxy : G.Adj x y)
    (S : TripleDirections G q x) :
    S.absent ∈ directions G q y ∧ directions G q y ⊆ {S.present,S.absent} := by
  have ha := mem_sdiff.mp S.absent_outside
  have hb := mem_sdiff.mp S.present_outside
  have hn : S.absent ∉ directions G q x := by
    rw [S.dirs,mem_insert]
    exact fun h => h.elim (fun he => S.different he.symm) ha.2
  refine ⟨(mem_union.mp (outer_cover G C.close hx hy hxy ha.1)).resolve_left hn,?_⟩
  intro v hv
  have hvl : v ∈ layer G q 1 := (mem_filter.mp hv).1
  rw [S.allDirs, S.dirs,mem_insert,mem_insert] at hvl
  rcases hvl with rfl | rfl | hvI
  · exact mem_insert_of_mem (mem_singleton_self _)
  · exact mem_insert_self _ _
  · have hz := C.six_overlap_zero G (sixDirs_subset G q hvI) (C.sixDirs_six G hq hvI)
    have hvx : v ∈ directions G q x := S.dirs.symm ▸ mem_insert_of_mem hvI
    exact (no_common_when_overlap_zero G hz hx hy hxy hvx hv).elim

private lemma Model208.seven_adj_triple_dirs (C : Model208 G) {q x y : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ outer G q) (hy : y ∈ outer G q) (hxy : G.Adj x y)
    (S : TripleDirections G q x) (hY : 0 < within G y 3) :
    directions G q y = {S.present,S.absent} := by
  obtain ⟨_,hsub⟩ := C.outer_adj_triple_dirs G hq hx hy hxy S
  have hqa := (mem_filter.mp hq).1
  have hy₄ : y ∈ layer G q 4 := C.outer_is_layer4 G hqa ▸ hy
  have hRev := layer_rev G hqa hy₄
  have hP := C.parent_ge_two G (adj_active G hxy.symm) hY (layer4_outer G hRev)
  have he : (directions G q y).card = aCount G y q := congrArg card (directions_reverse G hy₄)
  exact eq_of_subset_of_card_le hsub (by rw [card_pair S.different]; omega)

private lemma Model208.six_adj_triple_dirs (C : Model208 G) {q x y : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ outer G q) (hy : y ∈ outer G q) (hxy : G.Adj x y)
    (S : TripleDirections G q x) (hY : y ∈ sixRoots G) :
    directions G q y = {S.absent} := by
  obtain ⟨hm,hsub⟩ := C.outer_adj_triple_dirs G hq hx hy hxy S
  have hnot : S.present ∉ directions G q y := by
    intro hv
    have hxv : S.present ∈ directions G q x := by rw [S.dirs]; exact mem_insert_self _ _
    obtain ⟨_,_,hx₃⟩ := (mem_directions_iff G).mp hxv
    obtain ⟨_,_,hy₃⟩ := (mem_directions_iff G).mp hv
    obtain ⟨c,_,_,hc4⟩ := cycle7_of_third_edge G C.close C.regular (by have := C.size; omega) hx₃ hy₃ hxy
    exact C.cycle7_not_six G c 4 (hc4.symm ▸ hY)
  apply Subset.antisymm _ (singleton_subset_iff.mpr hm)
  intro v hv
  have ht := hsub hv
  rw [mem_insert] at ht
  exact ht.resolve_left (fun h => hnot (h ▸ hv))

private lemma Model208.at_most_one_seven_inside (C : Model208 G) {q x : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ outer G q) (S : TripleDirections G q x) :
    ((nbr G (outer G q) x).filter (fun y => 0 < within G y 3)).card ≤ 1 := by
  have hbx : S.present ∈ directions G q x := by rw [S.dirs]; exact mem_insert_self _ _
  have hT : x ∈ dirOuter G q S.present := mem_filter.mpr ⟨hx,hbx⟩
  have hsub : (nbr G (outer G q) x).filter (fun y => 0 < within G y 3) ⊆
      nbr G (dirOuter G q S.present) x := by
    intro y hy
    obtain ⟨hy,hW⟩ := mem_filter.mp hy
    obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
    have h := C.seven_adj_triple_dirs G hq hx hy hxy S hW
    exact (mem_nbr G).mpr ⟨mem_filter.mpr ⟨hy,h.symm ▸ mem_insert_self _ _⟩,hxy⟩
  have hcard := card_le_card hsub
  have hd := dirOverlap_degree_bound G hT
  have hv := (mem_sdiff.mp S.present_outside).1
  have htrans := C.overlap_transfer G ((layer_one_adj G).mp hv)
  have hbound := C.seven_count_cases G ((mem_layer G).mp hv).1
  omega

private lemma Model208.seven_six_reverse (C : Model208 G) {u s : V}
    (hW : within G u 3 = 2) (hs : s ∈ sixRoots G) (hus : G.Adj u s) :
    let q := opposite G s
    q ∈ layer G u 4 ∧ u ∈ layer G q 4 ∧
    aCount G u q = 3 ∧ outerPaths G u q = 3 ∧ (directions G u q).card = 2 ∧
    aCount G q u = 2 ∧ outerPaths G q u = 3 ∧ (directions G q u).card = 3 ∧
    G.Adj (opposite G q) u := by
  let q := opposite G s
  have hu := adj_active G hus
  have hn := C.not_six_of_seven G (show 0 < within G u 3 by omega)
  have hs' : u ∉ sixDirs G s := fun h => hn (C.sixDirs_six G hs h)
  have hᵤ := (layer_one_adj G).mpr hus
  have he := C.dirDouble_eq G hᵤ
  simp only [hs,hs',not_false_eq_true,and_self,ite_true] at he
  have hqD : q ∈ dirDouble G u s := he.symm ▸ mem_singleton_self _
  obtain ⟨h₃,hw,hA⟩ := C.seven_dup_vertex G hᵤ hW hqD
  have hq₄ : q ∈ layer G u 4 := (mem_filter.mp hqD).2
  have hu₄ := layer_rev G hu hq₄
  have hq := C.opposite_six G hs
  have hqa := (mem_filter.mp hq).1
  have hR := outerPaths_rev G hu hq₄
  have hRep : (nbr G (doubleThird G q) u).card = 1 := by
    rw [C.double_singleton G hq,show opposite G q = s from C.opposite_opposite G hs]
    simp [nbr,hus,filter_singleton]
  have hP := C.outer_paths G hqa u (layer4_outer G hu₄)
  rw [hRep] at hP
  have hd := C.dup_eq_zero_of_not_six G (u := q) hn
  have ht := C.paths_eq_directions_add G (u := q) (x := u) hqa
  change outerPaths G u q = outerPaths G q u at hR
  have hqW : outerPaths G q u = 3 := hR.symm.trans hw
  have hAdj : G.Adj (opposite G q) u := C.opposite_opposite G hs ▸ hus.symm
  change outerPaths G q u = aCount G q u + 1 at hP
  change (dupDirs G q u).card = 0 at hd
  change outerPaths G q u = (directions G q u).card + (dupDirs G q u).card at ht
  change q ∈ layer G u 4 ∧ u ∈ layer G q 4 ∧
    aCount G u q = 3 ∧ outerPaths G u q = 3 ∧ (directions G u q).card = 2 ∧
    aCount G q u = 2 ∧ outerPaths G q u = 3 ∧ (directions G q u).card = 3 ∧ G.Adj (opposite G q) u
  exact ⟨hq₄,hu₄,h₃,hw,hA,by omega,hqW,by omega,hAdj⟩

private def sevenOutsideDirs (u : V) : Finset V :=
  (layer G u 1).filter (fun v => dirLoss G u v = 0)

private lemma Model208.sevenOutside_card (C : Model208 G) {u : V} (hW : within G u 3 = 2) :
    (sevenOutsideDirs G u).card = 2 := by
  obtain ⟨c,hc⟩ := C.exists_seven_at G (show 0 < within G u 3 by omega)
  have hu : u ∈ active G := hc ▸ adj_active G (c.2.2 0)
  have ⟨h1,_,_,_,_,h6⟩ := C.cycle7_layers G c
  rw [hc] at h1 h6
  have hsub : ({c.1 1,c.1 6} : Finset V) ⊆ layer G u 1 := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨h1,h6⟩
  have he : sevenOutsideDirs G u = layer G u 1 \ {c.1 1,c.1 6} := by
    ext v
    simp only [sevenOutsideDirs,mem_filter,mem_sdiff,mem_insert,mem_singleton]
    refine and_congr_right (fun hv => ?_)
    have h := C.one_seven_dirs G (C.seven_unique G) c (hc.symm ▸ hW)
      (show v ∈ layer G (c.1 0) 1 from hc.symm ▸ hv)
    rw [hc] at h
    rw [h]
    split <;> simp_all
  rw [he,card_sdiff_of_subset hsub,C.neighbor_card G hu,card_pair (c.2.1.ne (by decide))]

private lemma Model208.six_is_seven_outside (C : Model208 G) {u s : V}
    (hs : s ∈ sixRoots G) (hus : G.Adj u s) : s ∈ sevenOutsideDirs G u := by
  have h0 := C.double_independent G ((mem_sixRoots G).mp hs)
  have hb := C.overlap_transfer G hus
  exact mem_filter.mpr ⟨(layer_one_adj G).mpr hus,by omega⟩

private lemma Model208.seven_outside_neighbors_six (C : Model208 G) {u s t : V}
    (hW : within G u 3 = 2) (hs : s ∈ sixRoots G) (hus : G.Adj u s)
    (ht : t ∈ sevenOutsideDirs G u) : t ∈ sixRoots G := by
  by_contra hn
  let q := opposite G s
  have hu := adj_active G hus
  obtain ⟨hq₄,hu₄,ha,hw,hA,_,_,hRev,hAdj⟩ := C.seven_six_reverse G hW hs hus
  change q ∈ layer G u 4 at hq₄
  change u ∈ layer G q 4 at hu₄
  let D := C.tripleDirections G (C.opposite_six G hs) (layer4_outer G hu₄) hAdj hRev
  have hBound := C.at_most_one_seven_inside G (C.opposite_six G hs) (layer4_outer G hu₄) D
  change ((nbr G (outer G q) u).filter (fun y => 0 < within G y 3)).card ≤ 1 at hBound
  have hv := (mem_filter.mp ht).1
  have hbt : dirLoss G u t = 0 := (mem_filter.mp ht).2
  have hx : q ∈ byParents G u (outer G u) 3 := mem_filter.mpr ⟨layer4_outer G hq₄,ha⟩
  have htq : t ∈ directions G u q := by
    have he := C.triple_directions_of_nonSix_loss_zero G hv hW hn hbt
    have hm : q ∈ byParents G u (dirOuter G u t) 3 := he.symm ▸ hx
    exact (mem_filter.mp (mem_filter.mp hm).1).2
  have hsq : s ∈ directions G u q := (mem_directions_iff G).mpr
    ⟨(layer_one_adj G).mpr hus,hq₄,(mem_filter.mp (opposite_mem G hs)).1⟩
  have hst : s ≠ t := fun h => hn (h ▸ hs)
  have hA' : directions G u q = {s,t} := by
    symm
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨hsq,htq⟩
    · rw [card_pair hst,hA]
  obtain ⟨c,hc⟩ := C.exists_seven_at G (show 0 < within G u 3 by omega)
  have hc1 : c.1 1 ∈ layer G u 1 := hc ▸ (C.cycle7_layers G c).1
  have hc6 : c.1 6 ∈ layer G u 1 := hc ▸ (C.cycle7_layers G c).2.2.2.2.2
  have hne1s : c.1 1 ≠ s := fun h => C.cycle7_not_six G c 1 (h.symm ▸ hs)
  have hne6s : c.1 6 ≠ s := fun h => C.cycle7_not_six G c 6 (h.symm ▸ hs)
  have hbt₁ := C.one_seven_dirs G (C.seven_unique G) c (hc.symm ▸ hW) (hc.symm ▸ hv)
  rw [hc,hbt] at hbt₁
  have hne1t : c.1 1 ≠ t := by
    intro h
    simp [h] at hbt₁
  have hne6t : c.1 6 ≠ t := by
    intro h
    simp [h] at hbt₁
  have he := layer1_sdiff_directions G hu hq₄
  rw [hA'] at he
  have hP : ({c.1 1,c.1 6} : Finset V) ⊆
      (nbr G (outer G q) u).filter (fun y => 0 < within G y 3) := by
    rw [he,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc1,by simp [hne1s,hne1t]⟩,C.cycle7_h_at G c 1⟩,
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc6,by simp [hne6s,hne6t]⟩,C.cycle7_h_at G c 6⟩⟩
  have h := card_le_card hP
  rw [card_pair (c.2.1.ne (by decide))] at h
  omega

private lemma Model208.seven_opposite_dirs_complement (C : Model208 G) {u s t : V}
    (hW : within G u 3 = 2) (hs : s ∈ sixRoots G) (ht : t ∈ sixRoots G)
    (hus : G.Adj u s) (hut : G.Adj u t) (hne : s ≠ t) :
    directions G u (opposite G t) = layer G u 1 \ directions G u (opposite G s) := by
  let q := opposite G s
  let p := opposite G t
  have hu := adj_active G hus
  have hn := C.not_six_of_seven G (show 0 < within G u 3 by omega)
  obtain ⟨hq,_,haq,_,hcq,_,_,_,_⟩ := C.seven_six_reverse G hW hs hus
  obtain ⟨hp,_,hap,_,hcp,_,_,_,_⟩ := C.seven_six_reverse G hW ht hut
  change (directions G u p).card = 2 at hcp
  change (directions G u q).card = 2 at hcq
  have hqne : q ≠ p := fun h =>
    hne ((C.opposite_opposite G hs).symm.trans ((congrArg (opposite G) h).trans (C.opposite_opposite G ht)))
  have hdis : Disjoint (directions G u q) (directions G u p) := by
    apply Finset.disjoint_left.mpr
    intro v hvq hvp
    have hv := (mem_filter.mp hvq).1
    have hN := (C.seven_direction_profile G hv hW).2
    have hb := C.dirLoss_le G hv
    have hsum : dirLoss G u v + (dirDouble G u v).card = 1 := by
      by_cases he : dirLoss G u v = 0
      · have h₀ := C.seven_outside_neighbors_six G hW hs hus (mem_filter.mpr ⟨hv,he⟩)
        rw [C.dirDouble_card_of_not_six G hn hv]
        simp [h₀,he]
      · have hz := C.dirDouble_zero_of_loss G hv (Nat.pos_of_ne_zero he)
        omega
    have hqp : ({q,p} : Finset V) ⊆ byParents G u (dirOuter G u v) 3 := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨layer4_outer G hq,hvq⟩,haq⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨layer4_outer G hp,hvp⟩,hap⟩⟩
    have h := card_le_card hqp
    rw [card_pair hqne] at h
    change 2 ≤ parentInDir G u v 3 at h
    omega
  apply eq_of_subset_of_card_le
  · intro v hv
    exact mem_sdiff.mpr ⟨(mem_filter.mp hv).1,fun h => Finset.disjoint_left.mp hdis h hv⟩
  · have sub : directions G u q ⊆ layer G u 1 := filter_subset _ _
    change (layer G u 1 \ directions G u q).card ≤ (directions G u p).card
    rw [card_sdiff_of_subset sub,C.neighbor_card G hu,hcq,hcp]

private structure SevenSixHalf (q u t : V) where
  shape : TripleDirections G q u
  otherSeven : V
  cycle : Cycle7 G
  cycle_root : cycle.1 0 = u
  cycle_first : cycle.1 1 = otherSeven
  cycle_far : cycle.1 4 = shape.present
  first_outer : u ∈ outer G q
  seven_outer : otherSeven ∈ outer G q
  six_outer : t ∈ outer G q
  adj_seven : G.Adj u otherSeven
  adj_six : G.Adj u t
  dir_seven : directions G q otherSeven = {shape.present,shape.absent}
  dir_six : directions G q t = {shape.absent}
  parent_seven : aCount G q otherSeven = 2
  parent_first : aCount G q u = 2

private lemma Model208.seven_six_half (C : Model208 G) {u s t : V}
    (hW : within G u 3 = 2) (hs : s ∈ sixRoots G) (ht : t ∈ sixRoots G)
    (hus : G.Adj u s) (hut : G.Adj u t) (hne : s ≠ t) :
    Nonempty (SevenSixHalf G (opposite G s) u t) := by
  let q := opposite G s
  let p := opposite G t
  have hu := adj_active G hus
  have hq := C.opposite_six G hs
  have hqa := (mem_filter.mp hq).1
  obtain ⟨hq₄,hu₄,_,_,_,hau,_,hCard,hAdj⟩ := C.seven_six_reverse G hW hs hus
  obtain ⟨hp₄,_,_,_,_,_,_,_,_⟩ := C.seven_six_reverse G hW ht hut
  have hType := C.seven_opposite_dirs_complement G hW hs ht hus hut hne
  have hU := layer4_outer G hu₄
  let D := C.tripleDirections G hq hU hAdj hCard
  have hpt : t ∈ directions G u p := (mem_directions_iff G).mpr
    ⟨(layer_one_adj G).mpr hut,hp₄,(mem_filter.mp (opposite_mem G ht)).1⟩
  have hqt : t ∉ directions G u q := (mem_sdiff.mp (hType ▸ hpt)).2
  have hqs : s ∈ directions G u q := (mem_directions_iff G).mpr
    ⟨(layer_one_adj G).mpr hus,hq₄,(mem_filter.mp (opposite_mem G hs)).1⟩
  let T := nbr G (outer G q) u
  have he : T = layer G u 1 \ directions G u q := layer1_sdiff_directions G hu hq₄
  have htT : t ∈ T := he.symm ▸ mem_sdiff.mpr ⟨(layer_one_adj G).mpr hut,hqt⟩
  change aCount G q u = 2 at hau
  have hN : T.card = 2 := by
    have hab := outer_ab G C.regular hU
    change aCount G q u + T.card = 4 at hab
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (T.erase t).card by rw [card_erase_of_mem htT,hN]; decide)
  obtain ⟨hyt,hy⟩ := mem_erase.mp hy
  have hyT := hy
  have hys : y ≠ s := fun h => (mem_sdiff.mp (he ▸ hyT)).2 (h.symm ▸ hqs)
  obtain ⟨hy,huy⟩ := (mem_nbr G).mp hy
  have hLs := C.six_is_seven_outside G hs hus
  have hLt := C.six_is_seven_outside G ht hut
  have hST : sevenOutsideDirs G u = {s,t} := by
    symm
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨hLs,hLt⟩
    · rw [card_pair hne,C.sevenOutside_card G hW]
  have hyb : 0 < dirLoss G u y := by
    by_contra! h
    have he : y ∈ sevenOutsideDirs G u := mem_filter.mpr ⟨(layer_one_adj G).mpr huy,by omega⟩
    rw [hST,mem_insert,mem_singleton] at he
    exact he.elim hys hyt
  have hY : 0 < within G y 3 := by have := C.overlap_transfer G huy; omega
  have hdY := C.seven_adj_triple_dirs G hq hU hy huy D hY
  have hdT := C.six_adj_triple_dirs G hq hU ((mem_nbr G).mp htT).1 hut D ht
  have hbu : D.present ∈ directions G q u := by rw [D.dirs]; exact mem_insert_self _ _
  have hby : D.present ∈ directions G q y := by rw [hdY]; exact mem_insert_self _ _
  obtain ⟨hb,_,hu₃⟩ := (mem_directions_iff G).mp hbu
  obtain ⟨_,_,hy₃⟩ := (mem_directions_iff G).mp hby
  have hbU := layer_rev G ((mem_layer G).mp hb).1 hu₃
  have hbY := layer_rev G ((mem_layer G).mp hb).1 hy₃
  obtain ⟨c,hc0,hc1,hc4⟩ := C.seven_of_common_third G huy hbU hbY
  have hQy : (nbr G (doubleThird G q) y).card = 0 := by
    have hnAdj : ¬ G.Adj y s := fun h =>
      within_zero_adj G (C.shallow G hu).1 ((layer_one_adj G).mpr huy)
        ((layer_one_adj G).mpr hus) h
    rw [C.double_singleton G hq,show opposite G q = s from C.opposite_opposite G hs]
    simp [nbr,filter_singleton,hnAdj]
  have hD := C.dup_eq_zero_of_not_six G (u := q) (C.not_six_of_seven G hY)
  have hPath := C.outer_paths G hqa y hy
  have hW' := C.paths_eq_directions_add G (x := y) hqa
  have hCard' : (directions G q y).card = 2 := by rw [hdY,card_pair D.different]
  change (nbr G (doubleThird G q) y).card = 0 at hQy
  change (dupDirs G q y).card = 0 at hD
  change outerPaths G q y = aCount G q y + (nbr G (doubleThird G q) y).card at hPath
  change outerPaths G q y = (directions G q y).card + (dupDirs G q y).card at hW'
  change (directions G q y).card = 2 at hCard'
  have hay : aCount G q y = 2 := by omega
  exact ⟨⟨D,y,c,hc0,hc1,hc4,hU,hy,((mem_nbr G).mp htT).1,huy,hut,hdY,hdT,hay,hau⟩⟩

private lemma Model208.six_nonadjacent_opposites (C : Model208 G) {u s t : V}
    (hW : within G u 3 = 2) (hs : s ∈ sixRoots G) (ht : t ∈ sixRoots G)
    (hus : G.Adj u s) (hut : G.Adj u t) (hne : s ≠ t)
    (R : SevenSixHalf G (opposite G s) u t) :
    ¬ G.Adj (opposite G s) (opposite G t) := by
  let q := opposite G s
  let p := opposite G t
  obtain ⟨P⟩ := C.seven_six_half G hW ht hs hut hus hne.symm
  obtain ⟨hq,_,_,_,_,_,_,_,_⟩ := C.seven_six_reverse G hW hs hus
  obtain ⟨hp,_,_,_,_,_,_,_,_⟩ := C.seven_six_reverse G hW ht hut
  have hu := adj_active G hus
  have ho := C.seven_opposite_dirs_complement G hW hs ht hus hut hne
  have hR : R.otherSeven ∈ layer G u 1 \ directions G u q :=
    layer1_sdiff_directions G hu hq ▸ (mem_nbr G).mpr ⟨R.seven_outer,R.adj_seven⟩
  have hP : P.otherSeven ∈ layer G u 1 \ directions G u p :=
    layer1_sdiff_directions G hu hp ▸ (mem_nbr G).mpr ⟨P.seven_outer,P.adj_seven⟩
  have hn : R.otherSeven ≠ P.otherSeven := fun h => (mem_sdiff.mp hP).2 (h ▸ (ho.symm ▸ hR))
  have hc := C.cycle7_same_root G (R.cycle_root.trans P.cycle_root.symm) (R.cycle_root.symm ▸ hW)
  have hc' : P.cycle = indexedCycleReindex G R.cycle (0,true) := hc.resolve_left (fun h =>
    hn (R.cycle_first.symm.trans ((congrArg (fun c : Cycle7 G => c.1 1) h).symm.trans P.cycle_first)))
  have hbc : G.Adj R.shape.present P.shape.present := by
    have hb := congrArg (fun c : Cycle7 G => c.1 4) hc'
    change P.cycle.1 4 = R.cycle.1 3 at hb
    exact R.cycle_far ▸ (P.cycle_far ▸ (hb.symm ▸ (R.cycle.2.2 3).symm))
  have hpAdj := (layer_one_adj G).mp (mem_sdiff.mp P.shape.present_outside).1
  have hqAdj := (layer_one_adj G).mp (mem_sdiff.mp R.shape.present_outside).1
  have hbSix : R.shape.present ∉ sixRoots G := R.cycle_far ▸ C.cycle7_not_six G R.cycle 4
  have hcSix : P.shape.present ∉ sixRoots G := P.cycle_far ▸ C.cycle7_not_six G P.cycle 4
  intro hpq
  have hqne : q ≠ P.shape.present := fun h => hcSix (h ▸ C.opposite_six G hs)
  have hbne : R.shape.present ≠ p := fun h => hbSix (h.symm ▸ C.opposite_six G ht)
  have hL := two_steps_of_edge_count G C.close C.regular (by have := C.size; omega) hqAdj hbc hqne
  have hUni := (C.shallow G (adj_active G hqAdj)).2.2 1 (by decide) _ hL
  exact hbne (parent_ident G hUni ((layer_one_adj G).mpr hqAdj) ((layer_one_adj G).mpr hpq) hbc.symm hpAdj.symm)

private def sevenNeighbors (q : V) : Finset V :=
  (layer G q 1).filter (fun u => within G u 3 = 2)

private lemma Model208.sevenNeighbors_subset (C : Model208 G) {q : V}
    (hq : q ∈ sixRoots G) : sevenNeighbors G q ⊆ layer G q 1 \ sixDirs G q := by
  intro x hx
  obtain ⟨hx,hW⟩ := mem_filter.mp hx
  exact mem_sdiff.mpr ⟨hx,fun hi => C.not_six_of_seven G (show 0 < within G x 3 by omega)
    (C.sixDirs_six G hq hi)⟩

private lemma Model208.sevenNeighbors_card_le_two (C : Model208 G) {q : V}
    (hq : q ∈ sixRoots G) : (sevenNeighbors G q).card ≤ 2 := by
  have h := card_le_card (C.sevenNeighbors_subset G hq)
  rw [card_sdiff_of_subset (sixDirs_subset G q),C.neighbor_card G (mem_filter.mp hq).1,
    C.sixDirs_card G hq] at h
  exact h

private lemma Model208.attach_at (C : Model208 G) {q u : V} (hq : q ∈ sixRoots G)
    (hu : u ∈ sevenNeighbors G (opposite G q)) :
    ∃ t ∈ sixRoots G, ¬ G.Adj q (opposite G t) ∧ Nonempty (SevenSixHalf G q u t) := by
  let s := opposite G q
  obtain ⟨hu,hW⟩ := mem_filter.mp hu
  have hs := C.opposite_six G hq
  have hus : G.Adj u s := ((layer_one_adj G).mp hu).symm
  have hsu := C.six_is_seven_outside G hs hus
  have hc := C.sevenOutside_card G hW
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < ((sevenOutsideDirs G u).erase s).card by
    rw [card_erase_of_mem hsu,hc]; decide)
  obtain ⟨hts,ht⟩ := mem_erase.mp ht
  have htsix := C.seven_outside_neighbors_six G hW hs hus ht
  have hut := (layer_one_adj G).mp (mem_filter.mp ht).1
  obtain ⟨R⟩ := C.seven_six_half G hW hs htsix hus hut hts.symm
  have hna := C.six_nonadjacent_opposites G hW hs htsix hus hut hts.symm R
  have he : opposite G s = q := C.opposite_opposite G hq
  exact ⟨t,htsix,he ▸ hna,he ▸ ⟨R⟩⟩

private lemma Model208.extra_dirs_reverse (C : Model208 G) {q u v : V}
    (hq : q ∈ sixRoots G) (hu : u ∈ layer G (opposite G q) 1)
    (hv : v ∈ layer G q 1 \ sixDirs G q) (hvu : v ∈ directions G q u) :
    u ∈ directions G (opposite G q) v := by
  have h₄ := (C.outside_six_distance G hq (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2).1
  have hvu₃ := ((mem_directions_iff G).mp hvu).2.2
  have huv₃ := layer_rev G ((mem_layer G).mp (mem_sdiff.mp hv).1).1 hvu₃
  exact (mem_directions_iff G).mpr ⟨hu,h₄,huv₃⟩

private lemma Model208.third_dir_extra_unique (C : Model208 G) {q x u v : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ outer G q) (hqx : G.Adj (opposite G q) x)
    (hc : (directions G q x).card = 3)
    (hu : u ∈ directions G q x \ sixDirs G q) (hv : v ∈ directions G q x \ sixDirs G q) :
    u = v := by
  have he : (directions G q x \ sixDirs G q).card ≤ 1 := by
    rw [card_sdiff_of_subset (six_dirs_in_outer G hq hx hqx),hc,C.sixDirs_card G hq]
  exact card_le_one_iff.mp he hu hv

private lemma Model208.sevenNeighbors_opposite_le (C : Model208 G) {q : V}
    (hq : q ∈ sixRoots G) : (sevenNeighbors G (opposite G q)).card ≤ (sevenNeighbors G q).card := by
  classical
  let s := opposite G q
  have hS := C.opposite_six G hq
  have hgen (u : ↥(sevenNeighbors G s)) : ∃ b,
      b ∈ sevenNeighbors G q ∧ b ∈ layer G q 1 \ sixDirs G q ∧ b ∈ directions G q u.1 := by
    obtain ⟨t,_,_,⟨R⟩⟩ := C.attach_at G hq u.2
    let b := R.shape.present
    have hb : b ∈ layer G q 1 := (mem_sdiff.mp R.shape.present_outside).1
    have hW : 0 < within G b 3 := by
      change 0 < within G R.shape.present 3
      rw [← R.cycle_far]
      exact C.cycle7_h_at G R.cycle 4
    have h := C.seven_count_cases G ((mem_layer G).mp hb).1
    refine ⟨b,mem_filter.mpr ⟨hb,by omega⟩,R.shape.present_outside,?_⟩
    change R.shape.present ∈ directions G q u.1
    rw [R.shape.dirs]
    exact mem_insert_self _ _
  let f (u : ↥(sevenNeighbors G s)) : ↥(sevenNeighbors G q) :=
    ⟨(hgen u).choose,(hgen u).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro u v he
    apply Subtype.ext
    let b := (f u).1
    have hb : b = (f v).1 := congrArg Subtype.val he
    have hbu := (hgen u).choose_spec.2
    have hbv := (hgen v).choose_spec.2
    change b ∈ layer G q 1 \ sixDirs G q ∧ b ∈ directions G q u.1 at hbu
    change (f v).1 ∈ layer G q 1 \ sixDirs G q ∧ (f v).1 ∈ directions G q v.1 at hbv
    rw [← hb] at hbv
    have hUb := C.extra_dirs_reverse G hq (mem_filter.mp u.2).1 hbu.1 hbu.2
    have hVb := C.extra_dirs_reverse G hq (mem_filter.mp v.2).1 hbv.1 hbv.2
    obtain ⟨hb₁,hb₂⟩ := mem_filter.mp (f u).2
    obtain ⟨_,hb₄,_,_,_,_,_,hc,hAdj⟩ :=
      C.seven_six_reverse G hb₂ hq ((layer_one_adj G).mp hb₁).symm
    have huₛ : u.1 ∉ sixDirs G s := fun h =>
      (mem_sdiff.mp (C.sevenNeighbors_subset G hS u.2)).2 h
    have hvₛ : v.1 ∉ sixDirs G s := fun h =>
      (mem_sdiff.mp (C.sevenNeighbors_subset G hS v.2)).2 h
    exact C.third_dir_extra_unique G hS (layer4_outer G hb₄) hAdj hc
      (mem_sdiff.mpr ⟨hUb,huₛ⟩) (mem_sdiff.mpr ⟨hVb,hvₛ⟩)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

private lemma Model208.sevenNeighbors_opposite_eq (C : Model208 G) {q : V}
    (hq : q ∈ sixRoots G) : (sevenNeighbors G (opposite G q)).card = (sevenNeighbors G q).card := by
  have h := C.sevenNeighbors_opposite_le G hq
  have h' := C.sevenNeighbors_opposite_le G (C.opposite_six G hq)
  rw [C.opposite_opposite G hq] at h'
  exact le_antisymm h h'

private lemma Model208.six_stats (C : Model208 G) {q : V} (hq : q ∈ sixRoots G) :
    (outer G q).card = 52 ∧
    (∑ x ∈ outer G q, aCount G q x) = 104 ∧
    (∑ x ∈ outer G q, bCount G q x) = 104 := by
  have hW := C.double_independent G ((mem_sixRoots G).mp hq)
  have hd : (doubleThird G q).card = 1 := by rw [C.double_singleton G hq,card_singleton]
  obtain ⟨hU,hA,hB⟩ := C.outer_stats G (mem_filter.mp hq).1
  change (outer G q).card = 51+(doubleThird G q).card at hU
  change (∑ x ∈ outer G q, aCount G q x)+4*(doubleThird G q).card+within G q 3 = 108 at hA
  change (∑ x ∈ outer G q, bCount G q x) = 96+8*(doubleThird G q).card+within G q 3 at hB
  exact ⟨by omega,by omega,by omega⟩

private def extraVertices (q : V) : Finset V := nbr G (outer G q) (opposite G q)

private abbrev extraWeight (q : V) := ∑ x ∈ extraVertices G q, bCount G q x

private lemma Model208.extras_card (C : Model208 G) {q : V} (hq : q ∈ sixRoots G) :
    (extraVertices G q).card = 2 := by
  have he := C.double_out_degree G (opposite_mem G hq)
  have h₀ := C.double_independent G ((mem_sixRoots G).mp hq)
  have hD := sum_eq_zero_iff.mp h₀ _ (mem_filter.mp (opposite_mem G hq)).1
  rw [hD,zero_add] at he
  exact he

private lemma Model208.extra_weight (C : Model208 G) {q : V} (hq : q ∈ sixRoots G) :
    (∑ x ∈ outer G q, (nbr G (doubleThird G q) x).card * bCount G q x) = extraWeight G q := by
  change _ = ∑ x ∈ nbr G (outer G q) (opposite G q), bCount G q x
  rw [C.double_singleton G hq,show nbr G (outer G q) (opposite G q) =
    (outer G q).filter (G.Adj (opposite G q)) by rfl,sum_filter]
  apply sum_congr rfl
  intro x hx
  simp only [nbr,filter_singleton]
  by_cases h : G.Adj x (opposite G q)
  · simp [h,h.symm]
  · have hn : ¬ G.Adj (opposite G q) x := fun h' => h h'.symm
    simp [h,hn]

private lemma Model208.six_overlap_weight (C : Model208 G) {q : V} (hq : q ∈ sixRoots G) :
    overlapWeight G q = 2*(sevenNeighbors G q).card := by
  let L := layer G q 1
  have h0 := C.double_independent G ((mem_sixRoots G).mp hq)
  have he (x : V) (hx : x ∈ L) :
      dirOverlap G q x = if within G x 3 = 2 then 2 else 0 := by
    have ht := C.overlap_transfer G ((layer_one_adj G).mp hx)
    have hd := C.dirLoss_le G hx
    have h := C.seven_count_cases G ((mem_layer G).mp hx).1
    split <;> omega
  change (∑ x ∈ L, dirOverlap G q x) = _
  rw [sum_congr rfl he,← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  rfl

private lemma Model208.six_defect_equation (C : Model208 G) {q : V} (hq : q ∈ sixRoots G) :
    (∑ x ∈ outer G q, sqDef G q x) + dupWeight G q + (sevenNeighbors G q).card = extraWeight G q := by
  have ha := (mem_filter.mp hq).1
  have h := C.refined_defect G ha
  dsimp only at h
  have hw (x : V) (_hx : x ∈ outer G q) :
      (outerPaths G q x - (directions G q x).card) * bCount G q x =
        (dupDirs G q x).card*bCount G q x := by
    rw [C.paths_eq_directions_add G ha,Nat.add_sub_cancel_left]
  rw [sum_congr (s₁ := outer G q) rfl hw] at h
  change 2*(∑ x ∈ outer G q, sqDef G q x) + 2*dupWeight G q + overlapWeight G q +
    24*(doubleThird G q).card+4*within G q 3 =
    24+2*(∑ x ∈ outer G q, (nbr G (doubleThird G q) x).card*bCount G q x) at h
  rw [C.extra_weight G hq,C.six_overlap_weight G hq,
    C.double_singleton G hq,card_singleton,C.double_independent G ((mem_sixRoots G).mp hq)] at h
  omega

private lemma Model208.six_parent_balance (C : Model208 G) {q : V} (hq : q ∈ sixRoots G) :
    parentNumber G q 3 + 2*parentNumber G q 4 = parentNumber G q 1 ∧
    (∑ x ∈ outer G q, sqDef G q x) =
      parentNumber G q 1 + parentNumber G q 3 + 4*parentNumber G q 4 := by
  have ha := (mem_filter.mp hq).1
  obtain ⟨hU,hA,_⟩ := C.six_stats G hq
  obtain ⟨hp,hd,_⟩ := parent_counting G C.regular (fun _ => C.outer_pos G ha) (Subset.rfl (s := outer G q))
  change _ + parentNumber G q 1 = _ + parentNumber G q 3 + 2*parentNumber G q 4 at hp
  exact ⟨by omega,hd⟩

private lemma Model208.six_single_direction_cost (C : Model208 G) {q : V} (hq : q ∈ sixRoots G) :
    2*((outer G q).filter (fun x => (directions G q x).card = 1)).card ≤
      (∑ x ∈ outer G q, sqDef G q x) + dupWeight G q := by
  let U := outer G q
  let S := U.filter (fun x => (directions G q x).card = 1)
  let f (x : V) : ℕ := 2*(if aCount G q x = 1 then 1 else 0)+(dupDirs G q x).card*bCount G q x
  have hqa := (mem_filter.mp hq).1
  have hp (x : V) (hx : x ∈ S) : 2 ≤ f x := by
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    have hw := C.paths_eq_directions_add G (x := x) hqa
    have hdup := C.dup_le G (u := q) (x := x)
    have hxP := C.outer_pos G hqa hx
    have hW := C.outer_paths G hqa x hx
    have hb := outer_ab G C.regular hx
    by_cases h : aCount G q x = 1
    · simp [f,h]
    · have hd : (dupDirs G q x).card = 1 := by omega
      have ha' : bCount G q x = 2 := by omega
      simp [f,h,hd,ha']
  have hS := (sum_le_sum (s := S) hp).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _ : S ⊆ U) (fun _ _ _ => Nat.zero_le _))
  rw [sum_const,Nat.nsmul_eq_mul] at hS
  have hF : (∑ x ∈ U, f x) = 2*parentNumber G q 1 + dupWeight G q := by
    unfold f
    rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one]
    rfl
  rw [hF] at hS
  obtain ⟨he,hd⟩ := C.six_parent_balance G hq
  change S.card*2 ≤ _ at hS
  change 2*S.card ≤ _
  omega

private lemma Model208.common_two_neighbors_ne (C : Model208 G) {s x y t : V}
    (hsx : G.Adj s x) (hsy : G.Adj s y) (hxt : G.Adj x t) (hyt : G.Adj y t)
    (hne : s ≠ t) : x = y := by
  have hT := two_steps_of_edge_count G C.close C.regular (by have := C.size; omega) hsx hxt hne
  have h := (C.shallow G (adj_active G hsx)).2.2 1 (by decide) _ hT
  exact parent_ident G h ((layer_one_adj G).mpr hsx) ((layer_one_adj G).mpr hsy) hxt.symm hyt.symm

private lemma Model208.sevenNeighbors_card_le_one (C : Model208 G) {q : V}
    (hq : q ∈ sixRoots G) : (sevenNeighbors G q).card ≤ 1 := by
  by_contra! h
  have hm := C.sevenNeighbors_card_le_two G hq
  have h₂ : (sevenNeighbors G q).card = 2 := by omega
  let s := opposite G q
  have hs := C.opposite_six G hq
  have he : (sevenNeighbors G s).card = 2 := (C.sevenNeighbors_opposite_eq G hq).trans h₂
  obtain ⟨u,v,huv,hpair⟩ := card_eq_two.mp he
  have hu : u ∈ sevenNeighbors G s := by rw [hpair]; exact mem_insert_self _ _
  have hv : v ∈ sevenNeighbors G s := by rw [hpair]; exact mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨t,ht,_,⟨R⟩⟩ := C.attach_at G hq hu
  obtain ⟨w,hw,_,⟨P⟩⟩ := C.attach_at G hq hv
  have hst : s ≠ t := fun h =>
    layer_ne G (by decide : (3 : ℕ) ≠ 4)
      (mem_filter.mp (opposite_mem G hq)).1
      (C.outer_is_layer4 G (mem_filter.mp hq).1 ▸ R.six_outer) h
  have htw : t ≠ w := fun h =>
    huv (C.common_two_neighbors_ne G ((layer_one_adj G).mp (mem_filter.mp hu).1)
      ((layer_one_adj G).mp (mem_filter.mp hv).1) R.adj_six (h.symm ▸ P.adj_six) hst)
  have hS : ({t,w} : Finset V) ⊆ (outer G q).filter (fun x => (directions G q x).card = 1) := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨R.six_outer,by rw [R.dir_six,card_singleton]⟩,
      mem_filter.mpr ⟨P.six_outer,by rw [P.dir_six,card_singleton]⟩⟩
  have hC := card_le_card hS
  rw [card_pair htw] at hC
  have hCost := C.six_single_direction_cost G hq
  have hB : extraVertices G q = {u,v} := by
    symm
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨(mem_nbr G).mpr ⟨R.first_outer,(layer_one_adj G).mp (mem_filter.mp hu).1⟩,
        (mem_nbr G).mpr ⟨P.first_outer,(layer_one_adj G).mp (mem_filter.mp hv).1⟩⟩
    · rw [card_pair huv,C.extras_card G hq]
  have hW : extraWeight G q = 4 := by
    change (∑ x ∈ extraVertices G q, bCount G q x) = 4
    rw [hB,sum_insert (notMem_singleton.mpr huv),sum_singleton]
    have hU := outer_ab G C.regular R.first_outer
    have hV := outer_ab G C.regular P.first_outer
    have ha := R.parent_first
    have hb := P.parent_first
    omega
  have hEq := C.six_defect_equation G hq
  omega

/-! ### The complementary directions on the remaining outer edges -/

private def reducedOuterGraph (q : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ Disjoint (directions G q x) (directions G q y)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

private instance reducedOuterDecidable (q : V) : DecidableRel (reducedOuterGraph G q).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x y ∧ Disjoint (directions G q x) (directions G q y)))

private abbrev reducedDegree (q x : V) :=
  (nbr (reducedOuterGraph G q) (outer G q) x).card

private abbrev extraCount (q x : V) := (nbr G (doubleThird G q) x).card

private lemma Model208.extraCount_eq_ite (C : Model208 G) {q : V} (hq : q ∈ sixRoots G) (x : V) :
    extraCount G q x = if G.Adj (opposite G q) x then 1 else 0 := by
  change (nbr G (doubleThird G q) x).card = _
  rw [C.double_singleton G hq]
  simp only [nbr,filter_singleton]
  by_cases h : G.Adj (opposite G q) x
  · simp [h,h.symm]
  · have hn : ¬ G.Adj x (opposite G q) := fun h' => h h'.symm
    simp [h,hn]

private lemma Model208.extraCount_le_one (C : Model208 G) {q : V} (hq : q ∈ sixRoots G) (x : V) :
    extraCount G q x ≤ 1 := by
  rw [C.extraCount_eq_ite G hq x]
  split <;> omega

private lemma Model208.sixDirs_symm (C : Model208 G) {q v : V}
    (hq : q ∈ sixRoots G) (hv : v ∈ sixDirs G q) : q ∈ sixDirs G v := by
  obtain ⟨c,hc,_⟩ := C.double_cycle G (opposite_mem G hq)
  have h := (C.sixDirs_of_cycle G c).2
  rw [hc] at h
  rw [h,mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl
  · have h := (C.sixDirs_of_cycle G (indexedCycleReindex G c (1,false))).2
    change sixDirs G (c.1 1) = {c.1 2,c.1 0} at h
    rw [h,← hc]
    exact mem_insert_of_mem (mem_singleton_self _)
  · have h := (C.sixDirs_of_cycle G (indexedCycleReindex G c (5,false))).2
    change sixDirs G (c.1 5) = {c.1 0,c.1 4} at h
    rw [h,← hc]
    exact mem_insert_self _ _

private lemma Model208.no_dup_in_six_direction (C : Model208 G) {q v : V}
    (hq : q ∈ sixRoots G) (hv : v ∈ sixDirs G q) :
    dirDouble G q v = ∅ := by
  rw [C.dirDouble_eq G (sixDirs_subset G q hv)]
  simp [C.sixDirs_symm G hq hv]

private lemma Model208.only_overlap (C : Model208 G) {q u t : V}
    (hq : q ∈ sixRoots G) (hl : (sevenNeighbors G q).card = 1) (R : SevenSixHalf G q u t)
    {x y : V} (hx : x ∈ outer G q) (hy : y ∈ outer G q) (hxy : G.Adj x y) :
    ¬ Disjoint (directions G q x) (directions G q y) ↔
      (x = u ∧ y = R.otherSeven) ∨ (x = R.otherSeven ∧ y = u) := by
  let b := R.shape.present
  let S := dirOuter G q b
  have hb := (mem_sdiff.mp R.shape.present_outside).1
  have huB : u ∈ S := mem_filter.mpr ⟨R.first_outer,by
    rw [R.shape.dirs]
    exact mem_insert_self _ _⟩
  have hyB : R.otherSeven ∈ S := mem_filter.mpr ⟨R.seven_outer,by
    rw [R.dir_seven]
    exact mem_insert_self _ _⟩
  have hp : (u,R.otherSeven) ∈ adjPairs G S S := (mem_adjPairs G).mpr ⟨huB,hyB,R.adj_seven⟩
  have hp' : (R.otherSeven,u) ∈ adjPairs G S S := (mem_adjPairs G).mpr ⟨hyB,huB,R.adj_seven.symm⟩
  have he : adjPairs G S S = {(u,R.otherSeven),(R.otherSeven,u)} := by
    symm
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨hp,hp'⟩
    · rw [adjPairs_card G,card_pair (fun he => R.adj_seven.ne (congrArg Prod.fst he))]
      change dirOverlap G q b ≤ 2
      have h := C.six_overlap_weight G hq
      rw [hl] at h
      have hd := single_le_sum (f := dirOverlap G q) (fun _ _ => Nat.zero_le _) hb
      change dirOverlap G q b ≤ overlapWeight G q at hd
      omega
  have hB : dirOverlap G q b = 2 := by
    change (∑ x ∈ S, (nbr G S x).card) = 2
    rw [← adjPairs_card G,he,card_pair (fun he => R.adj_seven.ne (congrArg Prod.fst he))]
  have hz (v : V) (hv : v ∈ layer G q 1) (hne : b ≠ v) : dirOverlap G q v = 0 := by
    have hsub : ({b,v} : Finset V) ⊆ layer G q 1 := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨hb,hv⟩
    have h := sum_le_sum_of_subset_of_nonneg hsub (f := dirOverlap G q) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (notMem_singleton.mpr hne),sum_singleton] at h
    change dirOverlap G q b + dirOverlap G q v ≤ overlapWeight G q at h
    rw [C.six_overlap_weight G hq,hl] at h
    omega
  constructor
  · intro hn
    obtain ⟨v,hvx,hvy⟩ := Finset.not_disjoint_iff.mp hn
    have hv := (mem_filter.mp hvx).1
    have hev : v = b := by
      by_contra hn
      exact (no_common_when_overlap_zero G (hz v hv (fun h => hn h.symm)) hx hy hxy hvx) hvy
    subst v
    have memE : (x,y) ∈ adjPairs G S S := (mem_adjPairs G).mpr
      ⟨mem_filter.mpr ⟨hx,hvx⟩,mem_filter.mpr ⟨hy,hvy⟩,hxy⟩
    rw [he,mem_insert,mem_singleton] at memE
    rcases memE with he | he
    · exact Or.inl ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
    · exact Or.inr ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact Finset.not_disjoint_iff.mpr ⟨b,(mem_filter.mp huB).2,(mem_filter.mp hyB).2⟩
    · exact Finset.not_disjoint_iff.mpr ⟨b,(mem_filter.mp hyB).2,(mem_filter.mp huB).2⟩

private structure ReducedOuterData (q : V) where
  lostTriple : Finset V
  lostPair : Finset V
  triple_card : lostTriple.card = (sevenNeighbors G q).card
  pair_card : lostPair.card = (sevenNeighbors G q).card
  triple_profile : ∀ x ∈ lostTriple, x ∈ outer G q ∧ aCount G q x = 2 ∧
    extraCount G q x = 1 ∧ (dupDirs G q x).card = 0 ∧ (directions G q x).card = 3
  pair_profile : ∀ x ∈ lostPair, x ∈ outer G q ∧ aCount G q x = 2 ∧
    extraCount G q x = 0 ∧ (dupDirs G q x).card = 0 ∧ (directions G q x).card = 2
  pair_avoids_six : ∀ x ∈ lostPair, Disjoint (directions G q x) (sixDirs G q)
  degree : ∀ x ∈ outer G q,
    reducedDegree G q x + (if x ∈ lostTriple then 1 else 0) +
      (if x ∈ lostPair then 1 else 0) = bCount G q x

private lemma Model208.reduced_no_seven (C : Model208 G) {q : V} (hq : q ∈ sixRoots G)
    (hl : (sevenNeighbors G q).card = 0) : Nonempty (ReducedOuterData G q) := by
  have hz := C.six_overlap_weight G hq
  rw [hl,mul_zero] at hz
  refine ⟨⟨∅,∅,by simp [hl],by simp [hl],by simp,by simp,by simp,?_⟩⟩
  intro x hx
  simp only [notMem_empty,ite_false,add_zero]
  have he : nbr (reducedOuterGraph G q) (outer G q) x = nbr G (outer G q) x := by
    ext y
    rw [mem_nbr (reducedOuterGraph G q),mem_nbr G]
    change (y ∈ _ ∧ G.Adj x y ∧ Disjoint (directions G q x) (directions G q y)) ↔ _
    exact ⟨fun ⟨hy,ha,_⟩ => ⟨hy,ha⟩,
      fun ⟨hy,ha⟩ => ⟨hy,ha,disjoint_of_zero_overlap G hz hx hy ha⟩⟩
  exact congrArg card he

private lemma Model208.reduced_one_seven (C : Model208 G) {q u t : V}
    (hq : q ∈ sixRoots G) (hl : (sevenNeighbors G q).card = 1)
    (R : SevenSixHalf G q u t) (hU : u ∈ sevenNeighbors G (opposite G q)) :
    ∃ D : ReducedOuterData G q, D.lostTriple = {u} ∧ D.lostPair = {R.otherSeven} := by
  let w := R.otherSeven
  have hQ := C.extraCount_eq_ite G hq u
  have hsu : G.Adj (opposite G q) u := (layer_one_adj G).mp (mem_filter.mp hU).1
  have hQ₁ : extraCount G q u = 1 := by rw [hQ,ite_eq_left hsu]
  have hu₇ := (mem_filter.mp hU).2
  have hw₇ : 0 < within G w 3 := by
    change 0 < within G R.otherSeven 3
    rw [← R.cycle_first]
    exact C.cycle7_h_at G R.cycle 1
  have hdu := C.dup_eq_zero_of_not_six G (u := q) (C.not_six_of_seven G (show 0 < within G u 3 by omega))
  have hdw := C.dup_eq_zero_of_not_six G (u := q) (C.not_six_of_seven G hw₇)
  have hAu : (directions G q u).card = 3 := by
    rw [R.shape.dirs,card_insert_of_notMem (mem_sdiff.mp R.shape.present_outside).2,C.sixDirs_card G hq]
  have hAw : (directions G q w).card = 2 := by
    change (directions G q R.otherSeven).card = 2
    rw [R.dir_seven,card_pair R.shape.different]
  have hQ₂ : extraCount G q w = 0 := by
    have hn : ¬ G.Adj (opposite G q) w := fun h =>
      within_zero_adj G (C.shallow G (adj_active G R.adj_seven)).1
        ((layer_one_adj G).mpr hsu.symm) ((layer_one_adj G).mpr R.adj_seven) h
    rw [C.extraCount_eq_ite G hq w,ite_eq_right hn]
  have hu₀ : u ∈ outer G q ∧ aCount G q u = 2 ∧ extraCount G q u = 1 ∧
      (dupDirs G q u).card = 0 ∧ (directions G q u).card = 3 :=
    ⟨R.first_outer,R.parent_first,hQ₁,hdu,hAu⟩
  have hw₀ : w ∈ outer G q ∧ aCount G q w = 2 ∧ extraCount G q w = 0 ∧
      (dupDirs G q w).card = 0 ∧ (directions G q w).card = 2 :=
    ⟨R.seven_outer,R.parent_seven,hQ₂,hdw,hAw⟩
  have hn : u ≠ w := R.adj_seven.ne
  have he (x : V) (hx : x ∈ outer G q) :
      nbr (reducedOuterGraph G q) (outer G q) x =
        (nbr G (outer G q) x).filter (fun y => ¬ ((x=u ∧ y=w) ∨ (x=w ∧ y=u))) := by
    ext y
    rw [mem_nbr (reducedOuterGraph G q),mem_filter,mem_nbr G]
    change (y ∈ _ ∧ G.Adj x y ∧ Disjoint (directions G q x) (directions G q y)) ↔ _
    constructor
    · rintro ⟨hy,hxy,hd⟩
      exact ⟨⟨hy,hxy⟩,fun h => ((C.only_overlap G hq hl R hx hy hxy).mpr h) hd⟩
    · rintro ⟨⟨hy,hxy⟩,hn⟩
      refine ⟨hy,hxy,?_⟩
      by_contra h
      exact hn ((C.only_overlap G hq hl R hx hy hxy).mp h)
  have degree (x : V) (hx : x ∈ outer G q) :
      reducedDegree G q x + (if x ∈ ({u} : Finset V) then 1 else 0) +
        (if x ∈ ({w} : Finset V) then 1 else 0) = bCount G q x := by
    change (nbr (reducedOuterGraph G q) (outer G q) x).card + _ + _ = _
    rw [he x hx]
    by_cases hu : x = u
    · subst x
      simp only [mem_singleton,eq_self,ite_true,hn,ite_false,add_zero,true_and,false_and,or_false]
      rw [filter_ne',card_erase_of_mem ((mem_nbr G).mpr ⟨R.seven_outer,R.adj_seven⟩)]
      have h : w ∈ nbr G (outer G q) u := (mem_nbr G).mpr ⟨R.seven_outer,R.adj_seven⟩
      have hp := card_pos.mpr ⟨w,h⟩
      change (nbr G (outer G q) u).card - 1 + 1 = (nbr G (outer G q) u).card
      omega
    · by_cases hw : x = w
      · subst x
        have hne : w ≠ u := hn.symm
        simp only [mem_singleton,hne,ite_false,eq_self,ite_true,add_zero,true_and,false_and,false_or]
        rw [filter_ne',card_erase_of_mem ((mem_nbr G).mpr ⟨R.first_outer,R.adj_seven.symm⟩)]
        have h : u ∈ nbr G (outer G q) w := (mem_nbr G).mpr ⟨R.first_outer,R.adj_seven.symm⟩
        have hp := card_pos.mpr ⟨u,h⟩
        change (nbr G (outer G q) w).card - 1 + 1 = (nbr G (outer G q) w).card
        omega
      · simp [hu,hw,bCount]
  let D : ReducedOuterData G q := ⟨{u},{w},by rw [card_singleton,hl],by rw [card_singleton,hl],
    (fun x hx => by rw [mem_singleton] at hx; exact hx.symm ▸ hu₀),
    (fun x hx => by rw [mem_singleton] at hx; exact hx.symm ▸ hw₀),
    (fun x hx => by
      rw [mem_singleton] at hx
      subst x
      change Disjoint (directions G q R.otherSeven) (sixDirs G q)
      rw [R.dir_seven]
      apply Finset.disjoint_left.mpr
      intro v hv
      rw [mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact (mem_sdiff.mp R.shape.present_outside).2
      · exact (mem_sdiff.mp R.shape.absent_outside).2),degree⟩
  exact ⟨D,rfl,rfl⟩

private lemma Model208.reduced_available (C : Model208 G) {q : V} (hq : q ∈ sixRoots G) :
    Nonempty (ReducedOuterData G q) := by
  by_cases hl : (sevenNeighbors G q).card = 0
  · exact C.reduced_no_seven G hq hl
  have hle := C.sevenNeighbors_card_le_one G hq
  have h₁ : (sevenNeighbors G q).card = 1 := by omega
  have he := C.sevenNeighbors_opposite_eq G hq
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (sevenNeighbors G (opposite G q)).card by omega)
  obtain ⟨t,_,_,⟨R⟩⟩ := C.attach_at G hq hu
  obtain ⟨D,_,_⟩ := C.reduced_one_seven G hq h₁ R hu
  exact ⟨D⟩

private lemma Model208.six_paths_le_four (C : Model208 G) {q x : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ outer G q) : outerPaths G q x ≤ 4 := by
  let U := outer G q
  let Q := extraCount G q
  let b := bCount G q
  have hu := (mem_filter.mp hq).1
  have hP := C.outer_paths G hu x hx
  change outerPaths G q x = aCount G q x + Q x at hP
  have hQ : Q x ≤ 1 := C.extraCount_le_one G hq x
  have hAB := outer_ab G C.regular hx
  change aCount G q x + b x = 4 at hAB
  by_contra! h
  have ha : aCount G q x = 4 := by omega
  have hq₁ : Q x = 1 := by omega
  have hb : b x = 0 := by omega
  have hQtot := C.sum_extra_paths_bound G q
  rw [C.double_singleton G hq,card_singleton] at hQtot
  have hQtot' : (∑ y ∈ U, Q y) ≤ 2 := by
    have hQtot := C.sum_extra_paths_bound G q
    have hcard : (doubleThird G q).card = 1 := by rw [C.double_singleton G hq,card_singleton]
    change (∑ y ∈ U, Q y) ≤ 2*(doubleThird G q).card at hQtot
    omega
  have hweight : (∑ y ∈ U, Q y*b y) + 3 ≤ 3*(∑ y ∈ U, Q y) := by
    rw [mul_sum,← sum_erase_add U (fun y => Q y*b y) hx,
      ← sum_erase_add U (fun y => 3*Q y) hx,hq₁,hb]
    have he := sum_le_sum (s := U.erase x) (fun y hy =>
      C.extra_path_weight_bound G (mem_erase.mp hy).2)
    change (∑ y ∈ U.erase x, Q y*b y) ≤ ∑ y ∈ U.erase x, 3*Q y at he
    omega
  have hD : 4 ≤ ∑ y ∈ U, sqDef G q y := by
    have hsq : sqDef G q x = 4 := by
      unfold sqDef
      rw [ha,show bCount G q x = 0 from hb]
    exact hsq.symm.le.trans (single_le_sum (fun _ _ => Nat.zero_le _) hx)
  have he := C.six_defect_equation G hq
  rw [← C.extra_weight G hq] at he
  change (∑ y ∈ U, sqDef G q y) + dupWeight G q + (sevenNeighbors G q).card =
    ∑ y ∈ U, Q y*b y at he
  omega

private lemma Model208.six_no_four_extra (C : Model208 G) {q x : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ outer G q) (hQ : extraCount G q x = 1)
    (hD : (dupDirs G q x).card = 0) : outerPaths G q x ≠ 4 := by
  intro hw
  obtain ⟨R⟩ := C.reduced_available G hq
  have hu := (mem_filter.mp hq).1
  have ha := C.outer_paths G hu x hx
  change outerPaths G q x = aCount G q x + extraCount G q x at ha
  have ha₃ : aCount G q x = 3 := by omega
  have hA := C.paths_eq_directions_add G (x := x) hu
  have hL := C.neighbor_card G hu
  have hFull : directions G q x = layer G q 1 :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hz : reducedDegree G q x = 0 := by
    change (nbr (reducedOuterGraph G q) (outer G q) x).card = 0
    apply card_eq_zero.mpr
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨hy,_,hdis⟩ := (mem_nbr (reducedOuterGraph G q)).mp hy
    obtain ⟨v,hv⟩ := C.directions_nonempty G hu hy
    exact Finset.disjoint_left.mp hdis (hFull.symm ▸ (mem_filter.mp hv).1) hv
  have hn₁ : x ∉ R.lostTriple := fun h => (by
    have := (R.triple_profile x h).2.1
    omega)
  have hn₂ : x ∉ R.lostPair := fun h => (by
    have := (R.pair_profile x h).2.1
    omega)
  have hd := R.degree x hx
  rw [hz,ite_eq_right hn₁,ite_eq_right hn₂] at hd
  have hab := outer_ab G C.regular hx
  omega

private lemma Model208.six_no_four_dup (C : Model208 G) {q x : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ outer G q) (hQ : extraCount G q x = 0)
    (hD : (dupDirs G q x).card = 1) : outerPaths G q x ≠ 4 := by
  intro hw
  have ha := (mem_filter.mp hq).1
  have hx₄ : x ∈ layer G q 4 := C.outer_is_layer4 G ha ▸ hx
  have hq₄ := layer_rev G ha hx₄
  have hQ' : extraCount G x q = 1 := by
    change (nbr G (doubleThird G x) q).card = 1
    rw [← C.dup_rev G hx₄,hD]
  have hxS : x ∈ sixRoots G := by
    apply (mem_sixRoots G).mpr
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < extraCount G x q by omega)
    exact ⟨p,((mem_nbr G).mp hp).1⟩
  have hD' : (dupDirs G x q).card = 0 := by
    rw [C.dup_rev G hq₄]
    exact hQ
  have h := outerPaths_rev G ha hx₄
  have hn := C.six_no_four_extra G hxS (layer4_outer G hq₄) hQ' hD'
  exact hn (h.symm.trans hw)

private lemma Model208.six_mixed_four (C : Model208 G) {q x : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ outer G q) (hQ : extraCount G q x = 1)
    (hD : (dupDirs G q x).card = 1) : outerPaths G q x = 4 := by
  have ha := (mem_filter.mp hq).1
  have hle := C.six_paths_le_four G hq hx
  have h := C.paths_eq_directions_add G (x := x) ha
  have ha' := (C.extraCount_eq_ite G hq x)
  have hqx : G.Adj (opposite G q) x := by
    by_contra hn
    rw [ite_eq_right hn] at ha'
    omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (dupDirs G q x).card by omega)
  have hvL := (mem_filter.mp hv).1
  have hvI : v ∉ sixDirs G q := by
    intro hvI
    have hmem := (dup_mem_iff G hvL).mp hv
    rw [C.no_dup_in_six_direction G hq hvI] at hmem
    exact notMem_empty _ hmem
  have hsub : insert v (sixDirs G q) ⊆ directions G q x :=
    insert_subset_iff.mpr ⟨dup_subset_directions G hv,six_dirs_in_outer G hq hx hqx⟩
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem hvI,C.sixDirs_card G hq] at hcard
  omega

private inductive SixKind
  | single | pair | triple | quadruple | e2 | e3 | d2 | d3 | e4
  deriving DecidableEq

private structure OuterNumbers where
  paths : ℕ
  parents : ℕ
  dirs : ℕ
  extra : ℕ
  dup : ℕ

private def SixKind.numbers : SixKind → OuterNumbers
  | .single => ⟨1,1,1,0,0⟩
  | .pair => ⟨2,2,2,0,0⟩
  | .triple => ⟨3,3,3,0,0⟩
  | .quadruple => ⟨4,4,4,0,0⟩
  | .e2 => ⟨2,1,2,1,0⟩
  | .e3 => ⟨3,2,3,1,0⟩
  | .d2 => ⟨2,2,1,0,1⟩
  | .d3 => ⟨3,3,2,0,1⟩
  | .e4 => ⟨4,3,3,1,1⟩

private def sixKind (q x : V) : SixKind :=
  if extraCount G q x = 1 then
    if (dupDirs G q x).card = 1 then .e4 else if outerPaths G q x = 2 then .e2 else .e3
  else if (dupDirs G q x).card = 1 then
    if outerPaths G q x = 2 then .d2 else .d3
  else
    match outerPaths G q x with
    | 1 => .single
    | 2 => .pair
    | 3 => .triple
    | _ => .quadruple

private def sixOuterNumbers (q x : V) : OuterNumbers :=
  ⟨outerPaths G q x, aCount G q x, (directions G q x).card, extraCount G q x, (dupDirs G q x).card⟩

private lemma Model208.six_kind_numbers (C : Model208 G) {q x : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ outer G q) :
    (sixKind G q x).numbers = sixOuterNumbers G q x := by
  have ha := (mem_filter.mp hq).1
  have hP := C.outer_paths G ha x hx
  change outerPaths G q x = aCount G q x + extraCount G q x at hP
  have hA := C.paths_eq_directions_add G (x := x) ha
  have hQ := C.extraCount_le_one G hq x
  have hD := C.dup_le G (u := q) (x := x)
  have hpos := C.outer_pos G ha hx
  have hDir := card_pos.mpr (C.directions_nonempty G ha hx)
  have hW := C.six_paths_le_four G hq hx
  have hE := C.six_no_four_extra G hq hx
  have hDup := C.six_no_four_dup G hq hx
  have hMix := C.six_mixed_four G hq hx
  have hCases : extraCount G q x = 0 ∨ extraCount G q x = 1 := by omega
  have hDCases : (dupDirs G q x).card = 0 ∨ (dupDirs G q x).card = 1 := by omega
  rcases hCases with hq' | hq' <;> rcases hDCases with hd | hd
  · have hp' : 1 ≤ outerPaths G q x := by omega
    interval_cases hw : outerPaths G q x <;> simp [sixKind,hq',hd,hw,SixKind.numbers,sixOuterNumbers] <;> omega
  · have hn := hDup hq' hd
    have hC : outerPaths G q x = 2 ∨ outerPaths G q x = 3 := by omega
    rcases hC with hw | hw <;> simp [sixKind,hq',hd,hw,SixKind.numbers,sixOuterNumbers] <;> omega
  · have hn := hE hq' hd
    have hC : outerPaths G q x = 2 ∨ outerPaths G q x = 3 := by omega
    rcases hC with hw | hw <;> simp [sixKind,hq',hd,hw,SixKind.numbers,sixOuterNumbers] <;> omega
  · have hw := hMix hq' hd
    simp [sixKind,hq',hd,hw,SixKind.numbers,sixOuterNumbers]
    omega

private def bySixKind (q : V) (S : Finset V) (K : SixKind) : Finset V :=
  S.filter (fun x => sixKind G q x = K)

private abbrev sixCount (q : V) (K : SixKind) :=
  (bySixKind G q (outer G q) K).card

private abbrev sixDirCount (q v : V) (K : SixKind) :=
  (bySixKind G q (dirOuter G q v) K).card

private lemma Model208.kind_fields (C : Model208 G) {q x : V} (hq : q ∈ sixRoots G)
    (hx : x ∈ outer G q) {K : SixKind} (hk : sixKind G q x = K) :
    outerPaths G q x = K.numbers.paths ∧ aCount G q x = K.numbers.parents ∧
    (directions G q x).card = K.numbers.dirs ∧ extraCount G q x = K.numbers.extra ∧
    (dupDirs G q x).card = K.numbers.dup := by
  have h := C.six_kind_numbers G hq hx
  rw [hk] at h
  exact ⟨(congrArg OuterNumbers.paths h).symm,(congrArg OuterNumbers.parents h).symm,
    (congrArg OuterNumbers.dirs h).symm,(congrArg OuterNumbers.extra h).symm,(congrArg OuterNumbers.dup h).symm⟩

private abbrev kindIndicator (q x : V) (K : SixKind) : ℕ := if sixKind G q x = K then 1 else 0

private lemma sum_kindIndicator (q : V) (S : Finset V) (K : SixKind) :
    (∑ x ∈ S, kindIndicator G q x K) = (bySixKind G q S K).card := by
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one]
  rfl

omit [Fintype V] in
private lemma sum_setIndicator (S T : Finset V) :
    (∑ x ∈ S, (if x ∈ T then 1 else 0 : ℕ)) = (S ∩ T).card := by
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one,filter_mem_eq_inter]

private lemma Model208.six_kind_balances (C : Model208 G) {q : V} (hq : q ∈ sixRoots G) :
    sixCount G q .single + sixCount G q .e2 =
      sixCount G q .triple + sixCount G q .d3 + sixCount G q .e4 + 2*sixCount G q .quadruple ∧
    sixCount G q .e2 + sixCount G q .e3 + sixCount G q .e4 = 2 := by
  let U := outer G q
  let I := kindIndicator G q
  have h₁ (x : V) (hx : x ∈ U) :
      aCount G q x + I x .single + I x .e2 =
        2+I x .triple+I x .d3+I x .e4+2*I x .quadruple := by
    have hK := C.six_kind_numbers G hq hx
    have hP := (congrArg OuterNumbers.parents hK).symm
    change aCount G q x = (sixKind G q x).numbers.parents at hP
    cases hk : sixKind G q x <;> simp [I,kindIndicator,hP,hk,SixKind.numbers]
  have h₂ (x : V) (hx : x ∈ U) :
      extraCount G q x = I x .e2 + I x .e3 + I x .e4 := by
    have hK := C.six_kind_numbers G hq hx
    have hQ := (congrArg OuterNumbers.extra hK).symm
    change extraCount G q x = (sixKind G q x).numbers.extra at hQ
    cases hk : sixKind G q x <;> simp [I,kindIndicator,hQ,hk,SixKind.numbers]
  have hsum₁ := sum_congr (s₁ := U) rfl h₁
  simp only [sum_add_distrib,← mul_sum] at hsum₁
  change (∑ x ∈ U, aCount G q x) + (∑ x ∈ U, kindIndicator G q x .single) +
    (∑ x ∈ U, kindIndicator G q x .e2) =
    (∑ _x ∈ U, 2) + (∑ x ∈ U, kindIndicator G q x .triple) + (∑ x ∈ U, kindIndicator G q x .d3) +
      (∑ x ∈ U, kindIndicator G q x .e4) + 2*(∑ x ∈ U, kindIndicator G q x .quadruple) at hsum₁
  rw [sum_kindIndicator G,sum_kindIndicator G,sum_kindIndicator G,sum_kindIndicator G,sum_kindIndicator G,
    sum_kindIndicator G,sum_const,Nat.nsmul_eq_mul] at hsum₁
  obtain ⟨hU,hA,_⟩ := C.six_stats G hq
  change U.card = 52 at hU
  change (∑ x ∈ U, aCount G q x) = 104 at hA
  have hQ : (∑ x ∈ U, extraCount G q x) = 2 := by
    have he (x : V) (_hx : x ∈ U) : extraCount G q x = if G.Adj (opposite G q) x then 1 else 0 :=
      C.extraCount_eq_ite G hq x
    rw [sum_congr rfl he,← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one]
    exact C.extras_card G hq
  have hs₂ := sum_congr (s₁ := U) rfl h₂
  simp only [sum_add_distrib] at hs₂
  change (∑ x ∈ U, extraCount G q x) = (∑ x ∈ U, kindIndicator G q x .e2) +
    (∑ x ∈ U, kindIndicator G q x .e3) + (∑ x ∈ U, kindIndicator G q x .e4) at hs₂
  rw [sum_kindIndicator G,sum_kindIndicator G,sum_kindIndicator G,hQ] at hs₂
  exact ⟨by
    change _ + sixCount G q .single + sixCount G q .e2 =
      U.card*2 + sixCount G q .triple + sixCount G q .d3 + sixCount G q .e4 +
        2*sixCount G q .quadruple at hsum₁
    omega,hs₂.symm⟩

private lemma Model208.reduced_complement (C : Model208 G) {q x y : V}
    (hx : x ∈ outer G q) (hy : y ∈ outer G q) (hxy : (reducedOuterGraph G q).Adj x y) :
    directions G q y = layer G q 1 \ directions G q x := by
  have hc := outer_cover G C.close hx hy hxy.1
  ext v
  rw [mem_sdiff]
  exact ⟨fun hv => ⟨(mem_filter.mp hv).1,fun h => Finset.disjoint_left.mp hxy.2 h hv⟩,
    fun ⟨hv,hn⟩ => (mem_union.mp (hc hv)).resolve_left hn⟩

private lemma Model208.reduced_crossing (C : Model208 G) {q : V}
    (P : Finset V → Prop) [DecidablePred P] :
    (∑ x ∈ (outer G q).filter (fun x => P (directions G q x)), reducedDegree G q x) =
      ∑ x ∈ (outer G q).filter (fun x => P (layer G q 1 \ directions G q x)), reducedDegree G q x := by
  let U := outer G q
  let L := layer G q 1
  let S := U.filter (fun x => P (directions G q x))
  let T := U.filter (fun x => P (L \ directions G q x))
  let J := reducedOuterGraph G q
  have hST (x : V) (hx : x ∈ S) : nbr J T x = nbr J U x := by
    ext y
    simp only [T,mem_nbr,mem_filter]
    constructor
    · tauto
    · rintro ⟨hy,hxy⟩
      have he := C.reduced_complement G hy (mem_filter.mp hx).1 hxy.symm
      exact ⟨⟨hy,he ▸ (mem_filter.mp hx).2⟩,hxy⟩
  have hTS (x : V) (hx : x ∈ T) : nbr J S x = nbr J U x := by
    ext y
    simp only [S,mem_nbr,mem_filter]
    constructor
    · tauto
    · rintro ⟨hy,hxy⟩
      have he := C.reduced_complement G (mem_filter.mp hx).1 hy hxy
      exact ⟨⟨hy,he.symm ▸ (mem_filter.mp hx).2⟩,hxy⟩
  have he := cross_swap J S T
  rw [sum_congr rfl (fun x hx => congrArg card (hST x hx)),
    sum_congr rfl (fun x hx => congrArg card (hTS x hx))] at he
  exact he

private lemma Model208.reduced_degree_sum (C : Model208 G) {q : V} (hq : q ∈ sixRoots G)
    (D : ReducedOuterData G q) :
    (∑ x ∈ outer G q, reducedDegree G q x) + 2*(sevenNeighbors G q).card = 104 := by
  have h := sum_congr (s₁ := outer G q) rfl D.degree
  rw [sum_add_distrib,sum_add_distrib,sum_setIndicator,sum_setIndicator,(C.six_stats G hq).2.2] at h
  have hT : D.lostTriple ⊆ outer G q := fun x hx => (D.triple_profile x hx).1
  have hP : D.lostPair ⊆ outer G q := fun x hx => (D.pair_profile x hx).1
  rw [inter_eq_right.mpr hT,inter_eq_right.mpr hP,D.triple_card,D.pair_card] at h
  omega

private lemma Model208.reduced_direction_degree_sum (C : Model208 G) {q v : V}
    (hq : q ∈ sixRoots G) (D : ReducedOuterData G q) (hv : v ∈ layer G q 1) :
    (∑ x ∈ dirOuter G q v, reducedDegree G q x) + (sevenNeighbors G q).card = 52 := by
  let U := outer G q
  let A := fun x => v ∈ directions G q x
  let S := U.filter A
  let T := U.filter (fun x => ¬ A x)
  have hb : U.filter (fun x => v ∈ layer G q 1 \ directions G q x) = T := by
    ext x
    simp [T,A,hv]
  have he := C.reduced_crossing G (q := q) (fun Q => v ∈ Q)
  rw [hb] at he
  have hS : Disjoint S T := Finset.disjoint_left.mpr (fun x hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2)
  have hU : S ∪ T = U := by
    ext x
    simp only [S,T,mem_union,mem_filter]
    tauto
  have hs := C.reduced_degree_sum G hq D
  change (∑ x ∈ U, reducedDegree G q x) + _ = _ at hs
  rw [← hU,sum_union hS] at hs
  change (∑ x ∈ S, reducedDegree G q x) = ∑ x ∈ T, reducedDegree G q x at he
  change (∑ x ∈ S, reducedDegree G q x) + _ = _
  omega

private lemma Model208.reduced_bykind_dirsize (C : Model208 G) {q : V}
    (hq : q ∈ sixRoots G) {S : Finset V} (hS : S ⊆ outer G q) (K : SixKind) :
    bySixKind G q (S.filter (fun x => (directions G q x).card = K.numbers.dirs)) K =
      bySixKind G q S K := by
  ext x
  simp only [bySixKind,mem_filter]
  constructor
  · tauto
  · rintro ⟨hx,hK⟩
    exact ⟨⟨hx,(C.kind_fields G hq (hS hx) hK).2.2.1⟩,hK⟩

private lemma Model208.reduced_singles (C : Model208 G) {q : V} (hq : q ∈ sixRoots G)
    (D : ReducedOuterData G q) {S : Finset V}
    (hS : S ⊆ outer G q) (hs : ∀ x ∈ S, (directions G q x).card = 1) :
    (∑ x ∈ S, reducedDegree G q x) =
      3*(bySixKind G q S .single).card + 2*(bySixKind G q S .d2).card := by
  have hp (x : V) (hx : x ∈ S) :
      reducedDegree G q x = 3*kindIndicator G q x .single + 2*kindIndicator G q x .d2 := by
    have ho := hS hx
    have hfield := C.six_kind_numbers G hq ho
    have hA := (congrArg OuterNumbers.dirs hfield).symm
    have ha := (congrArg OuterNumbers.parents hfield).symm
    change (directions G q x).card = (sixKind G q x).numbers.dirs at hA
    change aCount G q x = (sixKind G q x).numbers.parents at ha
    have hsize := hs x hx
    have hB := outer_ab G C.regular ho
    have hl : x ∉ D.lostTriple := fun h => by have := (D.triple_profile x h).2.2.2.2; omega
    have hL : x ∉ D.lostPair := fun h => by have := (D.pair_profile x h).2.2.2.2; omega
    have hdeg := D.degree x ho
    simp only [hl,hL,ite_false,add_zero] at hdeg
    cases hk : sixKind G q x <;> simp [kindIndicator,hk,SixKind.numbers] at hA ha ⊢ <;> omega
  have h := sum_congr (s₁ := S) rfl hp
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_kindIndicator G,sum_kindIndicator G] at h
  exact h

private lemma Model208.reduced_triples (C : Model208 G) {q : V} (hq : q ∈ sixRoots G)
    (D : ReducedOuterData G q) {S : Finset V}
    (hS : S ⊆ outer G q) (hs : ∀ x ∈ S, (directions G q x).card = 3) :
    (∑ x ∈ S, reducedDegree G q x) + (S ∩ D.lostTriple).card =
      (bySixKind G q S .triple).card + 2*(bySixKind G q S .e3).card + (bySixKind G q S .e4).card := by
  have hp (x : V) (hx : x ∈ S) :
      reducedDegree G q x + (if x ∈ D.lostTriple then 1 else 0) =
        kindIndicator G q x .triple + 2*kindIndicator G q x .e3 + kindIndicator G q x .e4 := by
    have ho := hS hx
    have hfield := C.six_kind_numbers G hq ho
    have hA := (congrArg OuterNumbers.dirs hfield).symm
    have ha := (congrArg OuterNumbers.parents hfield).symm
    change (directions G q x).card = (sixKind G q x).numbers.dirs at hA
    change aCount G q x = (sixKind G q x).numbers.parents at ha
    have hsize := hs x hx
    have hB := outer_ab G C.regular ho
    have hL : x ∉ D.lostPair := fun h => by have := (D.pair_profile x h).2.2.2.2; omega
    have hdeg := D.degree x ho
    simp only [hL,ite_false,add_zero] at hdeg
    cases hk : sixKind G q x <;> simp [kindIndicator,hk,SixKind.numbers] at hA ha ⊢ <;> omega
  have h := sum_congr (s₁ := S) rfl hp
  rw [sum_add_distrib,sum_setIndicator,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_kindIndicator G,sum_kindIndicator G,sum_kindIndicator G] at h
  exact h

private lemma Model208.reduced_triplet_complement (C : Model208 G) {q : V} (hq : q ∈ sixRoots G)
    (x : V) : (layer G q 1 \ directions G q x).card = 1 ↔ (directions G q x).card = 3 := by
  have hsub : directions G q x ⊆ layer G q 1 := filter_subset _ _
  rw [card_sdiff_of_subset hsub,C.neighbor_card G (mem_filter.mp hq).1]
  omega

private lemma Model208.reduced_one_three_total (C : Model208 G) {q : V} (hq : q ∈ sixRoots G)
    (D : ReducedOuterData G q) :
    3*sixCount G q .single + 2*sixCount G q .d2 + (sevenNeighbors G q).card =
      sixCount G q .triple + 2*sixCount G q .e3 + sixCount G q .e4 := by
  let U := outer G q
  let S := U.filter (fun x => (directions G q x).card = 1)
  let T := U.filter (fun x => (directions G q x).card = 3)
  have he := C.reduced_crossing G (q := q) (fun Q => Q.card = 1)
  have hT : U.filter (fun x => (layer G q 1 \ directions G q x).card = 1) = T := by
    ext x
    simp [T,C.reduced_triplet_complement G hq x]
  rw [hT] at he
  change (∑ x ∈ S, reducedDegree G q x) = _ at he
  have hS' := C.reduced_singles G hq D (filter_subset _ _ : S ⊆ U) (fun x hx => (mem_filter.mp hx).2)
  have hT' := C.reduced_triples G hq D (filter_subset _ _ : T ⊆ U) (fun x hx => (mem_filter.mp hx).2)
  rw [show bySixKind G q S .single = bySixKind G q U .single from
      C.reduced_bykind_dirsize G hq Subset.rfl .single,
    show bySixKind G q S .d2 = bySixKind G q U .d2 from
      C.reduced_bykind_dirsize G hq Subset.rfl .d2] at hS'
  rw [show bySixKind G q T .triple = bySixKind G q U .triple from
      C.reduced_bykind_dirsize G hq Subset.rfl .triple,
    show bySixKind G q T .e3 = bySixKind G q U .e3 from
      C.reduced_bykind_dirsize G hq Subset.rfl .e3,
    show bySixKind G q T .e4 = bySixKind G q U .e4 from
      C.reduced_bykind_dirsize G hq Subset.rfl .e4] at hT'
  have hl : D.lostTriple ⊆ T := fun x hx =>
    mem_filter.mpr ⟨(D.triple_profile x hx).1,(D.triple_profile x hx).2.2.2.2⟩
  rw [inter_eq_right.mpr hl,D.triple_card,← he,hS'] at hT'
  exact hT'

private def missingKind (q v : V) (K : SixKind) : Finset V :=
  (bySixKind G q (outer G q) K).filter (fun x => v ∉ directions G q x)

private abbrev missCount (q v : V) (K : SixKind) := (missingKind G q v K).card

private abbrev lostDirCount {q : V} (D : ReducedOuterData G q) (v : V) :=
  ((dirOuter G q v) ∩ D.lostTriple).card + ((dirOuter G q v) ∩ D.lostPair).card

private abbrev lostTripleMiss {q : V} (D : ReducedOuterData G q) (v : V) :=
  (D.lostTriple.filter (fun x => v ∉ directions G q x)).card

private lemma six_dir_partition (q v : V) (K : SixKind) :
    sixDirCount G q v K + missCount G q v K = sixCount G q K := by
  have h := card_filter_add_card_filter_not (s := bySixKind G q (outer G q) K)
    (p := fun x => v ∈ directions G q x)
  have he : (bySixKind G q (outer G q) K).filter (fun x => v ∈ directions G q x) =
      bySixKind G q (dirOuter G q v) K := by
    ext x
    simp only [bySixKind,dirOuter,mem_filter]
    tauto
  rw [he] at h
  exact h

private lemma Model208.reduced_one_three_direction (C : Model208 G) {q v : V}
    (hq : q ∈ sixRoots G) (D : ReducedOuterData G q) (hv : v ∈ layer G q 1) :
    3*sixDirCount G q v .single + 2*sixDirCount G q v .d2 + lostTripleMiss G D v +
      sixDirCount G q v .triple + sixDirCount G q v .e4 =
      sixCount G q .triple + 2*missCount G q v .e3 + sixCount G q .e4 := by
  let U := outer G q
  let P := U.filter (fun x => v ∉ directions G q x)
  let S := (dirOuter G q v).filter (fun x => (directions G q x).card = 1)
  let T := P.filter (fun x => (directions G q x).card = 3)
  have he := C.reduced_crossing G (q := q) (fun Q => Q.card = 1 ∧ v ∈ Q)
  have hS : U.filter (fun x => (directions G q x).card = 1 ∧ v ∈ directions G q x) = S := by
    ext x
    simp only [S,dirOuter,mem_filter,U]
    tauto
  have hT : U.filter (fun x => (layer G q 1 \ directions G q x).card = 1 ∧
      v ∈ layer G q 1 \ directions G q x) = T := by
    ext x
    simp only [T,P,mem_filter,C.reduced_triplet_complement G hq,mem_sdiff,hv,true_and]
    tauto
  rw [hS,hT] at he
  have hS' := C.reduced_singles G hq D ((filter_subset _ _ : S ⊆ dirOuter G q v).trans (filter_subset _ _))
    (fun x hx => (mem_filter.mp hx).2)
  have hT' := C.reduced_triples G hq D ((filter_subset _ _ : T ⊆ P).trans (filter_subset _ _))
    (fun x hx => (mem_filter.mp hx).2)
  have hS₁ : bySixKind G q S .single = bySixKind G q (dirOuter G q v) .single :=
    C.reduced_bykind_dirsize G hq (filter_subset _ _) .single
  have hS₂ : bySixKind G q S .d2 = bySixKind G q (dirOuter G q v) .d2 :=
    C.reduced_bykind_dirsize G hq (filter_subset _ _) .d2
  rw [hS₁,hS₂] at hS'
  have hm (K : SixKind) (hK : K.numbers.dirs = 3) :
      bySixKind G q T K = missingKind G q v K := by
    have h := C.reduced_bykind_dirsize G hq (S := P) (filter_subset _ _) K
    rw [hK] at h
    change bySixKind G q T K = bySixKind G q P K at h
    rw [h]
    ext x
    simp only [missingKind,P,bySixKind,mem_filter]
    tauto
  rw [hm .triple rfl,hm .e3 rfl,hm .e4 rfl] at hT'
  have hI : T ∩ D.lostTriple = D.lostTriple.filter (fun x => v ∉ directions G q x) := by
    ext x
    simp only [T,P,mem_inter,mem_filter]
    exact ⟨fun ⟨hx,hL⟩ => ⟨hL,hx.1.2⟩,fun ⟨hL,hv⟩ =>
      ⟨⟨⟨(D.triple_profile x hL).1,hv⟩,(D.triple_profile x hL).2.2.2.2⟩,hL⟩⟩
  rw [← he,hS',hI] at hT'
  change 3*sixDirCount G q v .single + 2*sixDirCount G q v .d2 + lostTripleMiss G D v =
    missCount G q v .triple + 2*missCount G q v .e3 + missCount G q v .e4 at hT'
  have ht := six_dir_partition G q v .triple
  have he := six_dir_partition G q v .e4
  omega

private lemma Model208.reduced_degree_from_kinds (C : Model208 G) {q v : V}
    (hq : q ∈ sixRoots G) (D : ReducedOuterData G q) (hv : v ∈ layer G q 1) :
    52 + lostDirCount G D v +
       sixDirCount G q v .triple + sixDirCount G q v .d3 + sixDirCount G q v .e4 +
       2*sixDirCount G q v .quadruple =
      2*(dirOuter G q v).card + sixDirCount G q v .single + sixDirCount G q v .e2 +
        (sevenNeighbors G q).card := by
  let S := dirOuter G q v
  let I := kindIndicator G q
  have hp (x : V) (hx : x ∈ S) :
      reducedDegree G q x + (if x ∈ D.lostTriple then 1 else 0) +
        (if x ∈ D.lostPair then 1 else 0) +
        I x .triple + I x .d3 + I x .e4 + 2*I x .quadruple =
      2 + I x .single + I x .e2 := by
    have ho := (mem_filter.mp hx).1
    have hK := C.six_kind_numbers G hq ho
    have hA := (congrArg OuterNumbers.parents hK).symm
    change aCount G q x = (sixKind G q x).numbers.parents at hA
    have hb := outer_ab G C.regular ho
    rw [D.degree x ho]
    cases h : sixKind G q x <;> simp [I,kindIndicator,h,SixKind.numbers] at hA ⊢ <;> omega
  have hs := sum_congr (s₁ := S) rfl hp
  simp only [I,sum_add_distrib,← mul_sum,sum_setIndicator,sum_kindIndicator G,
    sum_const,Nat.nsmul_eq_mul] at hs
  change (∑ x ∈ S, reducedDegree G q x) + (S ∩ D.lostTriple).card + (S ∩ D.lostPair).card +
    sixDirCount G q v .triple + sixDirCount G q v .d3 + sixDirCount G q v .e4 +
    2*sixDirCount G q v .quadruple = S.card*2 + sixDirCount G q v .single +
    sixDirCount G q v .e2 at hs
  have he := C.reduced_direction_degree_sum G hq D hv
  change (∑ x ∈ S, reducedDegree G q x) + (sevenNeighbors G q).card = 52 at he
  change 52 + ((S ∩ D.lostTriple).card + (S ∩ D.lostPair).card) +
    sixDirCount G q v .triple + sixDirCount G q v .d3 + sixDirCount G q v .e4 +
      2*sixDirCount G q v .quadruple =
    2*S.card + sixDirCount G q v .single + sixDirCount G q v .e2 + (sevenNeighbors G q).card
  omega

private lemma Model208.extra_kind_dirs (C : Model208 G) {q x : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ outer G q) (ha : extraCount G q x = 1) :
    sixDirs G q ⊆ directions G q x := by
  have ha' := C.extraCount_eq_ite G hq x
  by_cases he : G.Adj (opposite G q) x
  · exact six_dirs_in_outer G hq hx he
  · rw [ite_eq_right he] at ha'
    omega

private lemma Model208.e2_dirs (C : Model208 G) {q x : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ outer G q) (h : sixKind G q x = .e2) :
    directions G q x = sixDirs G q := by
  have hh := C.kind_fields G hq hx h
  symm
  apply eq_of_subset_of_card_le (C.extra_kind_dirs G hq hx hh.2.2.2.1)
  rw [C.sixDirs_card G hq]
  exact hh.2.2.1.le

private lemma Model208.d2_dirs (C : Model208 G) {q x : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ outer G q) (h : sixKind G q x = .d2) :
    directions G q x = dupDirs G q x := by
  have hh := C.kind_fields G hq hx h
  symm
  apply eq_of_subset_of_card_le (dup_subset_directions G)
  rw [hh.2.2.2.2,hh.2.2.1]
  rfl

private lemma Model208.e2_dir_count (C : Model208 G) {q v : V} (hq : q ∈ sixRoots G) :
    sixDirCount G q v .e2 = if v ∈ sixDirs G q then sixCount G q .e2 else 0 := by
  let S := bySixKind G q (dirOuter G q v) .e2
  let T := bySixKind G q (outer G q) .e2
  by_cases h : v ∈ sixDirs G q
  · have he : S = T := by
      ext x
      simp only [S,T,bySixKind,dirOuter,mem_filter]
      exact ⟨fun ⟨⟨hx,_⟩,hk⟩ => ⟨hx,hk⟩,fun ⟨hx,hk⟩ =>
        ⟨⟨hx,(C.e2_dirs G hq hx hk).symm ▸ h⟩,hk⟩⟩
    change S.card = _
    rw [he,ite_eq_left h]
  · have he : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by
      obtain ⟨hx,hk⟩ := mem_filter.mp hx
      obtain ⟨hx,hvx⟩ := mem_filter.mp hx
      rw [C.e2_dirs G hq hx hk] at hvx
      exact h hvx)
    change S.card = _
    rw [he,card_empty,ite_eq_right h]

private lemma Model208.quad_dir_count (C : Model208 G) {q v : V} (hq : q ∈ sixRoots G)
    (hv : v ∈ layer G q 1) : sixDirCount G q v .quadruple = sixCount G q .quadruple := by
  have he : bySixKind G q (dirOuter G q v) .quadruple = bySixKind G q (outer G q) .quadruple := by
    ext x
    simp only [bySixKind,dirOuter,mem_filter]
    refine ⟨fun ⟨⟨hx,_⟩,hk⟩ => ⟨hx,hk⟩,?_⟩
    rintro ⟨hx,hk⟩
    have h := (C.kind_fields G hq hx hk).2.2.1
    have hL := C.neighbor_card G (mem_filter.mp hq).1
    have he : directions G q x = layer G q 1 := eq_of_subset_of_card_le (filter_subset _ _)
      (hL.trans h.symm).le
    exact ⟨⟨hx,he.symm ▸ hv⟩,hk⟩
  exact congrArg card he

private abbrev dupDirKind (q v : V) (K : SixKind) := (bySixKind G q (dirDouble G q v) K).card

private lemma Model208.d2_dir_count (C : Model208 G) {q v : V} (hq : q ∈ sixRoots G)
    (hv : v ∈ layer G q 1) : sixDirCount G q v .d2 = dupDirKind G q v .d2 := by
  have h : bySixKind G q (dirOuter G q v) .d2 = bySixKind G q (dirDouble G q v) .d2 := by
    ext x
    simp only [bySixKind,mem_filter]
    constructor
    · rintro ⟨hx,hk⟩
      obtain ⟨hx,hvx⟩ := mem_filter.mp hx
      rw [C.d2_dirs G hq hx hk] at hvx
      exact ⟨(dup_mem_iff G hv).mp hvx,hk⟩
    · rintro ⟨hx,hk⟩
      exact ⟨mem_filter.mpr ⟨layer4_outer G (mem_filter.mp hx).2,
        dup_subset_directions G ((dup_mem_iff G hv).mpr hx)⟩,hk⟩
  exact congrArg card h

private lemma Model208.dup_dir_count (C : Model208 G) {q v : V} (hq : q ∈ sixRoots G)
    (hv : v ∈ layer G q 1) :
    (dirDouble G q v).card = dupDirKind G q v .d2 + dupDirKind G q v .d3 + dupDirKind G q v .e4 := by
  have he (x : V) (hx : x ∈ dirDouble G q v) :
      1 = kindIndicator G q x .d2 + kindIndicator G q x .d3 + kindIndicator G q x .e4 := by
    have hd := C.dup_card_one G hv hx
    have hn := C.six_kind_numbers G hq (layer4_outer G (mem_filter.mp hx).2)
    have h := (congrArg OuterNumbers.dup hn).symm
    change (dupDirs G q x).card = (sixKind G q x).numbers.dup at h
    rw [hd] at h
    cases hk : sixKind G q x <;> simp [kindIndicator,hk,SixKind.numbers] at h ⊢
  have h := sum_congr (s₁ := dirDouble G q v) rfl he
  rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one,
    sum_kindIndicator G,sum_kindIndicator G,sum_kindIndicator G] at h
  exact h

private lemma Model208.six_direction_identity (C : Model208 G) {q v : V}
    (hq : q ∈ sixRoots G) (D : ReducedOuterData G q) (hv : v ∈ layer G q 1) :
    let e : ℕ := if v ∈ sixDirs G q then 1 else 0
    4*sixDirCount G q v .single + 2 + sixCount G q .d3 +
      sixCount G q .e2 * e + lostTripleMiss G D v + (sevenNeighbors G q).card =
      sixCount G q .single + sixCount G q .e2 + 2*e + 2*missCount G q v .e3 +
        sixDirCount G q v .d3 + 2*dupDirKind G q v .d3 + 2*dupDirKind G q v .e4 + lostDirCount G D v := by
  let e : ℕ := if v ∈ sixDirs G q then 1 else 0
  have hb := C.reduced_degree_from_kinds G hq D hv
  have ha := C.reduced_one_three_direction G hq D hv
  have hc := (C.six_kind_balances G hq).1
  have hd := C.direction_total G hv
  change (dirOuter G q v).card + (dirDouble G q v).card + dirLoss G q v + e = 27 at hd
  have hz : dirLoss G q v = 0 := by
    have h := C.dirLoss_le G hv
    have hW := C.double_independent G ((mem_sixRoots G).mp hq)
    omega
  have hD := C.dup_dir_count G hq hv
  have hD₂ := C.d2_dir_count G hq hv
  have hE₂ := C.e2_dir_count G (v := v) hq
  rw [C.quad_dir_count G hq hv] at hb
  change 4*sixDirCount G q v .single + 2 + sixCount G q .d3 + sixCount G q .e2 * e +
    lostTripleMiss G D v + (sevenNeighbors G q).card =
    sixCount G q .single + sixCount G q .e2 + 2*e + 2*missCount G q v .e3 +
      sixDirCount G q v .d3 + 2*dupDirKind G q v .d3 + 2*dupDirKind G q v .e4 + lostDirCount G D v
  by_cases h : v ∈ sixDirs G q
  · have he : e = 1 := ite_eq_left h
    have hE₂' : sixDirCount G q v .e2 = sixCount G q .e2 := by rw [hE₂,ite_eq_left h]
    rw [he,mul_one,mul_one]
    omega
  · have he : e = 0 := ite_eq_right h
    have hE₂' : sixDirCount G q v .e2 = 0 := by rw [hE₂,ite_eq_right h]
    rw [he,mul_zero,mul_zero]
    omega

private lemma sixDirCount_le (q v : V) (K : SixKind) :
    sixDirCount G q v K ≤ sixCount G q K := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩

private lemma Model208.lost_six_counts (C : Model208 G) {q v : V}
    (hq : q ∈ sixRoots G) (D : ReducedOuterData G q) (hv : v ∈ sixDirs G q) :
    lostTripleMiss G D v = 0 ∧ lostDirCount G D v = (sevenNeighbors G q).card := by
  have hT (x : V) (hx : x ∈ D.lostTriple) : v ∈ directions G q x := by
    have h := D.triple_profile x hx
    exact C.extra_kind_dirs G hq h.1 h.2.2.1 hv
  have hP (x : V) (hx : x ∈ D.lostPair) : v ∉ directions G q x :=
    fun h => Finset.disjoint_left.mp (D.pair_avoids_six x hx) h hv
  have h₁ : D.lostTriple.filter (fun x => v ∉ directions G q x) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (mem_filter.mp hx).2 (hT x (mem_filter.mp hx).1)
  have h₂ : dirOuter G q v ∩ D.lostTriple = D.lostTriple := by
    apply inter_eq_right.mpr
    intro x hx
    exact mem_filter.mpr ⟨(D.triple_profile x hx).1,hT x hx⟩
  have h₃ : dirOuter G q v ∩ D.lostPair = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,hP'⟩ := mem_inter.mp hx
    exact hP x hP' (mem_filter.mp hx).2
  change (D.lostTriple.filter (fun x => v ∉ directions G q x)).card = 0 ∧
    (dirOuter G q v ∩ D.lostTriple).card + (dirOuter G q v ∩ D.lostPair).card = _
  simp [h₁,h₂,h₃,D.triple_card]

private lemma Model208.six_inner_eq (C : Model208 G) {q v : V}
    (hq : q ∈ sixRoots G) (D : ReducedOuterData G q) (hv : v ∈ sixDirs G q) :
    4*sixDirCount G q v .single + sixCount G q .d3 =
      sixCount G q .single + sixDirCount G q v .d3 := by
  have h := C.six_direction_identity G hq D (sixDirs_subset G q hv)
  dsimp only at h
  simp only [hv,ite_true,mul_one] at h
  obtain ⟨hT,hD⟩ := C.lost_six_counts G hq D hv
  have hM : missCount G q v .e3 = 0 := by
    change (missingKind G q v .e3).card = 0
    apply card_eq_zero.mpr
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    obtain ⟨hx,hk⟩ := mem_filter.mp hx
    exact hn (C.extra_kind_dirs G hq hx (C.kind_fields G hq hx hk).2.2.2.1 hv)
  have hS : (dirDouble G q v).card = 0 := by rw [C.no_dup_in_six_direction G hq hv,card_empty]
  have hSum := C.dup_dir_count G hq (sixDirs_subset G q hv)
  have h' : 4*sixDirCount G q v .single + 2+sixCount G q .d3+
      sixCount G q .e2+lostTripleMiss G D v+(sevenNeighbors G q).card =
      sixCount G q .single+sixCount G q .e2+2+2*missCount G q v .e3+
      sixDirCount G q v .d3+2*dupDirKind G q v .d3+2*dupDirKind G q v .e4+lostDirCount G D v := h
  omega

private lemma Model208.six_small_counts (C : Model208 G) {q : V} (hq : q ∈ sixRoots G)
    (D : ReducedOuterData G q) :
    sixCount G q .single ≤ 1 ∧ sixCount G q .single ≤ sixCount G q .d3 ∧
    (∀ v ∈ sixDirs G q, sixDirCount G q v .single = 0 ∧
      sixCount G q .d3 = sixCount G q .single + sixDirCount G q v .d3) ∧
    (sixCount G q .single = 0 → sixCount G q .d3 = 0) := by
  let r := sixCount G q .single
  let d := sixCount G q .d3
  have ha := C.six_kind_balances G hq
  have hB := C.reduced_one_three_total G hq D
  obtain ⟨hA,hQ⟩ := ha
  change r+sixCount G q .e2 =
    sixCount G q .triple+d+sixCount G q .e4+2*sixCount G q .quadruple at hA
  change 3*r+2*sixCount G q .d2+(sevenNeighbors G q).card =
    sixCount G q .triple+2*sixCount G q .e3+sixCount G q .e4 at hB
  have hr : r ≤ 2 := by omega
  have hs (v : V) (hv : v ∈ sixDirs G q) :
      sixDirCount G q v .single = 0 ∧ d = r + sixDirCount G q v .d3 := by
    have h := C.six_inner_eq G hq D hv
    have hle := sixDirCount_le G q v .d3
    change _ ≤ d at hle
    change 4*sixDirCount G q v .single+d = r+sixDirCount G q v .d3 at h
    exact ⟨by omega,by omega⟩
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (sixDirs G q).card by rw [C.sixDirs_card G hq]; decide)
  have hrd : r ≤ d := by have := (hs v hv).2; omega
  refine ⟨by omega,hrd,hs,?_⟩
  intro hr0
  change r = 0 at hr0
  by_contra! hd
  change d ≠ 0 at hd
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hd)
  have hmem := hx
  obtain ⟨hx,hk⟩ := mem_filter.mp hx
  have hf := C.kind_fields G hq hx hk
  have hsub : sixDirs G q ⊆ directions G q x := by
    intro w hw
    have h := (hs w hw).2
    have hs : bySixKind G q (dirOuter G q w) .d3 ⊆ bySixKind G q (outer G q) .d3 := by
      intro y hy
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩
    have he := eq_of_subset_of_card_le hs (by
      change d ≤ sixDirCount G q w .d3
      omega)
    have hy : x ∈ bySixKind G q (dirOuter G q w) .d3 := he.symm ▸ hmem
    exact (mem_filter.mp (mem_filter.mp hy).1).2
  have hA : directions G q x = sixDirs G q := by
    symm
    apply eq_of_subset_of_card_le hsub
    rw [C.sixDirs_card G hq]
    exact hf.2.2.1.le
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (dupDirs G q x).card by rw [hf.2.2.2.2]; decide)
  have hw' : w ∈ sixDirs G q := hA ▸ dup_subset_directions G hw
  have hmem := (dup_mem_iff G (sixDirs_subset G q hw')).mp hw
  rw [C.no_dup_in_six_direction G hq hw'] at hmem
  exact notMem_empty _ hmem

private lemma Model208.d3_outside_when_count_one (C : Model208 G) {q x : V} (hq : q ∈ sixRoots G)
    (D : ReducedOuterData G q) (hr : sixCount G q .single = 1) (hc : sixCount G q .d3 = 1)
    (hx : x ∈ outer G q) (hk : sixKind G q x = .d3) :
    directions G q x = layer G q 1 \ sixDirs G q := by
  have h := C.six_small_counts G hq D
  have hsub : directions G q x ⊆ layer G q 1 \ sixDirs G q := by
    intro v hv
    have hv₁ := (mem_filter.mp hv).1
    refine mem_sdiff.mpr ⟨hv₁,?_⟩
    intro hv'
    have hnum := (h.2.2.1 v hv').2
    have hCard : 0 < sixDirCount G q v .d3 :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hv⟩,hk⟩⟩
    omega
  apply eq_of_subset_of_card_le hsub
  rw [card_sdiff_of_subset (sixDirs_subset G q),C.neighbor_card G (mem_filter.mp hq).1,
    C.sixDirs_card G hq,(C.kind_fields G hq hx hk).2.2.1]
  decide

private lemma Model208.dup_outside_card (C : Model208 G) {q v : V}
    (hv : v ∈ layer G q 1 \ sixDirs G q) :
    (dirDouble G q v).card = if v ∈ sixRoots G then 1 else 0 := by
  rw [C.dirDouble_eq G (mem_sdiff.mp hv).1]
  by_cases h : v ∈ sixRoots G
  · have hn : q ∉ sixDirs G v := fun h' => (mem_sdiff.mp hv).2 (C.sixDirs_symm G h h')
    simp [h,hn]
  · simp [h]

private lemma Model208.dupKind_total (C : Model208 G) {q : V} (hq : q ∈ sixRoots G) :
    (∑ v ∈ layer G q 1, (dirDouble G q v).card) =
      sixCount G q .d2 + sixCount G q .d3 + sixCount G q .e4 := by
  rw [← sum_dup_dirs G q]
  have h (x : V) (hx : x ∈ outer G q) : (dupDirs G q x).card =
      kindIndicator G q x .d2 + kindIndicator G q x .d3 + kindIndicator G q x .e4 := by
    have h := (congrArg OuterNumbers.dup (C.six_kind_numbers G hq hx)).symm
    change (dupDirs G q x).card = (sixKind G q x).numbers.dup at h
    cases he : sixKind G q x <;> simp [kindIndicator,h,he,SixKind.numbers]
  rw [sum_congr rfl h,sum_add_distrib,sum_add_distrib,sum_kindIndicator G,sum_kindIndicator G,sum_kindIndicator G]

private lemma Model208.dupKind_total_le_two (C : Model208 G) {q : V} (hq : q ∈ sixRoots G) :
    sixCount G q .d2 + sixCount G q .d3 + sixCount G q .e4 ≤ 2 := by
  have h (v : V) (hv : v ∈ layer G q 1) :
      (dirDouble G q v).card ≤ if v ∉ sixDirs G q then 1 else 0 := by
    by_cases h' : v ∈ sixDirs G q
    · simp [h',C.no_dup_in_six_direction G hq h']
    · simpa only [h',not_false_eq_true,ite_true] using C.dirDouble_le G hv
  have he := sum_le_sum h
  rw [C.dupKind_total G hq,← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one] at he
  have hS : (layer G q 1).filter (fun x => x ∉ sixDirs G q) = layer G q 1 \ sixDirs G q := by
    ext x
    simp
  rw [hS,card_sdiff_of_subset (sixDirs_subset G q),C.neighbor_card G (mem_filter.mp hq).1,
    C.sixDirs_card G hq] at he
  exact he

private lemma six_kind_impossible_of_zero {q x : V} {K : SixKind}
    (hz : sixCount G q K = 0) (hx : x ∈ outer G q) : sixKind G q x ≠ K := by
  intro hk
  exact notMem_empty x (card_eq_zero.mp hz ▸ mem_filter.mpr ⟨hx,hk⟩)

private lemma Model208.kind_with_single_direction (C : Model208 G) {q x : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ outer G q) (hA : (directions G q x).card = 1) :
    sixKind G q x = .single ∨ sixKind G q x = .d2 := by
  have he := (congrArg OuterNumbers.dirs (C.six_kind_numbers G hq hx)).symm
  change (directions G q x).card = (sixKind G q x).numbers.dirs at he
  rw [hA] at he
  cases h : sixKind G q x <;> simp [h,SixKind.numbers] at he ⊢

private lemma Model208.unique_extra_for_seven_neighbor (C : Model208 G) {q b x y : V}
    (hq : q ∈ sixRoots G) (hb : b ∈ sevenNeighbors G q)
    (hx : x ∈ outer G q) (hy : y ∈ outer G q)
    (hQx : extraCount G q x = 1) (hQy : extraCount G q y = 1)
    (hbx : b ∈ directions G q x) (hby : b ∈ directions G q y) : x = y := by
  let s := opposite G q
  have hS := C.opposite_six G hq
  have h₄x : x ∈ layer G q 4 := C.outer_is_layer4 G (mem_filter.mp hq).1 ▸ hx
  have h₄y : y ∈ layer G q 4 := C.outer_is_layer4 G (mem_filter.mp hq).1 ▸ hy
  have hsx : G.Adj s x := by
    have h := C.extraCount_eq_ite G hq x
    by_contra hn
    change ¬ G.Adj (opposite G q) x at hn
    rw [ite_eq_right hn] at h
    omega
  have hsy : G.Adj s y := by
    have h := C.extraCount_eq_ite G hq y
    by_contra hn
    change ¬ G.Adj (opposite G q) y at hn
    rw [ite_eq_right hn] at h
    omega
  have hxS : x ∉ sixDirs G s := fun h =>
    layer_ne G (by decide : (2 : ℕ) ≠ 4)
      (show x ∈ layer G q 2 by
        have h := ((mem_nbr G).mp h).1
        change x ∈ layer G (opposite G (opposite G q)) 2 at h
        rwa [C.opposite_opposite G hq] at h) h₄x rfl
  have hyS : y ∉ sixDirs G s := fun h =>
    layer_ne G (by decide : (2 : ℕ) ≠ 4)
      (show y ∈ layer G q 2 by
        have h := ((mem_nbr G).mp h).1
        change y ∈ layer G (opposite G (opposite G q)) 2 at h
        rwa [C.opposite_opposite G hq] at h) h₄y rfl
  have hbO := C.sevenNeighbors_subset G hq hb
  obtain ⟨hb₁,hb₂⟩ := mem_filter.mp hb
  have hxB := C.extra_dirs_reverse G hq ((layer_one_adj G).mpr hsx) hbO hbx
  have hyB := C.extra_dirs_reverse G hq ((layer_one_adj G).mpr hsy) hbO hby
  obtain ⟨_,hb₄,_,_,_,_,_,hc,hAdj⟩ := C.seven_six_reverse G hb₂ hq ((layer_one_adj G).mp hb₁).symm
  exact C.third_dir_extra_unique G hS (layer4_outer G hb₄) hAdj hc
    (mem_sdiff.mpr ⟨hxB,hxS⟩) (mem_sdiff.mpr ⟨hyB,hyS⟩)

set_option maxHeartbeats 900000 in
private lemma Model208.no_seven_neighbor_of_six (C : Model208 G) {q : V} (hq : q ∈ sixRoots G) :
    (sevenNeighbors G q).card = 0 := by
  by_contra! h
  have hl := C.sevenNeighbors_card_le_one G hq
  have h₁ : (sevenNeighbors G q).card = 1 := by omega
  have hEq := C.sevenNeighbors_opposite_eq G hq
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (sevenNeighbors G (opposite G q)).card by omega)
  obtain ⟨t,ht,hn,⟨R⟩⟩ := C.attach_at G hq hu
  obtain ⟨D,hDT,hDP⟩ := C.reduced_one_seven G hq h₁ R hu
  let b := R.shape.present
  let c := R.shape.absent
  have hbnc : b ≠ c := R.shape.different
  have hb : b ∈ layer G q 1 := (mem_sdiff.mp R.shape.present_outside).1
  have hbW : 0 < within G b 3 := by
    change 0 < within G R.shape.present 3
    rw [← R.cycle_far]
    exact C.cycle7_h_at G R.cycle 4
  have hB : b ∈ sevenNeighbors G q := mem_filter.mpr ⟨hb,by
    have := C.seven_count_cases G ((mem_layer G).mp hb).1
    omega⟩
  have hbNot := C.not_six_of_seven G hbW
  have hs (v : V) (hv : v ∈ layer G q 1) (hnc : c ≠ v) : (dirDouble G q v).card = 0 := by
    have hv' := hv
    rw [R.shape.allDirs,R.shape.dirs,mem_insert,mem_insert] at hv'
    rcases hv' with h | h | h
    · exact (hnc h.symm).elim
    · subst v
      rw [C.dup_outside_card G R.shape.present_outside,ite_eq_right hbNot]
    · rw [C.no_dup_in_six_direction G hq h,card_empty]
  have hsTotal := C.dupKind_total G hq
  have hD₁ : sixCount G q .d2 + sixCount G q .d3 + sixCount G q .e4 ≤ 1 := by
    have he : (∑ v ∈ layer G q 1, (dirDouble G q v).card) = (dirDouble G q c).card := by
      apply sum_eq_single c
      · intro v hv hne
        exact hs v hv hne.symm
      · intro he
        exact (he (mem_sdiff.mp R.shape.absent_outside).1).elim
    have h : (dirDouble G q c).card ≤ 1 := C.dirDouble_le G (mem_sdiff.mp R.shape.absent_outside).1
    omega
  have hd := C.six_small_counts G hq D
  obtain ⟨hA,hQ⟩ := C.six_kind_balances G hq
  have hT := C.reduced_one_three_total G hq D
  have htd : (directions G q t).card = 1 := by rw [R.dir_six,card_singleton]
  have htK := C.kind_with_single_direction G hq R.six_outer htd
  by_cases hr : sixCount G q .single = 0
  · have hD₀ := hd.2.2.2 hr
    have ht' : sixKind G q t = .d2 :=
      htK.resolve_left (six_kind_impossible_of_zero G hr R.six_outer)
    have hDup := (C.kind_fields G hq R.six_outer ht').2.2.2.2
    have ht₄ : t ∈ layer G q 4 := C.outer_is_layer4 G (mem_filter.mp hq).1 ▸ R.six_outer
    have hQ' : extraCount G t q = 1 := by
      change (nbr G (doubleThird G t) q).card = 1
      rw [← C.dup_rev G ht₄]
      exact hDup
    have h := C.extraCount_eq_ite G ht q
    rw [ite_eq_right (fun h => hn h.symm)] at h
    omega
  · have hr₁ : sixCount G q .single = 1 := by omega
    have hD₃ : sixCount G q .d3 = 1 := by omega
    have hD₂ : sixCount G q .d2 = 0 := by omega
    have hE₄ : sixCount G q .e4 = 0 := by omega
    have hE₂ : sixCount G q .e2 = 0 := by omega
    have hE₃ : sixCount G q .e3 = 2 := by omega
    have ht' : sixKind G q t = .single :=
      htK.resolve_right (six_kind_impossible_of_zero G hD₂ R.six_outer)
    have hrB : sixDirCount G q b .single = 0 := by
      have htS : t ∈ bySixKind G q (outer G q) .single := mem_filter.mpr ⟨R.six_outer,ht'⟩
      have hEq : ({t} : Finset V) = bySixKind G q (outer G q) .single :=
        eq_of_subset_of_card_le (singleton_subset_iff.mpr htS) (by rw [card_singleton]; exact hr₁.le)
      apply card_eq_zero.mpr
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hx,hxK⟩ := mem_filter.mp hx
      obtain ⟨hx,hbx⟩ := mem_filter.mp hx
      have hx' : x ∈ ({t} : Finset V) := hEq.symm ▸ mem_filter.mpr ⟨hx,hxK⟩
      rw [mem_singleton] at hx'
      subst x
      rw [R.dir_six,mem_singleton] at hbx
      exact hbnc hbx
    have hD₃B : sixDirCount G q b .d3 = 1 := by
      have ht := sixDirCount_le G q b .d3
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < sixCount G q .d3 by omega)
      obtain ⟨hx,hxK⟩ := mem_filter.mp hx
      have hD' := C.d3_outside_when_count_one G hq D hr₁ hD₃ hx hxK
      have hbx : b ∈ directions G q x := hD'.symm ▸ R.shape.present_outside
      have hpos : 0 < sixDirCount G q b .d3 :=
        card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hbx⟩,hxK⟩⟩
      omega
    have huB : b ∈ directions G q u := by
      change R.shape.present ∈ directions G q u
      rw [R.shape.dirs]
      exact mem_insert_self _ _
    have hwB : b ∈ directions G q R.otherSeven := by
      change R.shape.present ∈ directions G q R.otherSeven
      rw [R.dir_seven]
      exact mem_insert_self _ _
    have hlMiss : lostTripleMiss G D b = 0 := by
      change (D.lostTriple.filter (fun x => b ∉ directions G q x)).card = 0
      rw [hDT]
      simp [filter_singleton,huB]
    have hlDir : lostDirCount G D b = 2 := by
      change (dirOuter G q b ∩ D.lostTriple).card+(dirOuter G q b ∩ D.lostPair).card = 2
      have hU : u ∈ dirOuter G q b := mem_filter.mpr ⟨R.first_outer,huB⟩
      have hW : R.otherSeven ∈ dirOuter G q b := mem_filter.mpr ⟨R.seven_outer,hwB⟩
      rw [hDT,hDP,inter_eq_right.mpr (singleton_subset_iff.mpr hU),
        inter_eq_right.mpr (singleton_subset_iff.mpr hW),card_singleton,card_singleton]
    have hb₀ : (dirDouble G q b).card = 0 := by
      rw [C.dup_outside_card G R.shape.present_outside,ite_eq_right hbNot]
    have hbDup := C.dup_dir_count G hq hb
    have hm := C.six_direction_identity G hq D hb
    have hbOutside : b ∉ sixDirs G q := (mem_sdiff.mp R.shape.present_outside).2
    dsimp only at hm
    simp only [hbOutside,ite_false,mul_zero] at hm
    have hm' : missCount G q b .e3 = 0 := by omega
    obtain ⟨x,y,hxy,hset⟩ := card_eq_two.mp hE₃
    have hx : x ∈ bySixKind G q (outer G q) .e3 := by rw [hset]; exact mem_insert_self _ _
    have hy : y ∈ bySixKind G q (outer G q) .e3 := by rw [hset]; exact mem_insert_of_mem (mem_singleton_self _)
    have hMiss (z : V) (hz : z ∈ bySixKind G q (outer G q) .e3) : b ∈ directions G q z := by
      by_contra h
      have hm : z ∈ missingKind G q b .e3 := mem_filter.mpr ⟨hz,h⟩
      exact notMem_empty z (card_eq_zero.mp hm' ▸ hm)
    have hx' := C.kind_fields G hq (mem_filter.mp hx).1 (mem_filter.mp hx).2
    have hy' := C.kind_fields G hq (mem_filter.mp hy).1 (mem_filter.mp hy).2
    exact hxy (C.unique_extra_for_seven_neighbor G hq hB (mem_filter.mp hx).1 (mem_filter.mp hy).1
      hx'.2.2.2.1 hy'.2.2.2.1 (hMiss x hx) (hMiss y hy))

private lemma Model208.no_seven_with_six (C : Model208 G) (six : Nonempty (Cycle6 G)) :
    IsEmpty (Cycle7 G) := by
  obtain ⟨e⟩ := six
  refine ⟨fun c => ?_⟩
  have h0 := C.cycle7_h_positive G c
  have he := C.cycle6_mem G e 0
  have hStep {u v : V} (huv : G.Adj u v) (hp : 0 < within G u 3) : 0 < within G v 3 := by
    have hu := adj_active G huv
    have hW : within G u 3 = 2 := by have := C.seven_count_cases G hu; omega
    by_cases hs : v ∈ sixRoots G
    · have h := C.no_seven_neighbor_of_six G hs
      have hm : u ∈ sevenNeighbors G v := mem_filter.mpr ⟨(layer_one_adj G).mpr huv.symm,hW⟩
      exact (notMem_empty _ (card_eq_zero.mp h ▸ hm)).elim
    · exact C.nonSix_neighbor_seven_positive G ((layer_one_adj G).mpr huv) hW hs
  have hWalk {u v : V} (p : G.Walk u v) : 0 < within G u 3 → 0 < within G v 3 := by
    induction p with
    | nil => exact id
    | cons ha _ ih => exact fun h => ih (hStep ha h)
  obtain ⟨p⟩ := C.active_reachable G (adj_active G (c.2.2 0)) (mem_filter.mp he).1
  exact C.not_six_of_seven G (hWalk p h0) he

/-! ### Six-cycle roots after excluding seven-cycles -/

private structure SixProfileI (q : V) : Prop where
  single_zero : sixCount G q .single = 0
  e2_two : sixCount G q .e2 = 2
  e3_zero : sixCount G q .e3 = 0
  d3_zero : sixCount G q .d3 = 0
  e4_zero : sixCount G q .e4 = 0

private structure SixProfileII (q : V) : Prop where
  e3_two : sixCount G q .e3 = 2
  d2_two : sixCount G q .d2 = 2
  d3_zero : sixCount G q .d3 = 0
  e4_zero : sixCount G q .e4 = 0
  parents_two : ∀ x ∈ outer G q, aCount G q x = 2

private structure SixProfileIII (q : V) : Prop where
  e2_one : sixCount G q .e2 = 1
  d3_one : sixCount G q .d3 = 1
  e4_zero : sixCount G q .e4 = 0
  misses_six : ∀ v ∈ layer G q 1 \ sixDirs G q, v ∈ sixRoots G →
    ∀ x ∈ outer G q, sixKind G q x = .e3 → v ∉ directions G q x

private lemma Model208.six_direction_no_loss (C : Model208 G) {q v : V}
    (hq : q ∈ sixRoots G) (D : ReducedOuterData G q) (hv : v ∈ layer G q 1 \ sixDirs G q) :
    4*sixDirCount G q v .single + 2 + sixCount G q .d3 =
      sixCount G q .single + sixCount G q .e2 + 2*missCount G q v .e3 +
        sixDirCount G q v .d3 + 2*dupDirKind G q v .d3 + 2*dupDirKind G q v .e4 := by
  have h := C.six_direction_identity G hq D (mem_sdiff.mp hv).1
  dsimp only at h
  have hz := C.no_seven_neighbor_of_six G hq
  have hT : D.lostTriple = ∅ := card_eq_zero.mp (D.triple_card.trans hz)
  have hP : D.lostPair = ∅ := card_eq_zero.mp (D.pair_card.trans hz)
  change 4*sixDirCount G q v .single + 2 + sixCount G q .d3 +
    sixCount G q .e2 * (if v ∈ sixDirs G q then 1 else 0) +
    (D.lostTriple.filter (fun x => v ∉ directions G q x)).card + (sevenNeighbors G q).card =
    sixCount G q .single+sixCount G q .e2+2*(if v ∈ sixDirs G q then 1 else 0) +
    2*missCount G q v .e3+sixDirCount G q v .d3+2*dupDirKind G q v .d3+
    2*dupDirKind G q v .e4+((dirOuter G q v ∩ D.lostTriple).card+(dirOuter G q v ∩ D.lostPair).card) at h
  simp only [hT,hP,hz,(mem_sdiff.mp hv).2,ite_false,mul_zero,filter_empty,card_empty,
    inter_empty,add_zero] at h
  exact h

private lemma dupDirKind_le {q v : V}
    (K : SixKind) : dupDirKind G q v K ≤ sixCount G q K := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨layer4_outer G (mem_filter.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩

set_option maxHeartbeats 800000 in
private lemma Model208.six_profiles (C : Model208 G) {q : V} (hq : q ∈ sixRoots G) :
    SixProfileI G q ∨ SixProfileII G q ∨ SixProfileIII G q := by
  obtain ⟨D⟩ := C.reduced_available G hq
  let n := sixCount G q
  have hs := C.six_small_counts G hq D
  obtain ⟨hA,hQ⟩ := C.six_kind_balances G hq
  have he := C.reduced_one_three_total G hq D
  have hz := C.no_seven_neighbor_of_six G hq
  rw [hz,add_zero] at he
  have hD := C.dupKind_total_le_two G hq
  change n .single + n .e2 = n .triple + n .d3 + n .e4 + 2*n .quadruple at hA
  change n .e2 + n .e3 + n .e4 = 2 at hQ
  change 3*n .single + 2*n .d2 = n .triple + 2*n .e3 + n .e4 at he
  change n .d2 + n .d3 + n .e4 ≤ 2 at hD
  have hR : n .single ≤ 1 := hs.1
  have hR₃ : n .single ≤ n .d3 := hs.2.1
  by_cases hr : n .single = 0
  · have hd : n .d3 = 0 := hs.2.2.2 hr
    have hvn : (layer G q 1 \ sixDirs G q).card = 2 := by
      rw [card_sdiff_of_subset (sixDirs_subset G q),C.neighbor_card G (mem_filter.mp hq).1,
        C.sixDirs_card G hq]
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (layer G q 1 \ sixDirs G q).card by omega)
    have hdir := C.six_direction_no_loss G hq D hv
    change 4*sixDirCount G q v .single+2+n .d3 =
      n .single+n .e2+2*missCount G q v .e3+sixDirCount G q v .d3 +
      2*dupDirKind G q v .d3+2*dupDirKind G q v .e4 at hdir
    have hvD : sixDirCount G q v .d3 ≤ n .d3 := sixDirCount_le G q v .d3
    have hE : n .e2 = 0 ∨ n .e2 = 2 := by omega
    rcases hE with hE | hE
    · have hE₃ : n .e3 = 2 := by omega
      have hD₂ : n .d2 = 2 := by omega
      have hE₄ : n .e4 = 0 := by omega
      have hF : n .quadruple = 0 := by omega
      have hT : n .triple = 0 := by omega
      refine Or.inr (Or.inl ⟨hE₃,hD₂,hd,hE₄,?_⟩)
      intro x hx
      have e := C.six_kind_numbers G hq hx
      have hp := (congrArg OuterNumbers.parents e).symm
      change aCount G q x = (sixKind G q x).numbers.parents at hp
      have h₁ := six_kind_impossible_of_zero G hr hx
      have h₂ := six_kind_impossible_of_zero G hE hx
      have h₃ := six_kind_impossible_of_zero G hT hx
      have h₄ := six_kind_impossible_of_zero G hF hx
      have h₅ := six_kind_impossible_of_zero G hE₄ hx
      have h₆ := six_kind_impossible_of_zero G hd hx
      cases hk : sixKind G q x <;>
        simp [hk,SixKind.numbers] at hp h₁ h₂ h₃ h₄ h₅ h₆ ⊢ <;> exact hp
    · exact Or.inl ⟨hr,hE,by change n .e3 = 0; omega,hd,by change n .e4 = 0; omega⟩
  · have hr₁ : n .single = 1 := by omega
    have hd₃ : n .d3 = 1 := by omega
    have he₂ : n .e2 = 1 := by omega
    have he₃ : n .e3 = 1 := by omega
    have he₄ : n .e4 = 0 := by omega
    have hd₂ : n .d2 = 0 := by omega
    refine Or.inr (Or.inr ⟨he₂,hd₃,he₄,?_⟩)
    intro v hv hv₆ x hx hxK
    have hs : (dirDouble G q v).card = 1 := by rw [C.dup_outside_card G hv,ite_eq_left hv₆]
    have hS := C.dup_dir_count G hq (mem_sdiff.mp hv).1
    have hs₂ : dupDirKind G q v .d2 ≤ n .d2 := dupDirKind_le G .d2
    have hs₄ : dupDirKind G q v .e4 ≤ n .e4 := dupDirKind_le G .e4
    have hs₃ : dupDirKind G q v .d3 = 1 := by omega
    have hDir := C.six_direction_no_loss G hq D hv
    change 4*sixDirCount G q v .single+2+n .d3 =
      n .single+n .e2+2*missCount G q v .e3+sixDirCount G q v .d3 +
      2*dupDirKind G q v .d3+2*dupDirKind G q v .e4 at hDir
    have hV : sixDirCount G q v .d3 = 1 := by
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < n .d3 by omega)
      obtain ⟨hz,hk⟩ := mem_filter.mp hz
      have hz' := C.d3_outside_when_count_one G hq D hr₁ hd₃ hz hk
      have hv' : v ∈ directions G q z := hz'.symm ▸ hv
      have hp : 0 < sixDirCount G q v .d3 :=
        card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨hz,hv'⟩,hk⟩⟩
      have hle : sixDirCount G q v .d3 ≤ n .d3 := sixDirCount_le G q v .d3
      omega
    have hP := six_dir_partition G q v .e3
    change sixDirCount G q v .e3 + missCount G q v .e3 = n .e3 at hP
    have hm : missCount G q v .e3 = 1 := by omega
    intro hv'
    have hPos : 0 < sixDirCount G q v .e3 :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hv'⟩,hxK⟩⟩
    omega

private lemma Model208.e4_absent (C : Model208 G) {q : V} (hq : q ∈ sixRoots G) :
    sixCount G q .e4 = 0 := by
  rcases C.six_profiles G hq with h | h | h
  · exact h.e4_zero
  · exact h.e4_zero
  · exact h.e4_zero

private lemma Model208.extra_adj (C : Model208 G) {q x : V}
    (hq : q ∈ sixRoots G) (hQ : extraCount G q x = 1) : G.Adj (opposite G q) x := by
  have h := C.extraCount_eq_ite G hq x
  by_contra h'
  rw [ite_eq_right h'] at h
  omega

private lemma Model208.e3_has_extra_direction (C : Model208 G) {q x : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ outer G q) (hk : sixKind G q x = .e3) :
    ∃ v ∈ layer G q 1 \ sixDirs G q, v ∈ directions G q x := by
  have hf := C.kind_fields G hq hx hk
  have hi := C.extra_kind_dirs G hq hx hf.2.2.2.1
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (directions G q x \ sixDirs G q).card by
    rw [card_sdiff_of_subset hi,hf.2.2.1,C.sixDirs_card G hq]
    decide)
  obtain ⟨hA,hI⟩ := mem_sdiff.mp hv
  exact ⟨v,mem_sdiff.mpr ⟨(mem_filter.mp hA).1,hI⟩,hA⟩

private lemma Model208.e3_flip (C : Model208 G) {q x v : V} (hq : q ∈ sixRoots G)
    (hx : x ∈ outer G q) (hk : sixKind G q x = .e3)
    (hv : v ∈ layer G q 1 \ sixDirs G q) (hV : v ∈ directions G q x) :
    v ∈ outer G (opposite G q) ∧ sixKind G (opposite G q) v = .e3 ∧
      x ∈ layer G (opposite G q) 1 \ sixDirs G (opposite G q) ∧
      x ∈ directions G (opposite G q) v := by
  let s := opposite G q
  obtain ⟨hv₁,hv'⟩ := mem_sdiff.mp hv
  have hS := C.opposite_six G hq
  have hv₄ := (C.outside_six_distance G hq hv₁ hv').1
  have hvOut := layer4_outer G hv₄
  have hf := C.kind_fields G hq hx hk
  have hsx := C.extra_adj G hq hf.2.2.2.1
  have hxs := (layer_one_adj G).mpr hsx
  have hxa : x ∉ sixDirs G s := by
    intro h
    have h' := ((mem_nbr G).mp h).1
    change x ∈ layer G (opposite G (opposite G q)) 2 at h'
    rw [C.opposite_opposite G hq] at h'
    have hX : x ∈ layer G q 4 := C.outer_is_layer4 G (mem_filter.mp hq).1 ▸ hx
    exact layer_ne G (by decide : (2 : ℕ) ≠ 4) h' hX rfl
  have hxV := C.extra_dirs_reverse G hq hxs hv hV
  have hqv : G.Adj (opposite G s) v := C.opposite_opposite G hq ▸ (layer_one_adj G).mp hv₁
  have hQ' : extraCount G s v = 1 := by rw [C.extraCount_eq_ite G hS v,ite_eq_left hqv]
  have hsub : insert x (sixDirs G s) ⊆ directions G s v :=
    insert_subset_iff.mpr ⟨hxV,C.extra_kind_dirs G hS hvOut hQ'⟩
  have hC := card_le_card hsub
  rw [card_insert_of_notMem hxa,C.sixDirs_card G hS] at hC
  have hn : sixKind G s v ≠ .e4 := six_kind_impossible_of_zero G (C.e4_absent G hS) hvOut
  have he : sixKind G s v = .e3 := by
    have hnum := C.six_kind_numbers G hS hvOut
    have hq := (congrArg OuterNumbers.extra hnum).symm
    have hc := (congrArg OuterNumbers.dirs hnum).symm
    change extraCount G s v = (sixKind G s v).numbers.extra at hq
    change (directions G s v).card = (sixKind G s v).numbers.dirs at hc
    rw [hQ'] at hq
    cases h : sixKind G s v <;> simp [h,SixKind.numbers] at hc hq hn ⊢
    omega
  exact ⟨hvOut,he,mem_sdiff.mpr ⟨hxs,hxa⟩,hxV⟩

private def markedSixEdge (q v : V) : Prop :=
  ∃ x ∈ outer G q, sixKind G q x = .e3 ∧ v ∈ directions G q x

private lemma Model208.mark_iff (C : Model208 G) {q v : V} (hq : q ∈ sixRoots G)
    (hv : v ∈ layer G q 1 \ sixDirs G q) :
    markedSixEdge G q v ↔ sixKind G (opposite G q) v = .e3 := by
  constructor
  · rintro ⟨x,hx,hK,hv'⟩
    exact (C.e3_flip G hq hx hK hv hv').2.1
  · intro he
    let s := opposite G q
    have hs := C.opposite_six G hq
    have hvOut := layer4_outer G (C.outside_six_distance G hq (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2).1
    obtain ⟨x,hx,hvx⟩ := C.e3_has_extra_direction G hs hvOut he
    obtain ⟨hX,hK,_,hV⟩ := C.e3_flip G hs hvOut he hx hvx
    change x ∈ outer G (opposite G (opposite G q)) at hX
    change sixKind G (opposite G (opposite G q)) x = .e3 at hK
    change v ∈ directions G (opposite G (opposite G q)) x at hV
    rw [C.opposite_opposite G hq] at hX hK hV
    exact ⟨x,hX,hK,hV⟩

private lemma Model208.e3_direction_injective (C : Model208 G) {q x y v : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ outer G q) (hy : y ∈ outer G q)
    (hKx : sixKind G q x = .e3) (hKy : sixKind G q y = .e3)
    (hv : v ∈ layer G q 1 \ sixDirs G q)
    (hVx : v ∈ directions G q x) (hVy : v ∈ directions G q y) :
    x = y := by
  have hS := C.opposite_six G hq
  obtain ⟨hvX,hKv,hxO,hxV⟩ := C.e3_flip G hq hx hKx hv hVx
  obtain ⟨_,_,hyO,hyV⟩ := C.e3_flip G hq hy hKy hv hVy
  have hF := C.kind_fields G hS hvX hKv
  exact C.third_dir_extra_unique G hS hvX (C.extra_adj G hS hF.2.2.2.1) hF.2.2.1
    (mem_sdiff.mpr ⟨hxV,(mem_sdiff.mp hxO).2⟩) (mem_sdiff.mpr ⟨hyV,(mem_sdiff.mp hyO).2⟩)

private lemma Model208.typeII_marks (C : Model208 G) {q v : V}
    (hq : q ∈ sixRoots G) (P : SixProfileII G q) (hv : v ∈ layer G q 1 \ sixDirs G q) :
    markedSixEdge G q v := by
  obtain ⟨x,y,hxy,hEq⟩ := card_eq_two.mp P.e3_two
  have hx : x ∈ bySixKind G q (outer G q) .e3 := by rw [hEq]; exact mem_insert_self _ _
  have hy : y ∈ bySixKind G q (outer G q) .e3 := by rw [hEq]; exact mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨hx,hKx⟩ := mem_filter.mp hx
  obtain ⟨hy,hKy⟩ := mem_filter.mp hy
  obtain ⟨a,ha,hAx⟩ := C.e3_has_extra_direction G hq hx hKx
  obtain ⟨b,hb,hBy⟩ := C.e3_has_extra_direction G hq hy hKy
  have hne : a ≠ b := fun h => hxy
    (C.e3_direction_injective G hq hx hy hKx hKy ha hAx (h.symm ▸ hBy))
  have hPair : ({a,b} : Finset V) = layer G q 1 \ sixDirs G q := by
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨ha,hb⟩
    · rw [card_pair hne,card_sdiff_of_subset (sixDirs_subset G q),
        C.neighbor_card G (mem_filter.mp hq).1,C.sixDirs_card G hq]
  rw [← hPair,mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨x,hx,hKx,hAx⟩
  · exact ⟨y,hy,hKy,hBy⟩

private lemma Model208.kind_e3_d3_reversal (C : Model208 G) {q x : V}
    (hq : q ∈ sixRoots G) (hx : x ∈ sixRoots G) (h₄ : x ∈ layer G q 4) :
    sixKind G q x = .e3 ↔ sixKind G x q = .d3 := by
  have hrq := (mem_filter.mp hq).1
  have h₄' := layer_rev G hrq h₄
  have hw := outerPaths_rev G hrq h₄
  have hd : (dupDirs G q x).card = extraCount G x q := congrArg card (C.dup_rev G h₄)
  have hQ : (dupDirs G x q).card = extraCount G q x := congrArg card (C.dup_rev G h₄')
  constructor
  · intro h
    have hf := C.kind_fields G hq (layer4_outer G h₄) h
    have hW : outerPaths G x q = 3 := hw.symm.trans hf.1
    have hQ' : extraCount G x q = 0 := hd.symm.trans hf.2.2.2.2
    have hD' : (dupDirs G x q).card = 1 := hQ.trans hf.2.2.2.1
    simp [sixKind,hQ',hD',hW]
  · intro h
    have hf := C.kind_fields G hx (layer4_outer G h₄') h
    have hW : outerPaths G q x = 3 := hw.trans hf.1
    have hD' : (dupDirs G q x).card = 0 := hd.trans hf.2.2.2.1
    have hQ' : extraCount G q x = 1 := hQ.symm.trans hf.2.2.2.2
    simp [sixKind,hQ',hD',hW]

private lemma Model208.neighbor_of_duplicate (C : Model208 G) {q x : V}
    (hq : q ∈ sixRoots G) (hd : 0 < (dupDirs G q x).card) :
    ∃ v ∈ layer G q 1 \ sixDirs G q, v ∈ sixRoots G ∧ x = opposite G v := by
  obtain ⟨v,hv⟩ := card_pos.mp hd
  have hv' := (mem_filter.mp hv).1
  have hmem := (dup_mem_iff G hv').mp hv
  have hvI : v ∉ sixDirs G q := by
    intro h
    have h' := C.no_dup_in_six_direction G hq h
    rw [h'] at hmem
    exact notMem_empty _ hmem
  have h := C.dirDouble_eq G hv'
  by_cases hvS : v ∈ sixRoots G
  · have hne : q ∉ sixDirs G v := fun h' => hvI (C.sixDirs_symm G hvS h')
    simp only [hvS,hne,not_false_eq_true,and_self,ite_true] at h
    exact ⟨v,mem_sdiff.mpr ⟨hv',hvI⟩,hvS,mem_singleton.mp (h ▸ hmem)⟩
  · simp only [hvS,false_and,ite_false] at h
    exact (notMem_empty _ (h ▸ hmem)).elim

private lemma Model208.no_seven (C : Model208 G) : IsEmpty (Cycle7 G) :=
  C.no_seven_with_six G (C.has_six G)

private lemma Model208.no_typeIII (C : Model208 G) {q : V}
    (hq : q ∈ sixRoots G) (P : SixProfileIII G q) : False := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < sixCount G q .d3 by rw [P.d3_one]; decide)
  obtain ⟨hx,hk⟩ := mem_filter.mp hx
  have hf := C.kind_fields G hq hx hk
  obtain ⟨v,hv,hvs,hxEq⟩ := C.neighbor_of_duplicate G hq (show 0 < (dupDirs G q x).card by
    rw [hf.2.2.2.2]; decide)
  have hvq := ((layer_one_adj G).mp (mem_sdiff.mp hv).1).symm
  have hqOut : q ∈ layer G v 1 \ sixDirs G v := mem_sdiff.mpr
    ⟨(layer_one_adj G).mpr hvq,fun h => (mem_sdiff.mp hv).2 (C.sixDirs_symm G hvs h)⟩
  have h₄ := (C.outside_six_distance G hvs (mem_sdiff.mp hqOut).1 (mem_sdiff.mp hqOut).2).1
  have hxS := C.opposite_six G hvs
  have hR : sixKind G (opposite G v) q = .e3 := by
    apply (C.kind_e3_d3_reversal G hxS hq h₄).mpr
    rwa [← hxEq]
  have hM : markedSixEdge G v q := (C.mark_iff G hvs hqOut).mpr hR
  have hV : SixProfileII G v := by
    rcases C.six_profiles G hvs with P | P | P
    · obtain ⟨z,hz,hK,_⟩ := hM
      exact (six_kind_impossible_of_zero G P.e3_zero hz hK).elim
    · exact P
    · obtain ⟨z,hz,hK,hD⟩ := hM
      exact (P.misses_six q hqOut hq z hz hK hD).elim
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < sixCount G q .e2 by rw [P.e2_one]; decide)
  obtain ⟨hz,hK⟩ := mem_filter.mp hz
  have hZA := C.e2_dirs G hq hz hK
  have hmiss : v ∉ directions G q z := fun h => (mem_sdiff.mp hv).2 (hZA ▸ h)
  have hzV := outer_of_missing_direction G (mem_sdiff.mp hv).1 hz hmiss
  have hz₄ : z ∈ layer G q 4 := C.outer_is_layer4 G (mem_filter.mp hq).1 ▸ hz
  have hzv₄ : z ∈ layer G v 4 := C.outer_is_layer4 G (mem_filter.mp hvs).1 ▸ hzV
  have hzq := (C.kind_fields G hq hz hK).2.1
  have hzv := hV.parents_two z hzV
  have hb : dirLoss G q v = 0 := by
    have h := C.dirLoss_le G (mem_sdiff.mp hv).1
    have hw := C.no_within_three G (C.no_seven G) q
    omega
  have h := C.parent_sum_no_seven_edge G hvq.symm hb hz₄ hzv₄
  change aCount G q z = 1 at hzq
  omega

private lemma Model208.no_typeII (C : Model208 G) {q : V}
    (hq : q ∈ sixRoots G) (P : SixProfileII G q) : False := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < sixCount G q .d2 by rw [P.d2_two]; decide)
  obtain ⟨hx,hK⟩ := mem_filter.mp hx
  have hf := C.kind_fields G hq hx hK
  obtain ⟨v,hv,hS,_⟩ := C.neighbor_of_duplicate G hq (show 0 < (dupDirs G q x).card by rw [hf.2.2.2.2]; decide)
  have hM := (C.mark_iff G hq hv).mp (C.typeII_marks G hq P hv)
  have h₄ := (C.outside_six_distance G hq (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2).1
  have h := (C.kind_e3_d3_reversal G (C.opposite_six G hq) hS h₄).mp hM
  have hx₄ := layer_rev G (mem_filter.mp (C.opposite_six G hq)).1 h₄
  rcases C.six_profiles G hS with P | P | P
  · exact six_kind_impossible_of_zero G P.d3_zero (layer4_outer G hx₄) h
  · exact six_kind_impossible_of_zero G P.d3_zero (layer4_outer G hx₄) h
  · exact C.no_typeIII G hS P

private lemma Model208.six_typeI (C : Model208 G) {q : V} (hq : q ∈ sixRoots G) :
    SixProfileI G q := by
  rcases C.six_profiles G hq with P | P | P
  · exact P
  · exact (C.no_typeII G hq P).elim
  · exact (C.no_typeIII G hq P).elim

/-! ### Counting nine-cycles in the six-cycle case -/

private lemma Model208.no_within_three_final (C : Model208 G) (u : V) :
    within G u 3 = 0 :=
  C.no_within_three G (C.no_seven G) u

private lemma Model208.extra_of_typeI_is_e2 (C : Model208 G) {q x : V} (hq : q ∈ sixRoots G)
    (hx : x ∈ outer G q) (hQ : extraCount G q x = 1) : sixKind G q x = .e2 := by
  have h := C.six_typeI G hq
  have hE₃ := six_kind_impossible_of_zero G h.e3_zero hx
  have hE₄ := six_kind_impossible_of_zero G h.e4_zero hx
  have he := (congrArg OuterNumbers.extra (C.six_kind_numbers G hq hx)).symm
  change extraCount G q x = (sixKind G q x).numbers.extra at he
  rw [hQ] at he
  cases hk : sixKind G q x <;> simp [hk,SixKind.numbers] at he hE₃ hE₄ ⊢

private lemma Model208.dup_profile (C : Model208 G) {u x : V}
    (hu : u ∈ active G) (hD : (doubleThird G u).card = 0) (hx : x ∈ outer G u) :
    aCount G u x = (directions G u x).card + (dupDirs G u x).card ∧
    ((dupDirs G u x).Nonempty → aCount G u x = 2 ∧ (directions G u x).card = 1 ∧
      (dupDirs G u x).card = 1) := by
  have he := C.paths_eq_directions_add G (x := x) hu
  rw [C.outer_no_double G hu hD hx] at he
  refine ⟨he,?_⟩
  intro hpos
  have hle := C.dup_le G (u := u) (x := x)
  have hd : (dupDirs G u x).card = 1 := le_antisymm hle (card_pos.mpr hpos)
  have hx₄ : x ∈ layer G u 4 := C.outer_is_layer4 G hu ▸ hx
  have hd' : extraCount G x u = 1 := by
    change (nbr G (doubleThird G x) u).card = 1
    rw [← C.dup_rev G hx₄,hd]
  have hs : x ∈ sixRoots G := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < extraCount G x u by omega)
    exact (mem_sixRoots G).mpr ⟨z,((mem_nbr G).mp hz).1⟩
  have hxo := layer4_outer G (layer_rev G hu hx₄)
  have hK := C.extra_of_typeI_is_e2 G hs hxo hd'
  have hw := outerPaths_rev G hu hx₄
  rw [C.outer_no_double G hu hD hx] at hw
  have hWx := (C.kind_fields G hs hxo hK).1
  change outerPaths G x u = 2 at hWx
  exact ⟨by omega,by omega,hd⟩

private lemma Model208.six_direction_profile (C : Model208 G) {u v x : V}
    (hu : u ∉ sixRoots G) (huv : G.Adj u v) (hx : x ∈ doubleThird G v) :
    x ∈ layer G u 4 ∧ aCount G u x = 2 ∧ (directions G u x).card = 1 ∧
      v ∈ directions G u x := by
  have hx₄ := C.from_six_direction G hu huv hx
  have hv := (layer_one_adj G).mpr huv
  have hm : v ∈ dupDirs G u x := mem_filter.mpr ⟨hv,hx₄,hx⟩
  have h := (C.dup_profile G (adj_active G huv) (double_eq_zero_of_not_six G hu)
    (layer4_outer G hx₄)).2 ⟨v,hm⟩
  exact ⟨hx₄,h.1,h.2.1,dup_subset_directions G hm⟩

private lemma Model208.directions_of_parent_ne_two (C : Model208 G) {u x : V}
    (hu : u ∈ active G) (hd : (doubleThird G u).card = 0)
    (hx : x ∈ outer G u) (ha : aCount G u x ≠ 2) :
    (directions G u x).card = aCount G u x := by
  obtain ⟨he,hp⟩ := C.dup_profile G hu hd hx
  have hzero : (dupDirs G u x).card = 0 :=
    Nat.eq_zero_of_not_pos (fun h => ha (hp (card_pos.mp h)).1)
  omega

private lemma Model208.a_eq_three_iff (C : Model208 G) {u x : V}
    (hu : u ∈ active G) (hd : (doubleThird G u).card = 0) (hx : x ∈ outer G u) :
    aCount G u x = 3 ↔ (directions G u x).card = 3 := by
  obtain ⟨he,hp⟩ := C.dup_profile G hu hd hx
  constructor
  · intro ha
    rw [C.directions_of_parent_ne_two G hu hd hx (by omega),ha]
  · intro hA
    by_cases hd' : (dupDirs G u x).Nonempty
    · have := (hp hd').2.1
      omega
    · have hz : (dupDirs G u x).card = 0 := Nat.eq_zero_of_not_pos (hd' ∘ card_pos.mp)
      omega

private lemma Model208.four_parents_all_directions (C : Model208 G) {u v : V}
    (hu : u ∈ active G) (hd : (doubleThird G u).card = 0) (hv : v ∈ layer G u 1) :
    byParents G u (dirOuter G u v) 4 = byParents G u (outer G u) 4 := by
  ext x
  simp only [byParents,dirOuter,mem_filter]
  constructor
  · rintro ⟨⟨hx,_⟩,ha⟩
    exact ⟨hx,ha⟩
  · rintro ⟨hx,ha⟩
    have hA := (C.directions_of_parent_ne_two G hu hd hx (by omega)).trans ha
    have hL : (layer G u 1).card = 4 := by rw [layer_one,card_neighborFinset_eq_degree,C.regular u hu]
    have he : directions G u x = layer G u 1 :=
      eq_of_subset_of_card_le (filter_subset _ _) (hL.trans hA.symm).le
    exact ⟨⟨hx,he.symm ▸ hv⟩,ha⟩

private lemma Model208.singleDir_union (C : Model208 G) {u v : V}
    (hu : u ∈ active G) (hd : (doubleThird G u).card = 0) (hv : v ∈ layer G u 1) :
    singleDir G u v = byParents G u (dirOuter G u v) 1 ∪ dirDouble G u v := by
  have hu' : u ∉ sixRoots G := fun h =>
    Nat.ne_of_gt (card_pos.mpr ((mem_sixRoots G).mp h)) hd
  ext x
  simp only [singleDir,byParents,dirOuter,dirDouble,mem_filter,mem_union]
  constructor
  · rintro ⟨⟨hx,hvx⟩,hA⟩
    by_cases h : aCount G u x = 1
    · exact Or.inl ⟨⟨hx,hvx⟩,h⟩
    · obtain ⟨he,hp⟩ := C.dup_profile G hu hd hx
      have hpos : 0 < (dupDirs G u x).card := by omega
      obtain ⟨w,hw⟩ := card_pos.mp hpos
      obtain ⟨hw,hx₄,hxw⟩ := mem_filter.mp hw
      have hA' : directions G u x = {v} := by
        symm
        apply eq_of_subset_of_card_le
        · simpa only [singleton_subset_iff] using hvx
        · simp [hA]
      have hw' : w ∈ directions G u x :=
        (mem_directions_iff G).mpr ⟨hw,hx₄,(mem_filter.mp hxw).1⟩
      have heq : w = v := mem_singleton.mp (hA' ▸ hw')
      exact Or.inr ⟨heq ▸ hxw,hx₄⟩
  · rintro (⟨⟨hx,hvx⟩,ha⟩ | ⟨hx,_⟩)
    · exact ⟨⟨hx,hvx⟩,(C.directions_of_parent_ne_two G hu hd hx (by omega)).trans ha⟩
    · obtain ⟨hx₄,_,hA,hvx⟩ := C.six_direction_profile G hu' ((layer_one_adj G).mp hv) hx
      exact ⟨⟨layer4_outer G hx₄,hvx⟩,hA⟩

private lemma Model208.one_three_cross_count (C : Model208 G) {u v : V}
    (hu : u ∈ active G) (hd : (doubleThird G u).card = 0) (hv : v ∈ layer G u 1) :
    3*(byParents G u (dirOuter G u v) 1).card + 2*(dirDouble G u v).card +
      (byParents G u (dirOuter G u v) 3).card = (byParents G u (outer G u) 3).card := by
  let S := singleDir G u v
  let T := missedTriples G u v
  let U := outer G u
  have hu' : u ∉ sixRoots G := fun h =>
    Nat.ne_of_gt (card_pos.mpr ((mem_sixRoots G).mp h)) hd
  have hST (x : V) (hx : x ∈ S) : nbr G T x = nbr G U x := by
    obtain ⟨hx,hx₁⟩ := mem_filter.mp hx
    obtain ⟨hx,hvx⟩ := mem_filter.mp hx
    ext y
    constructor
    · intro hy
      obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
      exact (mem_nbr G).mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,hxy⟩
    · intro hy
      obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
      have hdis := direction_disjoint G (fun v _ => C.no_within_three_final G v) (u := u) hxy
      have hc := outer_complement_count G C hu hx hy hxy hdis
      have hAy : (directions G u y).card = 3 := by
        change (directions G u x).card = 1 at hx₁
        omega
      exact (mem_nbr G).mpr ⟨mem_filter.mpr ⟨
        mem_filter.mpr ⟨hy,(C.a_eq_three_iff G hu hd hy).mpr hAy⟩,
        Finset.disjoint_left.mp hdis hvx⟩,hxy⟩
  have hTS (y : V) (hy : y ∈ T) : nbr G S y = nbr G U y := by
    obtain ⟨hy,hvy⟩ := mem_filter.mp hy
    obtain ⟨hy,ha⟩ := mem_filter.mp hy
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hyx⟩ := (mem_nbr G).mp hx
      exact (mem_nbr G).mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,hyx⟩
    · intro hx
      obtain ⟨hx,hyx⟩ := (mem_nbr G).mp hx
      have hdis := direction_disjoint G (fun v _ => C.no_within_three_final G v) (u := u) hyx
      have hcard := outer_complement_count G C hu hy hx hyx hdis
      have ha' := (C.a_eq_three_iff G hu hd hy).mp ha
      have hn := mem_union.mp (outer_cover G C.close hy hx hyx hv)
      exact (mem_nbr G).mpr ⟨mem_filter.mpr ⟨
        mem_filter.mpr ⟨hx,hn.resolve_left hvy⟩,show (directions G u x).card = 1 by omega⟩,hyx⟩
  have he := cross_swap G S T
  rw [sum_congr rfl (fun x hx => congrArg card (hST x hx)),
    sum_congr rfl (fun y hy => congrArg card (hTS y hy))] at he
  change (∑ x ∈ S, bCount G u x) = ∑ y ∈ T, bCount G u y at he
  have hb₁ (x : V) (hx : x ∈ byParents G u (dirOuter G u v) 1) : bCount G u x = 3 := by
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    obtain ⟨hx,_⟩ := mem_filter.mp hx
    change aCount G u x = 1 at ha
    have h := outer_ab G C.regular hx
    omega
  have hb₂ (x : V) (hx : x ∈ dirDouble G u v) : bCount G u x = 2 := by
    obtain ⟨hx,hx₄⟩ := mem_filter.mp hx
    have ha := (C.six_direction_profile G hu' ((layer_one_adj G).mp hv) hx).2.1
    have h := outer_ab G C.regular (layer4_outer G hx₄)
    omega
  have hb₃ (x : V) (hx : x ∈ T) : bCount G u x = 1 := by
    obtain ⟨hx,_⟩ := mem_filter.mp hx
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    change aCount G u x = 3 at ha
    have h := outer_ab G C.regular hx
    omega
  have hdis : Disjoint (byParents G u (dirOuter G u v) 1) (dirDouble G u v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have ha : aCount G u x = 1 := (mem_filter.mp hx).2
    have ha' := (C.six_direction_profile G hu' ((layer_one_adj G).mp hv) (mem_filter.mp hx').1).2.1
    omega
  rw [show S = _ from C.singleDir_union G hu hd hv,sum_union hdis,
    sum_congr rfl hb₁,sum_congr rfl hb₂,sum_congr rfl hb₃,
    sum_const,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,mul_one] at he
  have hP : byParents G u (dirOuter G u v) 3 =
      (byParents G u U 3).filter (fun x => v ∈ directions G u x) := by
    ext x
    simp [byParents,dirOuter,U]; tauto
  have hc := card_filter_add_card_filter_not (s := byParents G u U 3) (p := fun x => v ∈ directions G u x)
  rw [← hP] at hc
  change _ + T.card = (byParents G u (outer G u) 3).card at hc
  omega

set_option maxHeartbeats 800000 in
private lemma Model208.h_zero_outer_profile (C : Model208 G) {u : V}
    (hu : u ∈ active G) (hd : (doubleThird G u).card = 0) :
    (byParents G u (outer G u) 1).card = 0 ∧
      (byParents G u (outer G u) 3).card = 2*(∑ v ∈ layer G u 1, (dirDouble G u v).card) := by
  let L := layer G u 1
  let U := outer G u
  let n := fun i => (byParents G u U i).card
  let r := fun v => (byParents G u (dirOuter G u v) 1).card
  let t := fun v => (byParents G u (dirOuter G u v) 3).card
  let s := fun v => (dirDouble G u v).card
  let k := ∑ v ∈ L, (dirDouble G u v).card
  have hu' : u ∉ sixRoots G := fun h =>
    Nat.ne_of_gt (card_pos.mpr ((mem_sixRoots G).mp h)) hd
  have hL : L.card = 4 := by simp [L,layer_one,card_neighborFinset_eq_degree,C.regular u hu]
  have hH := C.no_within_three_final G u
  have hB := (C.outer_stats G hu).2.2
  change (∑ x ∈ U, bCount G u x) = 96+8*(doubleThird G u).card+within G u 3 at hB
  rw [hd,hH] at hB
  obtain ⟨hp,hbud⟩ := C.nonSix_parent_budget G hu hd
  change n 3+2*n 4+within G u 3 = 6+n 1 at hp
  change 2*(n 1+n 3+4*n 4)+2*dupWeight G u+overlapWeight G u+4*within G u 3 = 24 at hbud
  have hn₁ : n 1 ≤ 3 := by omega
  have hcross (v : V) (hv : v ∈ L) : 3*r v + 2*s v + t v = n 3 :=
    C.one_three_cross_count G hu hd hv
  have hdir (v : V) (hv : v ∈ L) : 4*r v + 6 = n 3 + 2*n 4 := by
    have hvadj := (layer_one_adj G).mp hv
    have he := C.overlap_transfer G hvadj
    have hH' := C.no_within_three_final G v
    have hz : dirOverlap G u v = 0 := by omega
    have hlt : dirLoss G u v = 0 := by have := C.dirLoss_le G hv; omega
    have htot := C.direction_total G hv
    rw [sixDirs_empty_of_not_six G hu'] at htot
    simp only [notMem_empty,ite_false,add_zero] at htot
    change (dirOuter G u v).card + s v + dirLoss G u v = 27 at htot
    rw [hlt] at htot
    have hw := dir_weight G C.close hv
    change 2*(∑ x ∈ dirOuter G u v, bCount G u x) = (∑ x ∈ U, bCount G u x) + _ at hw
    rw [hz,hB] at hw
    obtain ⟨_,_,hn⟩ := parent_counting G C.regular (fun _ => C.outer_pos G hu) (filter_subset _ _ : dirOuter G u v ⊆ U)
    change (∑ x ∈ dirOuter G u v, bCount G u x) + t v +
      2*(byParents G u (dirOuter G u v) 4).card = 2*(dirOuter G u v).card + r v at hn
    rw [C.four_parents_all_directions G hu hd hv] at hn
    change (∑ x ∈ dirOuter G u v, bCount G u x) + t v + 2*n 4 =
      2*(dirOuter G u v).card + r v at hn
    have hh := hcross v hv
    omega
  have hsum (i : ℕ) (hi : i ≠ 2) :
      (∑ v ∈ L, (byParents G u (dirOuter G u v) i).card) = n i * i := by
    change (∑ v ∈ layer G u 1, (byParents G u (dirOuter G u v) i).card) = _
    rw [direction_parent_sum G]
    have hh (x : V) (hx : x ∈ byParents G u U i) : (directions G u x).card = i := by
      obtain ⟨hx,ha⟩ := mem_filter.mp hx
      change aCount G u x = i at ha
      exact (C.directions_of_parent_ne_two G hu hd hx (ha ▸ hi)).trans ha
    rw [sum_congr rfl hh,sum_const,Nat.nsmul_eq_mul]
  have hr : (∑ v ∈ L, r v) = n 1 := by simpa only [mul_one] using hsum 1 (by decide)
  have ht : (∑ v ∈ L, t v) = n 3*3 := hsum 3 (by decide)
  have hs : (∑ v ∈ L, s v) = k := rfl
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < L.card by omega)
  have hrEq (w : V) (hw : w ∈ L) : r w = r v := by
    have := hdir w hw
    have := hdir v hv
    omega
  have hr₄ : n 1 = 4*r v := by
    rw [← hr,sum_congr rfl hrEq,sum_const,Nat.nsmul_eq_mul,hL]
  have hz : n 1 = 0 := by omega
  have hc := sum_congr (s₁ := L) rfl hcross
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,hr,hs,ht,sum_const,Nat.nsmul_eq_mul,hL] at hc
  change n 1 = 0 ∧ n 3 = 2*k
  change 3*n 1 + 2*k + n 3*3 = 4*n 3 at hc
  exact ⟨hz,by omega⟩

private lemma Model208.outside_weighted (C : Model208 G) {u : V}
    (hu : u ∈ active G) (hd : (doubleThird G u).card = 0) :
    weightedOuter G u = 384 + 8*(∑ v ∈ layer G u 1, (dirDouble G u v).card) := by
  let U := outer G u
  let a := aCount G u
  let f := fun x => if a x = 3 then 2 else 0
  obtain ⟨h1,h3⟩ := C.h_zero_outer_profile G hu hd
  have hcase (x y : V) (hx : x ∈ U) (hy : y ∈ nbr G U x) : a x = 2 ∨ a x = 3 := by
    have ha := C.outer_pos G hu hx
    have hab := outer_ab G C.regular hx
    have hbx := card_pos.mpr ⟨y,hy⟩
    have hn : a x ≠ 1 := fun h => Nat.ne_of_gt
      (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩⟩) h1
    change 0 < a x at ha
    change a x + bCount G u x = 4 at hab
    change 0 < bCount G u x at hbx
    omega
  have hprod (x y : V) (hx : x ∈ U) (hy : y ∈ nbr G U x) :
      outerPaths G u x * outerPaths G u y = 4 + (f x + f y) := by
    obtain ⟨hy',hxy⟩ := (mem_nbr G).mp hy
    have hcx := hcase x y hx hy
    have hcy := hcase y x hy' ((mem_nbr G).mpr ⟨hx,hxy.symm⟩)
    have hC := outer_complement_count G C hu hx hy' hxy
      (direction_disjoint G (fun v _ => C.no_within_three_final G v) (u := u) hxy)
    rw [C.outer_no_double G hu hd hx,C.outer_no_double G hu hd hy']
    change a x*a y = _
    rcases hcx with h | h <;> rcases hcy with h' | h'
    · simp [f,h,h']
    · simp [f,h,h']
    · simp [f,h,h']
    · have hx₃ := (C.a_eq_three_iff G hu hd hx).mp h
      have hy₃ := (C.a_eq_three_iff G hu hd hy').mp h'
      omega
  have hmass : (∑ x ∈ U, bCount G u x) = 96 := by
    obtain ⟨_,_,h⟩ := C.outer_stats G hu
    change (∑ x ∈ U, bCount G u x) = 96+8*(doubleThird G u).card+within G u 3 at h
    rw [hd,C.no_within_three_final G] at h
    exact h
  have hterms : (∑ x ∈ U, f x * bCount G u x) = 2*(byParents G u U 3).card := by
    have hpoint (x : V) (hx : x ∈ U) : f x*bCount G u x = f x := by
      by_cases h : a x = 3
      · have hab := outer_ab G C.regular hx
        change a x + bCount G u x = 4 at hab
        have hb : bCount G u x = 1 := by omega
        simp [hb]
      · simp [f,h]
    rw [sum_congr rfl hpoint]
    change (∑ x ∈ U, if a x = 3 then 2 else 0) = _
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
    rfl
  change (∑ x ∈ U, ∑ y ∈ nbr G U x, outerPaths G u x * outerPaths G u y) = _
  rw [sum_congr rfl (fun x hx => sum_congr rfl (hprod x · hx ·))]
  have hsum : (∑ x ∈ U, ∑ y ∈ nbr G U x, (4 + (f x + f y))) =
      4*(∑ x ∈ U, bCount G u x) + ∑ x ∈ U, ∑ y ∈ nbr G U x, (f x + f y) := by
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← sum_mul]
    rw [Nat.mul_comm 4]
    rfl
  rw [hsum,sum_double_cover G]
  change 4*(∑ x ∈ U, bCount G u x) + 2*(∑ x ∈ U, f x*bCount G u x) = _
  change (∑ x ∈ U, f x * bCount G u x) = 2*(byParents G u (outer G u) 3).card at hterms
  rw [hterms,hmass,h3]
  omega

private lemma Model208.typeI_kinds (C : Model208 G) {q x : V} (hq : q ∈ sixRoots G)
    (hx : x ∈ outer G q) :
    sixKind G q x = .pair ∨ sixKind G q x = .triple ∨ sixKind G q x = .quadruple ∨
      sixKind G q x = .e2 ∨ sixKind G q x = .d2 := by
  have P := C.six_typeI G hq
  have hr := six_kind_impossible_of_zero G P.single_zero hx
  have he := six_kind_impossible_of_zero G P.e3_zero hx
  have hd := six_kind_impossible_of_zero G P.d3_zero hx
  have he' := six_kind_impossible_of_zero G P.e4_zero hx
  cases h : sixKind G q x <;> simp [h] at hr he hd he' ⊢

private lemma Model208.inside_weighted (C : Model208 G) {q : V} (hq : q ∈ sixRoots G) :
    weightedOuter G q = 416 + 8*(∑ v ∈ layer G q 1, (dirDouble G q v).card) := by
  let U := outer G q
  let f := fun x => if sixKind G q x = .triple then 2 else 0
  let k := ∑ v ∈ layer G q 1, (dirDouble G q v).card
  have hu := (mem_filter.mp hq).1
  have P := C.six_typeI G hq
  obtain ⟨D⟩ := C.reduced_available G hq
  have ht := C.reduced_one_three_total G hq D
  rw [P.single_zero,P.e3_zero,P.e4_zero,C.no_seven_neighbor_of_six G hq] at ht
  have hk := C.dupKind_total G hq
  change k = sixCount G q .d2 + sixCount G q .d3 + sixCount G q .e4 at hk
  rw [P.d3_zero,P.e4_zero,add_zero,add_zero] at hk
  have hT : sixCount G q .triple = 2*k := by omega
  have hcase (x : V) (hx : x ∈ U) (hb : 0 < bCount G q x) (hn : sixKind G q x ≠ .triple) :
      outerPaths G q x = 2 := by
    have hab := outer_ab G C.regular hx
    rcases C.typeI_kinds G hq hx with h | h | h | h | h
    · exact (C.kind_fields G hq hx h).1
    · exact (hn h).elim
    · have hA := (C.kind_fields G hq hx h).2.1
      change aCount G q x = 4 at hA
      omega
    · exact (C.kind_fields G hq hx h).1
    · exact (C.kind_fields G hq hx h).1
  have hprod (x y : V) (hx : x ∈ U) (hy : y ∈ nbr G U x) :
      outerPaths G q x * outerPaths G q y = 4+(f x+f y) := by
    have hbx : 0 < bCount G q x := card_pos.mpr ⟨y,hy⟩
    obtain ⟨hy,hxy⟩ := (mem_nbr G).mp hy
    have hby : 0 < bCount G q y := card_pos.mpr ⟨x,(mem_nbr G).mpr ⟨hx,hxy.symm⟩⟩
    have hdis := direction_disjoint G (fun v _ => C.no_within_three_final G v) (u := q) hxy
    have hc := outer_complement_count G C hu hx hy hxy hdis
    by_cases hX : sixKind G q x = .triple
    · have hxf := C.kind_fields G hq hx hX
      have hpx : outerPaths G q x = 3 := hxf.1
      have hy' : sixKind G q y ≠ .triple := by
        intro h
        have hyc : (directions G q y).card = 3 := (C.kind_fields G hq hy h).2.2.1
        have hxc : (directions G q x).card = 3 := hxf.2.2.1
        omega
      rw [hpx,hcase y hy hby hy']
      simp [f,hX,hy']
    · by_cases hY : sixKind G q y = .triple
      · have hp : outerPaths G q y = 3 := (C.kind_fields G hq hy hY).1
        rw [hcase x hx hbx hX,hp]
        simp [f,hX,hY]
      · rw [hcase x hx hbx hX,hcase y hy hby hY]
        simp [f,hX,hY]
  have hpoint (x : V) (hx : x ∈ U) : f x*bCount G q x = f x := by
    by_cases h : sixKind G q x = .triple
    · have ha : aCount G q x = 3 := (C.kind_fields G hq hx h).2.1
      have h := outer_ab G C.regular hx
      have hb : bCount G q x = 1 := by omega
      simp [hb]
    · simp [f,h]
  have hterms : (∑ x ∈ U, f x*bCount G q x) = 2*sixCount G q .triple := by
    rw [sum_congr rfl hpoint]
    change (∑ x ∈ U, if sixKind G q x = .triple then 2 else 0) = _
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
    rfl
  change (∑ x ∈ U, ∑ y ∈ nbr G U x, outerPaths G q x * outerPaths G q y) = 416+8*k
  rw [sum_congr rfl (fun x hx => sum_congr rfl (hprod x · hx ·))]
  have hsum : (∑ x ∈ U, ∑ y ∈ nbr G U x, (4+(f x+f y))) =
      4*(∑ x ∈ U, bCount G q x) + ∑ x ∈ U, ∑ y ∈ nbr G U x, (f x+f y) := by
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← sum_mul]
    rw [Nat.mul_comm 4]
    rfl
  rw [hsum,sum_double_cover G]
  change 4*(∑ x ∈ U, bCount G q x)+2*(∑ x ∈ U, f x*bCount G q x) = 416+8*k
  have hM : (∑ x ∈ U, bCount G q x) = 104 := (C.six_stats G hq).2.2
  rw [hterms,hM,hT]
  omega

private lemma Model208.dup_direction_global (C : Model208 G) :
    (∑ u ∈ active G, ∑ v ∈ layer G u 1, (dirDouble G u v).card) = 2*(sixRoots G).card := by
  let S := active G
  have hadj (u : V) : layer G u 1 = nbr G S u := by
    ext v
    simp only [layer_one_adj G,mem_nbr]
    exact ⟨fun h => ⟨adj_active G h.symm,h⟩,And.right⟩
  have he :
      (∑ u ∈ S, ∑ v ∈ layer G u 1, (dirDouble G u v).card) =
        ∑ v ∈ S, ∑ u ∈ layer G v 1, (dirDouble G u v).card := by
    simp_rw [hadj,nbr,sum_filter]
    rw [sum_comm]
    simp only [G.adj_comm]
  have h (v : V) (hv : v ∈ S) :
      (∑ u ∈ layer G v 1, (dirDouble G u v).card) =
        if v ∈ sixRoots G then 2 else 0 := by
    by_cases hvs : v ∈ sixRoots G
    · have hd (u : V) (hu : u ∈ layer G v 1) :
          (dirDouble G u v).card = if u ∉ sixDirs G v then 1 else 0 := by
        rw [C.dirDouble_eq G ((layer_one_adj G).mpr ((layer_one_adj G).mp hu).symm)]
        by_cases h : u ∈ sixDirs G v <;> simp [hvs,h]
      rw [sum_congr rfl hd,← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one,ite_eq_left hvs]
      have hS : (layer G v 1).filter (fun u => u ∉ sixDirs G v) = layer G v 1 \ sixDirs G v := by
        ext u
        simp
      rw [hS,card_sdiff_of_subset (sixDirs_subset G v),C.neighbor_card G hv,C.sixDirs_card G hvs]
    · have hd (u : V) (hu : u ∈ layer G v 1) : (dirDouble G u v).card = 0 := by
        rw [C.dirDouble_eq G ((layer_one_adj G).mpr ((layer_one_adj G).mp hu).symm)]
        simp [hvs]
      rw [sum_eq_zero hd,ite_eq_right hvs]
  change (∑ u ∈ S, ∑ v ∈ layer G u 1, (dirDouble G u v).card) = _
  rw [he,sum_congr rfl h,sum_ite_of_subset S (sixRoots G) (filter_subset _ _),
    sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]

private lemma Model208.global_weighted (C : Model208 G) :
    (∑ u ∈ active G, weightedOuter G u) = 39936 + 48*(sixRoots G).card := by
  have h (u : V) (hu : u ∈ active G) :
      weightedOuter G u = 384 + (if u ∈ sixRoots G then 32 else 0) +
        8*(∑ v ∈ layer G u 1, (dirDouble G u v).card) := by
    by_cases hs : u ∈ sixRoots G
    · rw [ite_eq_left hs,C.inside_weighted G hs]
    · rw [ite_eq_right hs,add_zero,C.outside_weighted G hu (double_eq_zero_of_not_six G hs)]
  rw [sum_congr rfl h,sum_add_distrib,sum_add_distrib,← mul_sum,C.dup_direction_global G,
    sum_ite_of_subset (active G) (sixRoots G) (filter_subset _ _),
    sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,C.active_card G]
  omega

private lemma Model208.impossible (C : Model208 G) : False := by
  obtain ⟨h3,_,h5⟩ := no_short_cycles_of_edge_count G C.close C.regular (by have := C.size; omega)
  have hc := nine_count_dvd G (fun p => no_short_odd_walk G h3 h5 (C.no_seven G) p)
  rw [C.global_weighted G] at hc
  have h6 := C.sixRoots_dvd G
  omega

private lemma excludes_208 (hf : ¬ Erdos934.HasFarEdges G 4)
    (hd : ∀ x, G.degree x ≤ 4) (hm : G.edgeFinset.card = 208) : False :=
  Model208.impossible G ⟨hf,active_regular G hf hd (by omega),hm⟩

private lemma remaining_edge_count_207 (hf : ¬ Erdos934.HasFarEdges G 4)
    (hd : ∀ x, G.degree x ≤ 4) (hm : 207 ≤ G.edgeFinset.card) :
    G.edgeFinset.card = 208 := by
  have hb := edge_bound G hf hd
  have hN := active_card G (active_regular G hf hd (by omega))
  have h210 : G.edgeFinset.card ≠ 210 := excludes_210 G hf hd
  omega

end
end H44

theorem h_four_four_le : Erdos934.h 4 4 ≤ 211 := by
  classical
  unfold Erdos934.h
  apply Nat.sInf_le
  intro n G hd hm
  by_contra hf
  have hdeg (v : Fin n) : G.degree v ≤ 4 := by
    simpa only [SimpleGraph.ncard_neighborSet] using hd v
  have hcard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]
  have hb := H44.edge_bound G hf hdeg
  omega

#print axioms h_four_four_le

theorem h_four_four_le_209 : Erdos934.h 4 4 ≤ 209 := by
  classical
  unfold Erdos934.h
  apply Nat.sInf_le
  intro n G hd hm
  by_contra hf
  have hdeg (v : Fin n) : G.degree v ≤ 4 := by
    simpa only [SimpleGraph.ncard_neighborSet] using hd v
  have hcard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]
  rw [hcard] at hm
  exact H44.excludes_210 G hf hdeg (H44.remaining_edge_count G hf hdeg hm)

#print axioms h_four_four_le_209

theorem h_four_four_le_207_of_excludes_208
    (excludes : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ¬ Erdos934.HasFarEdges G 4 → (∀ x, G.degree x ≤ 4) →
      G.edgeFinset.card = 208 → False) : Erdos934.h 4 4 ≤ 207 := by
  classical
  unfold Erdos934.h
  apply Nat.sInf_le
  intro n G hd hm
  by_contra hf
  have hdeg (v : Fin n) : G.degree v ≤ 4 := by
    simpa only [SimpleGraph.ncard_neighborSet] using hd v
  have hcard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]
  rw [hcard] at hm
  exact excludes n G hf hdeg (H44.remaining_edge_count_207 G hf hdeg hm)

#print axioms h_four_four_le_207_of_excludes_208

theorem h_four_four_le_207_of_excludes_six
    (excludes : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ¬ Erdos934.HasFarEdges G 4 → (∀ x, G.degree x ≤ 4) →
      G.edgeFinset.card = 208 → Nonempty (H44.Cycle6 G) → False) :
    Erdos934.h 4 4 ≤ 207 := by
  apply h_four_four_le_207_of_excludes_208
  intro n G _ hf hd hm
  have reg := H44.active_regular G hf hd (by omega)
  exact excludes n G hf hd hm (H44.Model208.has_six G ⟨hf,reg,hm⟩)

#print axioms h_four_four_le_207_of_excludes_six

theorem h_four_four_le_207 : Erdos934.h 4 4 ≤ 207 := by
  classical
  unfold Erdos934.h
  apply Nat.sInf_le
  intro n G hd hm
  by_contra hf
  have hdeg (v : Fin n) : G.degree v ≤ 4 := by
    simpa only [SimpleGraph.ncard_neighborSet] using hd v
  have hcard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]
  rw [hcard] at hm
  exact H44.excludes_208 G hf hdeg (H44.remaining_edge_count_207 G hf hdeg hm)

#print axioms h_four_four_le_207
