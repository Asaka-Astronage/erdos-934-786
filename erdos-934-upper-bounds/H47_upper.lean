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

/-! # The degree-seven case of Erdős problem 934

The distance-layer budget and the regularity reduction adapt the corresponding
proofs in `H45_upper.lean`. The counting argument uses rooted, oriented cycles.
-/

set_option maxHeartbeats 1000000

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

namespace Erdos934
open Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def nbr (S : Finset V) (x : V) : Finset V := S.filter (G.Adj x)

omit [Fintype V] [DecidableEq V] in
private lemma mem_nbr {S : Finset V} {x y : V} :
    y ∈ nbr G S x ↔ y ∈ S ∧ G.Adj x y := mem_filter

omit [DecidableEq V] in
private lemma nbr_subset {S : Finset V} {x : V} : nbr G S x ⊆ G.neighborFinset x := by
  intro y hy
  simpa using ((mem_nbr G).mp hy).2

omit [Fintype V] [DecidableEq V] in
private lemma swap_sum (S T : Finset V) {M : Type*} [AddCommMonoid M] (f : V → V → M) :
    (∑ x ∈ S, ∑ y ∈ nbr G T x, f x y) =
    ∑ y ∈ T, ∑ x ∈ nbr G S y, f x y := by
  simp only [nbr, sum_filter]
  rw [sum_comm]
  simp only [G.adj_comm]

private def layer (u : V) (i : ℕ) : Finset V :=
  univ.filter (fun x => G.edist u x = (i : ℕ∞))

private def outer (u : V) (i : ℕ) : Finset V :=
  univ.filter (fun x => (i : ℕ∞) ≤ G.edist u x)

-- Count paths by their final step from the preceding distance layer.
private def paths (u : V) : ℕ → V → ℕ
  | 0, x => if x = u then 1 else 0
  | i+1, x => ∑ y ∈ nbr G (layer G u i) x, paths u i y

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma mem_layer {u x : V} {i : ℕ} :
    x ∈ layer G u i ↔ G.edist u x = (i : ℕ∞) := by simp [layer]

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma mem_outer {u x : V} {i : ℕ} :
    x ∈ outer G u i ↔ (i : ℕ∞) ≤ G.edist u x := by simp [outer]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma dist_step {u x y : V} (h : G.Adj x y) :
    G.edist u y ≤ G.edist u x + 1 := by
  simpa [edist_eq_one_iff_adj.mpr h] using
    (G.edist_triangle (u := u) (v := x) (w := y))

omit [DecidableRel G.Adj] in
private lemma layer_zero (u : V) : layer G u 0 = {u} := by
  ext x
  simpa [layer] using (eq_comm (a := u) (b := x))

omit [DecidableEq V] in
private lemma layer_one (u : V) : layer G u 1 = G.neighborFinset u := by
  ext x
  simp [layer, edist_eq_one_iff_adj]

private lemma paths_one {u x : V} (hx : x ∈ layer G u 1) : paths G u 1 x = 1 := by
  have ha : G.Adj u x := by simpa [layer_one] using hx
  have ha := ha.symm
  simp [paths, layer_zero, nbr, ha]

omit [DecidableEq V] in
private lemma parent {u x : V} {i : ℕ} (hx : x ∈ layer G u (i+1)) :
    (nbr G (layer G u i) x).Nonempty := by
  have he := (mem_layer G).mp hx
  have het : G.edist x u = ((i+1 : ℕ) : ℕ∞) := by rwa [edist_comm]
  obtain ⟨p,hp⟩ := G.exists_walk_of_edist_ne_top (show G.edist x u ≠ ⊤ by simp [het])
  have hl : p.length = i+1 := by exact_mod_cast hp.trans het
  cases p with
  | nil => simp at hl
  | @cons _ y _ hxy q =>
    have hq : q.length = i := by simp [Walk.length_cons] at hl; omega
    refine ⟨y, (mem_nbr G).mpr ⟨(mem_layer G).mpr ?_, hxy⟩⟩
    have hupper : G.edist u y ≤ (i : ℕ∞) := by rw [edist_comm, ← hq]; exact q.edist_le
    have hlower := dist_step G (u := u) hxy.symm
    rw [he] at hlower
    exact le_antisymm hupper (by
      by_contra! hlt
      lift G.edist u y to ℕ using (hlt.trans_le le_top).ne with j hj
      norm_cast at hlt hlower
      omega)

private lemma paths_pos {u x : V} {i : ℕ} (hx : x ∈ layer G u i) :
    1 ≤ paths G u i x := by
  induction i generalizing x with
  | zero =>
    have : x = u := by simpa [layer_zero] using hx
    simp [paths, this]
  | succ i ih =>
    obtain ⟨y,hy⟩ := parent G hx
    exact (ih ((mem_nbr G).mp hy).1).trans (single_le_sum (fun _ _ => Nat.zero_le _) hy)

-- Keep only the first vertices of those paths for the direction-cover argument.
private def directions (u : V) : ℕ → V → Finset V
  | 0, _ => ∅
  | 1, x => {x}
  | i+2, x => (nbr G (layer G u (i+1)) x).biUnion (directions u (i+1))

private lemma directions_card {u x : V} {i : ℕ} (hi : 1 ≤ i) (hx : x ∈ layer G u i) :
    (directions G u i x).card ≤ paths G u i x := by
  induction i generalizing x with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero => simp [directions, paths_one G hx]
    | succ i =>
      apply card_biUnion_le.trans
      exact sum_le_sum fun y hy => ih (by omega) ((mem_nbr G).mp hy).1

private lemma direction_walk {u x v : V} (huv : G.Adj u v) (p : G.Walk x v)
    (hx : x ∈ outer G u (p.length+1)) :
    x ∈ layer G u (p.length+1) ∧ v ∈ directions G u (p.length+1) x := by
  induction p with
  | nil => exact ⟨(mem_layer G).mpr (edist_eq_one_iff_adj.mpr huv), by simp [directions]⟩
  | @cons x y z hxy p ih =>
    have hx' := (mem_outer G).mp hx
    have hy : y ∈ outer G u (p.length+1) := by
      apply (mem_outer G).mpr
      by_contra! hlt
      have hh := dist_step G (u := u) hxy.symm
      lift G.edist u y to ℕ using (hlt.trans_le le_top).ne with j hj
      have hle : ((p.length+1+1 : ℕ) : ℕ∞) ≤ (j : ℕ∞) + 1 :=
        hx'.trans hh
      norm_cast at hlt hle
      omega
    obtain ⟨hyL, hvD⟩ := ih huv hy
    have hh := dist_step G (u := u) hxy.symm
    rw [(mem_layer G).mp hyL] at hh
    refine ⟨(mem_layer G).mpr (le_antisymm (by simpa using hh) hx'), ?_⟩
    exact mem_biUnion.mpr ⟨y, (mem_nbr G).mpr ⟨hyL,hxy⟩, hvD⟩

private def outerDirections (u : V) (t : ℕ) (x : V) : Finset V :=
  if x ∈ layer G u t then directions G u t x else ∅

private lemma outer_direction_cover {u x y : V} {t : ℕ}
    (hf : ¬ HasFarEdges G t) (hx : x ∈ outer G u t) (hy : y ∈ outer G u t)
    (hxy : G.Adj x y) : G.neighborFinset u ⊆ outerDirections G u t x ∪ outerDirections G u t y := by
  classical
  have find {v z : V} (huv : G.Adj u v) (hz : z ∈ outer G u t)
      (hnear : G.edist v z < (t : ℕ∞)) : v ∈ outerDirections G u t z := by
    rw [edist_comm] at hnear
    obtain ⟨p,hp⟩ := G.exists_walk_of_edist_ne_top hnear.ne_top
    have hp' : p.length < t := by exact_mod_cast hp ▸ hnear
    have hz' := (mem_outer G).mp hz
    have hdist := G.edist_triangle (u := u) (v := v) (w := z)
    rw [edist_eq_one_iff_adj.mpr huv, G.edist_comm (u := v) (v := z), ← hp] at hdist
    have hh : (t : ℕ∞) ≤ (1 : ℕ∞) + (p.length : ℕ∞) := hz'.trans hdist
    norm_cast at hh
    have he : p.length + 1 = t := by omega
    obtain ⟨hl,hd⟩ := direction_walk G huv p (he.symm ▸ hz)
    rw [he] at hl hd
    simpa [outerDirections, hl] using hd
  intro v hv
  have huv : G.Adj u v := by simpa using hv
  by_contra hn
  apply hf
  refine ⟨u,v,x,y,huv,hxy,?_⟩
  intro a ha b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (mem_outer G).mp hx
  · exact (mem_outer G).mp hy
  · exact le_of_not_gt fun h => hn (mem_union_left _ (find huv hx h))
  · exact le_of_not_gt fun h => hn (mem_union_right _ (find huv hy h))

private lemma outer_edge_cover {u x y : V} {t : ℕ} (ht : 1 ≤ t)
    (hf : ¬ HasFarEdges G t) (hx : x ∈ outer G u t) (hy : y ∈ outer G u t)
    (hxy : G.Adj x y) :
    G.degree u ≤
      (if x ∈ layer G u t then paths G u t x else 0) +
      (if y ∈ layer G u t then paths G u t y else 0) := by
  have hD z : (outerDirections G u t z).card ≤ if z ∈ layer G u t then paths G u t z else 0 := by
    unfold outerDirections
    split <;> simp_all [directions_card G ht]
  rw [← card_neighborFinset_eq_degree]
  exact (card_le_card (outer_direction_cover G hf hx hy hxy)).trans
    ((card_union_le _ _).trans (Nat.add_le_add (hD _) (hD _)))

private def W (u : V) (i : ℕ) : ℚ :=
  ∑ x ∈ layer G u i, (paths G u i x : ℚ)

private def C (u : V) (i : ℕ) : ℚ :=
  ∑ x ∈ layer G u i, ((nbr G (layer G u (i-1)) x).card : ℚ)

private def H (u : V) (i : ℕ) : ℚ :=
  (∑ x ∈ layer G u i, ((nbr G (layer G u i) x).card : ℚ)) / 2

private def E (u : V) (i : ℕ) : ℚ :=
  (∑ x ∈ outer G u i, ((nbr G (outer G u i) x).card : ℚ)) / 2

private def D (u : V) (i d : ℕ) : ℚ :=
  ∑ x ∈ layer G u i, (paths G u i x : ℚ) * ((d : ℚ) - G.degree x)

private lemma W_one (u : V) : W G u 1 = G.degree u := by
  unfold W
  rw [sum_congr rfl (fun x hx => by rw [paths_one G hx])]
  simp [layer_one, card_neighborFinset_eq_degree]

private lemma paths_ge_parents (u : V) (i : ℕ) (x : V) :
    (nbr G (layer G u i) x).card ≤ paths G u (i+1) x := by
  simp only [paths]
  calc
    _ = ∑ _y ∈ nbr G (layer G u i) x, 1 := by simp
    _ ≤ _ := sum_le_sum fun y hy => paths_pos G ((mem_nbr G).mp hy).1

private lemma C_le_W (u : V) (i : ℕ) : C G u (i+1) ≤ W G u (i+1) := by
  unfold C W
  simp only [Nat.add_sub_cancel]
  apply sum_le_sum
  intro x _
  exact_mod_cast paths_ge_parents G u i x

private lemma W_next (u : V) (i : ℕ) :
    W G u (i+1) =
      ∑ x ∈ layer G u i, (paths G u i x : ℚ) * (nbr G (layer G u (i+1)) x).card := by
  unfold W
  simp only [paths, Nat.cast_sum]
  rw [swap_sum G]
  simp [mul_comm]

-- The parent multiplicity contributes a separate nonnegative loss.
private def parentLoss (u : V) (i : ℕ) : ℚ :=
  ∑ x ∈ layer G u (i+1), (paths G u (i+1) x : ℚ) *
    ((nbr G (layer G u i) x).card - 1 : ℚ)

private lemma parentLoss_nonneg (u : V) (i : ℕ) : 0 ≤ parentLoss G u i := by
  unfold parentLoss
  apply sum_nonneg
  intro x hx
  have hp : (1 : ℚ) ≤ (nbr G (layer G u i) x).card := by
    exact_mod_cast (parent G hx).card_pos
  exact mul_nonneg (by positivity) (by linarith)

private lemma W_loss_with_parents (u : V) (i d : ℕ) :
    W G u (i+2) + 2 * H G u (i+1) + D G u (i+1) d + parentLoss G u i ≤
      ((d : ℚ)-1) * W G u (i+1) := by
  rw [show i+2 = (i+1)+1 by omega, W_next]
  unfold H D W parentLoss
  rw [show ∀ z : ℚ, 2 * (z / 2) = z by intro; ring, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  let S := nbr G (layer G u i) x
  let T := nbr G (layer G u (i+1)) x
  let R := nbr G (layer G u (i+2)) x
  have dis {a b : ℕ} (hab : a ≠ b) : Disjoint (nbr G (layer G u a) x) (nbr G (layer G u b) x) := by
    apply Finset.disjoint_left.mpr
    intro y ha hb
    apply hab
    exact_mod_cast ((mem_layer G).mp ((mem_nbr G).mp ha).1).symm.trans
      ((mem_layer G).mp ((mem_nbr G).mp hb).1)
  have hst : Disjoint S T := dis (by omega)
  have hsr : Disjoint (S ∪ T) R := disjoint_union_left.mpr ⟨dis (by omega),dis (by omega)⟩
  have hcard := card_le_card (union_subset (union_subset (nbr_subset G) (nbr_subset G)) (nbr_subset G) :
    (S ∪ T) ∪ R ⊆ G.neighborFinset x)
  rw [card_union_of_disjoint hsr, card_union_of_disjoint hst, card_neighborFinset_eq_degree] at hcard
  have hcard' : (S.card : ℚ) + T.card + R.card ≤ G.degree x := by exact_mod_cast hcard
  have hpath : (1 : ℚ) ≤ paths G u (i+1) x := by exact_mod_cast paths_pos G hx
  have hn : (0 : ℚ) ≤ T.card := by positivity
  change (paths G u (i+1) x : ℚ) * R.card + T.card +
    (paths G u (i+1) x : ℚ) * (d - G.degree x) +
    (paths G u (i+1) x : ℚ) * (S.card - 1) ≤ _
  nlinarith [mul_nonneg (sub_nonneg.mpr hpath) hn,
    mul_le_mul_of_nonneg_left hcard' (zero_le_one.trans hpath)]

private lemma W_loss (u : V) (i d : ℕ) :
    W G u (i+2) + 2 * H G u (i+1) + D G u (i+1) d ≤ ((d : ℚ)-1) * W G u (i+1) := by
  linarith [W_loss_with_parents G u i d, parentLoss_nonneg G u i]

private def weight (d : ℕ) (b : ℚ) (w : ℕ) : ℚ :=
  if w < d then min 1 (b * w / ((d : ℚ) - w)) else 1

private lemma weight_range {d w : ℕ} {b : ℚ} (hb : 0 ≤ b) :
    0 ≤ weight d b w ∧ weight d b w ≤ 1 := by
  unfold weight
  split
  · rename_i h
    have hd : (w : ℚ) < d := by exact_mod_cast h
    exact ⟨le_min zero_le_one (div_nonneg (by positivity) (by linarith)), min_le_left _ _⟩
  · simp

private lemma weight_budget {d w a : ℕ} {b : ℚ} (hb : 0 ≤ b)
    (haw : a ≤ w) :
    (a : ℚ) + ((d : ℚ)-a) * weight d b w ≤ (1+b)*w := by
  unfold weight
  split
  · rename_i h
    have hd : (0 : ℚ) < (d : ℚ) - w := sub_pos.mpr (by exact_mod_cast h)
    have hc : (a : ℚ) ≤ w := by exact_mod_cast haw
    have h₁ := mul_nonneg (sub_nonneg.mpr hc)
      (sub_nonneg.mpr (min_le_left (1 : ℚ) (b * w / ((d : ℚ)-w))))
    have h₂ := (le_div_iff₀ hd).mp (min_le_right (1 : ℚ) (b * w / ((d : ℚ)-w)))
    nlinarith
  · rename_i h
    have hd : (d : ℚ) ≤ w := by exact_mod_cast le_of_not_gt h
    nlinarith [mul_nonneg hb (show (0 : ℚ) ≤ w by positivity)]

private lemma weight_cover {d w z : ℕ} {b : ℚ} (hb : 0 ≤ b)
    (hprod : ∀ v : ℕ, v ≤ d →
      (v : ℚ) * ((d : ℚ)-v) ≤ b * ((v : ℚ)^2 + ((d : ℚ)-v)^2))
    (h : d ≤ w+z) : 1 ≤ weight d b w + weight d b z := by
  by_cases hw : w < d
  · by_cases hz : z < d
    · have hw' : (w : ℚ) < d := by exact_mod_cast hw
      have hz' : (z : ℚ) < d := by exact_mod_cast hz
      have hsum : (d : ℚ) ≤ (w : ℚ)+z := by exact_mod_cast h
      have hwpos : (0 : ℚ) < w := by linarith
      have hwp := sub_pos.mpr hw'
      have hzp := sub_pos.mpr hz'
      simp only [weight, ite_eq_left hw, ite_eq_left hz]
      rw [min_def, min_def]
      split <;> split
      · norm_num
      · have hn := div_nonneg (show 0 ≤ b * (z : ℚ) by positivity) hzp.le
        linarith
      · have hn := div_nonneg (show 0 ≤ b * (w : ℚ) by positivity) hwp.le
        linarith
      · have hmon : b * ((d : ℚ)-w) / w ≤ b * z / ((d : ℚ)-z) := by
          apply (div_le_div_iff₀ hwpos hzp).mpr
          have hm : ((d : ℚ)-w) * ((d : ℚ)-z) ≤ z * w := by
            nlinarith [mul_nonneg (show (0 : ℚ) ≤ d by positivity) (sub_nonneg.mpr hsum)]
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hm hb
        have hc : 1 ≤ b * w / ((d : ℚ)-w) + b * ((d : ℚ)-w) / w := by
          rw [div_add_div _ _ hwp.ne' hwpos.ne']
          apply (le_div_iff₀ (mul_pos hwp hwpos)).2
          nlinarith [hprod w hw.le]
        linarith
    · have hn := (weight_range (d := d) (w := w) hb).1
      have hz₁ : weight d b z = 1 := by simp [weight, hz]
      rw [hz₁]
      linarith
  · have hn := (weight_range (d := d) (w := z) hb).1
    rw [weight, ite_eq_right hw]
    linarith

omit [DecidableRel G.Adj] in
private lemma outer_split (u : V) (i : ℕ) :
    outer G u i = layer G u i ∪ outer G u (i+1) := by
  ext x
  simp only [mem_outer, mem_layer, mem_union]
  by_cases h : G.edist u x = ⊤
  · simp [h]
  · lift G.edist u x to ℕ using h with j hj
    norm_cast
    omega

omit [DecidableEq V] [DecidableRel G.Adj] in
omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma layer_outer_disjoint (u : V) (i : ℕ) :
    Disjoint (layer G u i) (outer G u (i+1)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have he := (mem_outer G).mp hy
  rw [(mem_layer G).mp hx] at he
  norm_cast at he
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma next_layer {u x y : V} {i : ℕ} (hx : x ∈ layer G u i)
    (hy : y ∈ outer G u (i+1)) (hxy : G.Adj x y) :
    y ∈ layer G u (i+1) := by
  have hh := dist_step G (u := u) hxy
  rw [(mem_layer G).mp hx] at hh
  exact (mem_layer G).mpr (le_antisymm (by simpa using hh) ((mem_outer G).mp hy))

omit [DecidableEq V] in
private lemma cross_layer (u : V) (i : ℕ) :
    (∑ x ∈ outer G u (i+1), ((nbr G (layer G u i) x).card : ℚ)) = C G u (i+1) := by
  unfold C
  simp only [Nat.add_sub_cancel]
  symm
  apply sum_subset
  · intro x hx
    exact (mem_outer G).mpr (le_of_eq ((mem_layer G).mp hx).symm)
  · intro x hx hn
    suffices nbr G (layer G u i) x = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hn (next_layer G ((mem_nbr G).mp hy).1 hx ((mem_nbr G).mp hy).2.symm)

private lemma E_step (u : V) (i : ℕ) :
    E G u i = H G u i + C G u (i+1) + E G u (i+1) := by
  let L := layer G u i
  let U := outer G u (i+1)
  have hd : Disjoint L U := layer_outer_disjoint G u i
  have hn x : nbr G (L ∪ U) x = nbr G L x ∪ nbr G U x := filter_union _ _ _
  have hc x : ((nbr G (L ∪ U) x).card : ℚ) =
      (nbr G L x).card + (nbr G U x).card := by
    have hdis : Disjoint (nbr G L x) (nbr G U x) :=
      hd.mono (filter_subset _ _) (filter_subset _ _)
    rw [hn, card_union_of_disjoint hdis, Nat.cast_add]
  have hs : (∑ x ∈ L, ((nbr G U x).card : ℚ)) =
      ∑ y ∈ U, ((nbr G L y).card : ℚ) := by
    simpa using swap_sum G L U (fun _ _ => (1 : ℚ))
  have hh := cross_layer G u i
  unfold E H
  rw [outer_split G u i, sum_union hd]
  change ((∑ x ∈ L, ((nbr G (L ∪ U) x).card : ℚ)) +
    (∑ x ∈ U, ((nbr G (L ∪ U) x).card : ℚ))) / 2 = _
  simp_rw [hc, sum_add_distrib]
  rw [hs]
  change ( _ + (∑ x ∈ U, ((nbr G L x).card : ℚ)) + _) / 2 = _
  change (∑ x ∈ U, ((nbr G L x).card : ℚ)) = _ at hh
  linarith

private lemma edge_card (u : V) :
    (G.edgeFinset.card : ℚ) = C G u 1 + E G u 1 := by
  have ho : outer G u 0 = univ := by ext x; simp [outer]
  have hn x : nbr G univ x = G.neighborFinset x := by ext y; simp [nbr]
  have hE : E G u 0 = G.edgeFinset.card := by
    unfold E
    rw [ho]
    simp_rw [hn, card_neighborFinset_eq_degree]
    rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
    push_cast
    ring
  have hH : H G u 0 = 0 := by simp [H, layer_zero, nbr]
  rw [← hE, E_step, hH, zero_add]

private lemma outer_budget {u : V} {t d : ℕ} {b : ℚ} (ht : 1 ≤ t) (hb : 0 ≤ b)
    (hprod : ∀ v : ℕ, v ≤ d →
      (v : ℚ) * ((d : ℚ)-v) ≤ b * ((v : ℚ)^2 + ((d : ℚ)-v)^2))
    (hr : G.degree u = d) (hd : ∀ x, G.degree x ≤ d) (hf : ¬ HasFarEdges G t) :
    C G u t + E G u t ≤ (1+b) * W G u t := by
  cases t with
  | zero => omega
  | succ i =>
    let U := outer G u (i+1)
    let L := layer G u i
    let a := fun x => (nbr G L x).card
    let w := fun x => if x ∈ layer G u (i+1) then paths G u (i+1) x else 0
    let f := fun x => weight d b (w x)
    have hC : C G u (i+1) = ∑ x ∈ U, (a x : ℚ) := (cross_layer G u i).symm
    have hW : W G u (i+1) = ∑ x ∈ U, (w x : ℚ) := by
      unfold W
      trans ∑ x ∈ layer G u (i+1), (w x : ℚ)
      · exact sum_congr rfl (fun x hx => by simp [w, hx])
      apply sum_subset (fun x hx => (mem_outer G).mpr (le_of_eq ((mem_layer G).mp hx).symm))
      · intro x hx hn
        simp [w, hn]
    have hE : E G u (i+1) ≤ ∑ x ∈ U, ((nbr G U x).card : ℚ) * f x := by
      have hsum : (∑ x ∈ U, ∑ y ∈ nbr G U x, (1 : ℚ)) ≤
          ∑ x ∈ U, ∑ y ∈ nbr G U x, (f x + f y) := by
        apply sum_le_sum
        intro x hx
        apply sum_le_sum
        intro y hy
        apply weight_cover hb hprod
        rw [← hr]
        exact outer_edge_cover G ht hf hx ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy).2
      have hs := swap_sum G U U (fun _ y => f y)
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hsum
      rw [hs] at hsum
      simp only [sum_const, nsmul_eq_mul] at hsum
      unfold E
      linarith
    rw [hC, hW, mul_sum]
    apply (add_le_add_right hE _).trans
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have haw : a x ≤ w x := by
      dsimp only [w]
      split
      · exact (show a x = ∑ _y ∈ nbr G L x, 1 by simp [a]).le.trans
          (sum_le_sum fun y hy => paths_pos G ((mem_nbr G).mp hy).1)
      · rename_i hn
        suffices nbr G L x = ∅ by simp [a, this]
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hn (next_layer G ((mem_nbr G).mp hy).1 hx ((mem_nbr G).mp hy).2.symm)
    have hdis : Disjoint (nbr G L x) (nbr G U x) :=
      (layer_outer_disjoint G u i).mono (filter_subset _ _) (filter_subset _ _)
    have hcard : a x + (nbr G U x).card ≤ d := by
      change (nbr G L x).card + _ ≤ _
      rw [← card_union_of_disjoint hdis]
      exact (card_le_card (union_subset (nbr_subset G) (nbr_subset G))).trans
        ((card_neighborFinset_eq_degree G x).trans_le (hd x))
    have hcast : (a x : ℚ) + (nbr G U x).card ≤ d := by exact_mod_cast hcard
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith [hcast])
      (weight_range hb).1) _).trans (weight_budget hb haw)

private def coefficient (q K : ℚ) : ℕ → ℚ
  | 0 => K
  | n+1 => 1 + q * coefficient q K n

private lemma coefficient_ge {q K : ℚ} (hq : 1 ≤ q) (hK : 1 ≤ K) (n : ℕ) :
    K ≤ coefficient q K n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change K ≤ 1 + q * coefficient q K n
    nlinarith [mul_nonneg (sub_nonneg.mpr hq)
      (show 0 ≤ coefficient q K n by linarith)]

private lemma coefficient_eq (q K : ℚ) (n : ℕ) :
    coefficient q K n = (∑ i ∈ range n, q^i) + K*q^n := by
  induction n with
  | zero => simp [coefficient]
  | succ n ih =>
    rw [coefficient, ih, sum_range_succ', mul_add, mul_sum, pow_succ]
    simp only [pow_succ, pow_zero]
    ring_nf

private lemma D_nonneg (u : V) (i d : ℕ) (hd : ∀ x, G.degree x ≤ d) :
    0 ≤ D G u i d := by
  unfold D
  exact sum_nonneg fun x _ => mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hd x))

-- Peel the inner layers backward from the weighted outer bound.
private lemma layer_budget {u : V} {d : ℕ} {K : ℚ} (hd₂ : 2 ≤ d)
    (hK : 1 ≤ K) (hd : ∀ x, G.degree x ≤ d) (i k : ℕ)
    (hbase : C G u (i+1+k) + E G u (i+1+k) ≤ K * W G u (i+1+k)) :
    C G u (i+1) + E G u (i+1) ≤ coefficient ((d : ℚ)-1) K k * W G u (i+1) ∧
    (∀ j, k = j+1 → C G u (i+1) + E G u (i+1) +
      coefficient ((d : ℚ)-1) K j * D G u (i+1) d ≤
      coefficient ((d : ℚ)-1) K k * W G u (i+1)) := by
  induction k generalizing i with
  | zero =>
    exact ⟨hbase, fun j hj => by omega⟩
  | succ k ih =>
    have hh := (ih (i+1) (by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hbase)).1
    let A := coefficient ((d : ℚ)-1) K k
    have hd₂' : (2 : ℚ) ≤ d := by exact_mod_cast hd₂
    have hA : 1 ≤ A := hK.trans (coefficient_ge (by linarith) hK k)
    have hloss := mul_le_mul_of_nonneg_left (W_loss G u i d) (show 0 ≤ A by linarith)
    have hH : 0 ≤ H G u (i+1) := by unfold H; positivity
    have hHD : H G u (i+1) ≤ A * (2 * H G u (i+1)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hA) hH]
    have hC := C_le_W G u i
    have hE := E_step G u (i+1)
    have hresult : C G u (i+1) + E G u (i+1) + A * D G u (i+1) d ≤
        coefficient ((d : ℚ)-1) K (k+1) * W G u (i+1) := by
      change _ ≤ (1 + ((d : ℚ)-1) * A) * _
      change _ ≤ A * _ at hh
      linarith
    refine ⟨?_, ?_⟩
    · have hn := mul_nonneg (show 0 ≤ A by linarith) (D_nonneg G u (i+1) d hd)
      linarith
    · intro j hj
      obtain rfl : k = j := by omega
      exact hresult

private lemma max_root_bound {u : V} {d : ℕ} {b : ℚ} (hd₂ : 2 ≤ d) (hb : 0 ≤ b)
    (hprod : ∀ v : ℕ, v ≤ d →
      (v : ℚ) * ((d : ℚ)-v) ≤ b * ((v : ℚ)^2 + ((d : ℚ)-v)^2))
    (hr : G.degree u = d) (hd : ∀ x, G.degree x ≤ d) (k : ℕ)
    (hf : ¬ HasFarEdges G (1+k)) :
    (G.edgeFinset.card : ℚ) ≤ coefficient ((d : ℚ)-1) (1+b) k * d ∧
    (∀ j, k = j+1 → (G.edgeFinset.card : ℚ) +
      coefficient ((d : ℚ)-1) (1+b) j * D G u 1 d ≤
      coefficient ((d : ℚ)-1) (1+b) k * d) := by
  have hbase := outer_budget G (by omega) hb hprod hr hd hf
  have hh := layer_budget G hd₂ (show 1 ≤ 1+b by linarith) hd 0 k (by simpa using hbase)
  simpa only [Nat.zero_add, ← edge_card G u, W_one G u, hr] using hh

/-- The CCJK edge bound before adding one to obtain a threshold. -/
def ccjkBound (t d : ℕ) : ℚ :=
  (∑ i ∈ range (t-1), (d : ℚ) * ((d : ℚ)-1)^i) +
    (3/2 : ℚ) * d * ((d : ℚ)-1)^(t-1)

/-- The edge bound before rounding to a multiple of the odd degree. -/
def oddBound (t d : ℕ) : ℚ :=
  ccjkBound t d - (d : ℚ) * ((d : ℚ)-1)^(t-1) / ((d : ℚ)^2+1)

private def oddWeight (d : ℕ) : ℚ := 1/2 - 1 / ((d : ℚ)^2+1)

private lemma half_product (d v : ℕ) :
    (v : ℚ) * ((d : ℚ)-v) ≤ (1/2 : ℚ) * ((v : ℚ)^2 + ((d : ℚ)-v)^2) := by
  nlinarith [sq_nonneg ((d : ℚ) - 2*v)]

private lemma odd_product {d : ℕ} (hd : Odd d) (v : ℕ) :
    (v : ℚ) * ((d : ℚ)-v) ≤ oddWeight d * ((v : ℚ)^2 + ((d : ℚ)-v)^2) := by
  have hne : d ≠ 2*v := by obtain ⟨a,ha⟩ := hd; omega
  have hs : (1 : ℚ) ≤ ((d : ℚ)-2*v)^2 := by
    rcases lt_or_gt_of_ne hne with hh | hh
    · have hh' : (d : ℚ) + 1 ≤ 2*v := by exact_mod_cast hh
      nlinarith [mul_nonneg (show 0 ≤ 2*(v : ℚ)-d-1 by linarith)
        (show 0 ≤ 2*(v : ℚ)-d+1 by linarith)]
    · have hh' : 2*(v : ℚ) + 1 ≤ d := by exact_mod_cast hh
      nlinarith [mul_nonneg (show 0 ≤ (d : ℚ)-2*v-1 by linarith)
        (show 0 ≤ (d : ℚ)-2*v+1 by linarith)]
  unfold oddWeight
  rw [sub_mul, le_sub_iff_add_le, ← le_sub_iff_add_le', div_mul_eq_mul_div, one_mul]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (d : ℚ))]

private lemma coefficient_ccjk (t d : ℕ) :
    coefficient ((d : ℚ)-1) (1+1/2) (t-1) * d = ccjkBound t d := by
  rw [coefficient_eq, ccjkBound, add_mul, sum_mul]
  simp_rw [mul_comm _ (d : ℚ)]
  ring

private lemma coefficient_odd (t d : ℕ) :
    coefficient ((d : ℚ)-1) (1+oddWeight d) (t-1) * d = oddBound t d := by
  rw [coefficient_eq, oddBound, ccjkBound, oddWeight, add_mul, sum_mul]
  simp_rw [mul_comm _ (d : ℚ)]
  ring

omit [DecidableEq V] in
private lemma edge_nonempty_vertex (hm : G.edgeFinset.Nonempty) : Nonempty V := by
  obtain ⟨e,he⟩ := hm
  induction e using Sym2.ind with | h x y => exact ⟨x⟩

private lemma small_degree (hd : ∀ x, G.degree x ≤ 1) (hf : ¬ HasFarEdges G t) : G.edgeFinset.card ≤ 1 := by
  classical
  have same {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z :=
    (card_le_one.mp (by rw [card_neighborFinset_eq_degree]; exact hd x)) y
      (by simpa using hxy) z (by simpa using hxz)
  have walk_pair {x y z : V} (hxy : G.Adj x y) (p : G.Walk x z) : z = x ∨ z = y := by
    induction p generalizing y with
    | nil => exact Or.inl rfl
    | cons hxw p ih =>
      obtain rfl := same hxy hxw
      exact (ih hxy.symm).symm
  have far {x y z : V} (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y) :
      (t : ℕ∞) ≤ G.edist x z := by
    by_contra! hh
    obtain ⟨p,_⟩ := G.exists_walk_of_edist_ne_top hh.ne_top
    exact (walk_pair hxy p).elim hzx hzy
  apply card_le_one.mpr
  intro e he f hf'
  induction e using Sym2.ind with
  | h x y =>
    induction f using Sym2.ind with
    | h z w =>
      have hxy : G.Adj x y := by simpa using he
      have hzw : G.Adj z w := by simpa using hf'
      by_contra hn
      have hzX : z ≠ x := fun h => by subst z; obtain rfl := same hxy hzw; exact hn rfl
      have hzY : z ≠ y := fun h => by subst z; obtain rfl := same hxy.symm hzw; exact hn Sym2.eq_swap
      have hwX : w ≠ x := fun h => by subst w; obtain rfl := same hxy hzw.symm; exact hn Sym2.eq_swap
      have hwY : w ≠ y := fun h => by subst w; obtain rfl := same hxy.symm hzw.symm; exact hn rfl
      apply hf
      refine ⟨x,y,z,w,hxy,hzw,?_⟩
      intro a ha b hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact far hxy hzX hzY
      · exact far hxy hwX hwY
      · exact far hxy.symm hzY hzX
      · exact far hxy.symm hwY hwX

private lemma ccjk_mono {t k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    ccjkBound t k ≤ ccjkBound t d := by
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hkd' : (k : ℚ) ≤ d := by exact_mod_cast hkd
  have hpow (i : ℕ) : ((k : ℚ)-1)^i ≤ ((d : ℚ)-1)^i :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  unfold ccjkBound
  gcongr

private lemma ccjk_ge_one {t d : ℕ} (hd : 2 ≤ d) : 1 ≤ ccjkBound t d := by
  have hd' : (2 : ℚ) ≤ d := by exact_mod_cast hd
  have hp : 1 ≤ ((d : ℚ)-1)^(t-1) := one_le_pow₀ (by linarith)
  unfold ccjkBound
  have hs : 0 ≤ ∑ i ∈ range (t-1), (d : ℚ) * ((d : ℚ)-1)^i :=
    sum_nonneg fun i _ => mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  nlinarith [mul_nonneg (show 0 ≤ (d : ℚ) - 2 by linarith)
    (show 0 ≤ ((d : ℚ)-1)^(t-1) - 1 by linarith)]

private lemma graph_ccjk {t d : ℕ} (ht : 1 ≤ t) (hd₂ : 2 ≤ d)
    (hd : ∀ x, G.degree x ≤ d) (hf : ¬ HasFarEdges G t) :
    (G.edgeFinset.card : ℚ) ≤ ccjkBound t d := by
  by_cases hm : G.edgeFinset.Nonempty
  · obtain ⟨v⟩ := edge_nonempty_vertex G hm
    obtain ⟨u, _, hu⟩ := exists_max_image (univ : Finset V) (fun x => G.degree x) ⟨v, mem_univ v⟩
    have hmax x := hu x (mem_univ x)
    by_cases hk : 2 ≤ G.degree u
    · have hh := (max_root_bound G hk (show (0 : ℚ) ≤ 1/2 by norm_num)
        (fun v _ => half_product (G.degree u) v) rfl hmax (t-1)
        (by rwa [Nat.add_sub_of_le ht])).1
      rw [coefficient_ccjk] at hh
      exact hh.trans (ccjk_mono (by omega) (hd u))
    · have hh := small_degree G (fun x => (hmax x).trans (by omega)) hf
      exact (show (G.edgeFinset.card : ℚ) ≤ 1 by exact_mod_cast hh).trans (ccjk_ge_one hd₂)
  · have hh : G.edgeFinset.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hm)
    rw [hh]
    simpa using zero_le_one.trans (ccjk_ge_one (t := t) hd₂)

private lemma oddWeight_ge {d : ℕ} (hd : 3 ≤ d) : (2/5 : ℚ) ≤ oddWeight d := by
  have hd' : (3 : ℚ) ≤ d := by exact_mod_cast hd
  unfold oddWeight
  have hh : 1 / ((d : ℚ)^2+1) ≤ 1/10 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (show 0 ≤ (d : ℚ)-3 by linarith) (show 0 ≤ (d : ℚ)+3 by positivity)]
  linarith

private lemma bound_gap {t d : ℕ} (ht : 3 ≤ t) (hd : 3 ≤ d) :
    ccjkBound t (d-1) + d ≤ oddBound t d := by
  have hd' : (3 : ℚ) ≤ d := by exact_mod_cast hd
  have hsub : ((d-1 : ℕ) : ℚ) = (d : ℚ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hpow (i : ℕ) : ((d : ℚ)-2)^i ≤ ((d : ℚ)-1)^i :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hs : (∑ i ∈ range (t-1), ((d : ℚ)-1) * ((d : ℚ)-2)^i) ≤
      ∑ i ∈ range (t-1), (d : ℚ) * ((d : ℚ)-1)^i := by
    apply sum_le_sum
    intro i hi
    exact mul_le_mul (by linarith) (hpow i) (pow_nonneg (by linarith) _) (by positivity)
  have hp : ((d : ℚ)-1)^2 ≤ ((d : ℚ)-1)^(t-1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hrat : (d : ℚ) / ((d : ℚ)^2+1) ≤ 3/10 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (show 0 ≤ (d : ℚ)-3 by linarith) (show 0 ≤ 3*(d : ℚ)-1 by linarith)]
  have hbig : (d : ℚ) ≤ (6/5 : ℚ) * ((d : ℚ)-1)^(t-1) := by
    nlinarith [mul_nonneg (show 0 ≤ (d : ℚ)-3 by linarith) (show 0 ≤ (d : ℚ)-1 by linarith)]
  have hlast := mul_le_mul_of_nonneg_left (hpow (t-1)) (show 0 ≤ (3/2 : ℚ)*((d : ℚ)-1) by linarith)
  have hpen := mul_le_mul_of_nonneg_right hrat (pow_nonneg (show 0 ≤ (d : ℚ)-1 by linarith) (t-1))
  unfold oddBound ccjkBound
  rw [hsub, show (d : ℚ)-1-1 = (d : ℚ)-2 by ring]
  rw [show (d : ℚ) * ((d : ℚ)-1)^(t-1) / ((d : ℚ)^2+1) =
    ((d : ℚ) / ((d : ℚ)^2+1)) * ((d : ℚ)-1)^(t-1) by ring]
  linarith

omit [DecidableEq V] in
private lemma full_support {u : V} {d t : ℕ} (hd : 3 ≤ d) (hu : G.degree u = d)
    (hf : ¬ HasFarEdges G t) (hclosed : ∀ x y, G.degree x = d → G.Adj x y → G.degree y = d) :
    ∀ z, 0 < G.degree z → G.degree z = d := by
  have closed_walk {x y : V} (p : G.Walk x y) (hx : G.degree x = d) : G.degree y = d := by
    induction p with
    | nil => exact hx
    | cons ha p ih => exact ih (hclosed _ _ hx ha)
  have far {x y : V} (hx : G.degree x = d) (hy : G.degree y ≠ d) :
      (t : ℕ∞) ≤ G.edist x y := by
    by_contra! hh
    obtain ⟨p,_⟩ := G.exists_walk_of_edist_ne_top hh.ne_top
    exact hy (closed_walk p hx)
  intro z hz
  by_contra hn
  obtain ⟨v,hv⟩ : (G.neighborFinset u).Nonempty := by
    apply card_pos.mp
    rw [card_neighborFinset_eq_degree, hu]
    omega
  obtain ⟨w,hw⟩ : (G.neighborFinset z).Nonempty := by rwa [← card_pos, card_neighborFinset_eq_degree]
  have huv : G.Adj u v := by simpa using hv
  have hzw : G.Adj z w := by simpa using hw
  have hv' := hclosed u v hu huv
  have hw' : G.degree w ≠ d := fun h => hn (hclosed w z h hzw.symm)
  apply hf
  refine ⟨u,v,z,w,huv,hzw,?_⟩
  intro a ha b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact far hu hn
  · exact far hu hw'
  · exact far hv' hn
  · exact far hv' hw'

omit [DecidableEq V] in
private lemma regular_dvd {d : ℕ} (hodd : Odd d)
    (hreg : ∀ x, 0 < G.degree x → G.degree x = d) : d ∣ G.edgeFinset.card := by
  let S := (univ : Finset V).filter (fun x => 0 < G.degree x)
  have hsum : (∑ x ∈ S, G.degree x) = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact sum_subset (subset_univ _) (by simp [S])
  have heq : (∑ x ∈ S, G.degree x) = d * S.card := by
    trans ∑ _x ∈ S, d
    · exact sum_congr rfl (fun x hx => hreg x (mem_filter.mp hx).2)
    · simp [Nat.mul_comm]
  exact (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left ⟨S.card, hsum.symm.trans heq⟩

private lemma D_one_ge {u v : V} {d : ℕ} (huv : G.Adj u v) (hv : G.degree v < d)
    (hd : ∀ x, G.degree x ≤ d) : 1 ≤ D G u 1 d := by
  have hvl : v ∈ layer G u 1 := (mem_layer G).mpr (edist_eq_one_iff_adj.mpr huv)
  unfold D
  apply le_trans _ (single_le_sum (fun x _ => mul_nonneg (by positivity)
    (sub_nonneg.mpr (by exact_mod_cast hd x))) hvl)
  rw [paths_one G hvl]
  have hh : (G.degree v : ℚ) + 1 ≤ d := by exact_mod_cast hv
  push_cast
  linarith

private lemma graph_odd {t d : ℕ} (ht : 3 ≤ t) (hd₃ : 3 ≤ d) (hodd : Odd d)
    (hd : ∀ x, G.degree x ≤ d) (hf : ¬ HasFarEdges G t) :
    G.edgeFinset.card ≤ d * ⌊oddBound t d / d⌋₊ := by
  have hd' : (3 : ℚ) ≤ d := by exact_mod_cast hd₃
  have hdpos : (0 : ℚ) < d := by linarith
  have round_loss (hh : (G.edgeFinset.card : ℚ) + d ≤ oddBound t d) :
      G.edgeFinset.card ≤ d * ⌊oddBound t d / d⌋₊ := by
    have hfloor := Nat.lt_floor_add_one (oddBound t d / d)
    have hm := (div_lt_iff₀ hdpos).mp hfloor
    have hcast : (G.edgeFinset.card : ℚ) ≤ (d : ℚ) * ⌊oddBound t d / d⌋₊ := by linarith
    exact_mod_cast hcast
  by_cases hfull : ∃ u, G.degree u = d
  · obtain ⟨u,hu⟩ := hfull
    have hb := oddWeight_ge hd₃
    have bound (x : V) (hx : G.degree x = d) :=
      max_root_bound G (u := x) (by omega) (show 0 ≤ oddWeight d by linarith)
        (fun v _ => odd_product hodd v) hx hd (t-1)
        (by rwa [Nat.add_sub_of_le (show 1 ≤ t by omega)])
    by_cases hclosed : ∀ x y, G.degree x = d → G.Adj x y → G.degree y = d
    · obtain ⟨k,hk⟩ := regular_dvd G hodd (full_support G hd₃ hu hf hclosed)
      have hh := (bound u hu).1
      rw [coefficient_odd, hk, Nat.cast_mul] at hh
      have hk' : k ≤ ⌊oddBound t d / d⌋₊ := Nat.le_floor ((le_div_iff₀ hdpos).mpr
        (by simpa only [mul_comm (k : ℚ)] using hh))
      exact hk ▸ Nat.mul_le_mul_left d hk'
    · push Not at hclosed
      obtain ⟨x,y,hx,hxy,hy⟩ := hclosed
      have hh := (bound x hx).2 (t-2) (by omega)
      rw [coefficient_odd] at hh
      apply round_loss
      obtain ⟨j,hj⟩ : ∃ j, t-2 = j+1 := ⟨t-3, by omega⟩
      let K := 1 + oddWeight d
      have hK : 1 ≤ K := by dsimp [K]; linarith
      have hj' := coefficient_ge (show 1 ≤ (d : ℚ)-1 by linarith) hK j
      have ha : (d : ℚ) ≤ coefficient ((d : ℚ)-1) K (t-2) := by
        rw [hj, coefficient]
        nlinarith [mul_nonneg (sub_nonneg.mpr hj') (show 0 ≤ (d : ℚ)-1 by linarith)]
      have hD := D_one_ge G hxy (lt_of_le_of_ne (hd y) hy) hd
      have hmul := mul_le_mul ha hD (by norm_num) (hdpos.le.trans ha)
      change (_ : ℚ) ≤ coefficient ((d : ℚ)-1) (1 + oddWeight d) (t-2) * D G x 1 d at hmul
      linarith
  · push Not at hfull
    have hc := graph_ccjk G (d := d-1) (by omega) (by omega) (fun x => by have := hd x; have := hfull x; omega) hf
    exact round_loss (le_trans (add_le_add_left hc _) (bound_gap ht hd₃))

private lemma threshold {t d m : ℕ}
    (hm : ∀ n (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ x, G.degree x ≤ d) → ¬ HasFarEdges G t → G.edgeFinset.card ≤ m) :
    h t d ≤ 1+m := by
  classical
  unfold h
  apply Nat.sInf_le
  intro n G hd he
  by_contra hf
  have hh := hm n G (fun x => by
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    exact hd x) hf
  rw [← coe_edgeFinset, Set.ncard_coe_finset] at he
  omega

/-- The original CCJK upper bound as an integer edge threshold. -/
theorem h_le_ccjk {t d : ℕ} (ht : 1 ≤ t) (hd : 2 ≤ d) :
    h t d ≤ 1 + ⌊ccjkBound t d⌋₊ :=
  threshold (fun _ G _ hdeg hf => Nat.le_floor (graph_ccjk G ht hd hdeg hf))

/-- The improved CCJK upper bound for all odd degrees and distances at least three. -/
theorem h_le_odd {t d : ℕ} (ht : 3 ≤ t) (hd : 3 ≤ d) (hodd : Odd d) :
    h t d ≤ 1 + d * ⌊oddBound t d / d⌋₊ :=
  threshold (fun _ G _ hdeg hf => graph_odd G ht hd hodd hdeg hf)

/-! ## The degree-seven boundary -/

private def active : Finset V := univ.filter (fun x => 0 < G.degree x)

omit [DecidableEq V] in
private lemma mem_active {x : V} : x ∈ active G ↔ 0 < G.degree x := by
  simp [active]

omit [DecidableEq V] in
private lemma adj_active {x y : V} (h : G.Adj x y) : x ∈ active G := by
  apply (mem_active G).mpr
  exact card_pos.mpr ⟨y, by simpa using h⟩

private lemma large_regular_seven (hd : ∀ x, G.degree x ≤ 7)
    (hf : ¬ HasFarEdges G 4) (hm : 2528 ≤ G.edgeFinset.card) :
    G.edgeFinset.card = 2534 ∧ ∀ x ∈ active G, G.degree x = 7 := by
  have hodd : Odd (7 : ℕ) := ⟨3, rfl⟩
  have hb : 0 ≤ oddWeight 7 := by norm_num [oddWeight]
  have hfull : ∃ u, G.degree u = 7 := by
    by_contra! hn
    have h := graph_ccjk G (t := 4) (d := 6) (by decide) (by decide)
      (fun x => Nat.lt_succ_iff.mp (lt_of_le_of_ne (hd x) (hn x))) hf
    norm_num [ccjkBound, Finset.sum_range_succ] at h
    omega
  obtain ⟨u, hu⟩ := hfull
  have bound (x : V) (hx : G.degree x = 7) :=
    max_root_bound G (u := x) (d := 7) (by decide) hb
      (fun v _ => odd_product hodd v) hx hd 3 hf
  have hclosed : ∀ x y, G.degree x = 7 → G.Adj x y → G.degree y = 7 := by
    by_contra! hn
    obtain ⟨x,y,hx,hxy,hy⟩ := hn
    have hh := (bound x hx).2 2 rfl
    have hD := D_one_ge G hxy (lt_of_le_of_ne (hd y) hy) hd
    have hm' : (2528 : ℚ) ≤ G.edgeFinset.card := by exact_mod_cast hm
    norm_num [coefficient, oddWeight] at hh
    linarith
  have reg x (hx : x ∈ active G) :=
    full_support G (by decide : 3 ≤ 7) hu hf hclosed x ((mem_active G).mp hx)
  have hdiv := regular_dvd G hodd (fun x hx => reg x ((mem_active G).mpr hx))
  have h := (bound u hu).1
  norm_num [coefficient, oddWeight] at h
  have h2541' : (G.edgeFinset.card : ℚ) < 2541 := by linarith
  have h2541 : G.edgeFinset.card < 2541 := by exact_mod_cast h2541'
  exact ⟨by omega, reg⟩


private lemma parentLoss_ge_two {u x : V} {i : ℕ} (hx : x ∈ layer G u (i+1))
    (hp : 2 ≤ (nbr G (layer G u i) x).card) : 2 ≤ parentLoss G u i := by
  unfold parentLoss
  apply le_trans _ (single_le_sum (fun y hy => ?_) hx)
  · have hcard : (2 : ℚ) ≤ (nbr G (layer G u i) x).card := by exact_mod_cast hp
    have hpaths : (2 : ℚ) ≤ paths G u (i+1) x := by
      exact_mod_cast hp.trans (paths_ge_parents G u i x)
    nlinarith [mul_nonneg (show 0 ≤ (paths G u (i+1) x : ℚ) - 2 by linarith)
      (show 0 ≤ ((nbr G (layer G u i) x).card : ℚ) - 2 by linarith)]
  · have hcard : (1 : ℚ) ≤ (nbr G (layer G u i) y).card := by
      exact_mod_cast (parent G hy).card_pos
    exact mul_nonneg (by positivity) (by linarith)

-- The loss budget is scaled by 25 to use integer coefficients.
private lemma short_budget_seven {u : V} (hu : G.degree u = 7)
    (hd : ∀ x, G.degree x ≤ 7) (hf : ¬ HasFarEdges G 4)
    (hm : G.edgeFinset.card = 2534) :
    2989 * H G u 1 + 469 * H G u 2 + 49 * H G u 3 +
      1507 * parentLoss G u 0 + 247 * parentLoss G u 1 + 37 * parentLoss G u 2 ≤ 119 := by
  have hodd : Odd (7 : ℕ) := ⟨3, rfl⟩
  have hb := outer_budget G (u := u) (t := 4) (d := 7) (by decide)
    (show 0 ≤ oddWeight 7 by norm_num [oddWeight]) (fun v _ => odd_product hodd v) hu hd hf
  norm_num [oddWeight] at hb
  have h₁ := W_loss_with_parents G u 0 7
  have h₂ := W_loss_with_parents G u 1 7
  have h₃ := W_loss_with_parents G u 2 7
  have d₁ := D_nonneg G u 1 7 hd
  have d₂ := D_nonneg G u 2 7 hd
  have d₃ := D_nonneg G u 3 7 hd
  have c₁ := C_le_W G u 0
  have c₂ := C_le_W G u 1
  have c₃ := C_le_W G u 2
  have he := edge_card G u
  rw [E_step G u 1, E_step G u 2, E_step G u 3, hm] at he
  have hw := W_one G u
  rw [hu] at hw
  norm_num at h₁ h₂ h₃ he d₁ d₂ d₃ c₁ c₂ c₃ hw
  linarith

private def within (u : V) (i : ℕ) : ℕ :=
  ∑ x ∈ layer G u i, (nbr G (layer G u i) x).card

omit [DecidableEq V] in
private lemma H_eq_within (u : V) (i : ℕ) : H G u i = (within G u i : ℚ) / 2 := by
  simp [H, within]

private structure ShortLayers : Prop where
  unique : ∀ u i, i < 2 → ∀ x ∈ layer G u (i+1),
    (nbr G (layer G u i) x).card = 1
  independent : ∀ u i, 1 ≤ i → i ≤ 2 → within G u i = 0

private lemma shortLayers_seven (reg : ∀ x : V, G.degree x = 7)
    (hf : ¬ HasFarEdges G 4) (hm : G.edgeFinset.card = 2534) : ShortLayers G := by
  have localBudget u := short_budget_seven G (reg u) (fun x => (reg x).le) hf hm
  have hH u i : 0 ≤ H G u i := by unfold H; positivity
  have hP u i := parentLoss_nonneg G u i
  constructor
  · intro u i hi x hx
    have hpos := (parent G hx).card_pos
    by_contra hn
    have hp := parentLoss_ge_two G hx (by omega)
    have hb := localBudget u
    interval_cases i <;> linarith [hH u 1, hH u 2, hH u 3, hP u 0, hP u 1, hP u 2]
  · intro u i hi hi'
    have hb := localBudget u
    have hlt : (within G u i : ℚ) < 1 := by
      interval_cases i
      · rw [H_eq_within G u 1] at hb
        linarith [hH u 2, hH u 3, hP u 0, hP u 1, hP u 2]
      · rw [H_eq_within G u 2] at hb
        linarith [hH u 1, hH u 3, hP u 0, hP u 1, hP u 2]
    have : within G u i < 1 := by exact_mod_cast hlt
    omega

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma layer_ne {u x y : V} {i j : ℕ} (h : i ≠ j)
    (hx : x ∈ layer G u i) (hy : y ∈ layer G u j) : x ≠ y := by
  rintro rfl
  apply h
  exact_mod_cast ((mem_layer G).mp hx).symm.trans ((mem_layer G).mp hy)

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma adj_layer_bounds {u x y : V} {i : ℕ} (hx : x ∈ layer G u i)
    (hxy : G.Adj x y) : ∃ j, y ∈ layer G u j ∧ j ≤ i+1 ∧ i ≤ j+1 := by
  have h₁ := dist_step G (u := u) hxy
  have h₂ := dist_step G (u := u) hxy.symm
  rw [(mem_layer G).mp hx] at h₁ h₂
  have htop : G.edist u y ≠ ⊤ := by
    intro h
    rw [h] at h₁
    simp at h₁
  lift G.edist u y to ℕ using htop with j hj
  norm_cast at h₁ h₂
  exact ⟨j, (mem_layer G).mpr hj.symm, h₁, h₂⟩

omit [DecidableEq V] in
private lemma parent_ident {u x y z : V} {i : ℕ}
    (hcard : (nbr G (layer G u i) x).card = 1)
    (hy : y ∈ layer G u i) (hz : z ∈ layer G u i)
    (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z :=
  card_le_one.mp hcard.le y ((mem_nbr G).mpr ⟨hy,hxy⟩) z ((mem_nbr G).mpr ⟨hz,hxz⟩)

omit [DecidableEq V] in
private lemma within_pos {u y z : V} {i : ℕ} (hy : y ∈ layer G u i)
    (hz : z ∈ layer G u i) (hyz : G.Adj y z) : 0 < within G u i :=
by
  unfold within
  exact (card_pos.mpr ⟨z, (mem_nbr G).mpr ⟨hz,hyz⟩⟩).trans_le
    (single_le_sum (f := fun x => (nbr G (layer G u i) x).card) (fun _ _ => Nat.zero_le _) hy)

omit [DecidableEq V] in
private lemma step_layers (tree : ShortLayers G) {u a b c : V} {i : ℕ} (hi : i < 2)
    (ha : a ∈ layer G u i) (hb : b ∈ layer G u (i+1))
    (hab : G.Adj a b) (hbc : G.Adj b c) (hne : a ≠ c) :
    c ∈ layer G u (i+1) ∨ c ∈ layer G u (i+2) := by
  obtain ⟨j,hj,h₁,h₂⟩ := adj_layer_bounds G hb hbc
  have : j = i ∨ j = i+1 ∨ j = i+2 := by omega
  rcases this with h | h | h <;> rw [h] at hj
  · exact (hne (parent_ident G (tree.unique u i hi b hb) ha hj hab.symm hbc)).elim
  · exact Or.inl hj
  · exact Or.inr hj

omit [DecidableEq V] in
private lemma two_steps (tree : ShortLayers G) {u a b : V}
    (h₀ : G.Adj u a) (h₁ : G.Adj a b) (hub : u ≠ b) :
    a ∈ layer G u 1 ∧ b ∈ layer G u 2 := by
  have hu : u ∈ layer G u 0 := (mem_layer G).mpr edist_self
  have ha : a ∈ layer G u 1 := (mem_layer G).mpr (edist_eq_one_iff_adj.mpr h₀)
  have hb : b ∈ layer G u 2 := (step_layers G tree (by decide) hu ha h₀ h₁ hub).resolve_left
    fun h => (Nat.ne_of_gt (within_pos G ha h h₁)) (tree.independent u 1 (by decide) (by decide))
  exact ⟨ha, hb⟩

omit [DecidableEq V] in
private lemma three_steps (tree : ShortLayers G) {u a b c : V}
    (h₀ : G.Adj u a) (h₁ : G.Adj a b) (h₂ : G.Adj b c) (hub : u ≠ b) (hac : a ≠ c) :
    a ∈ layer G u 1 ∧ b ∈ layer G u 2 ∧ c ∈ layer G u 3 := by
  obtain ⟨ha,hb⟩ := two_steps G tree h₀ h₁ hub
  have hc : c ∈ layer G u 3 := (step_layers G tree (by decide) ha hb h₁ h₂ hac).resolve_left
    fun h => (Nat.ne_of_gt (within_pos G hb h h₂)) (tree.independent u 2 (by decide) (by decide))
  exact ⟨ha, hb, hc⟩

omit [DecidableEq V] in
private lemma egirth_ge_six (tree : ShortLayers G) : (6 : ℕ∞) ≤ G.egirth := by
  apply le_egirth.mpr
  intro u w hw
  suffices 6 ≤ w.length by exact_mod_cast this
  by_contra! h
  have hlen := hw.three_le_length
  let p := w.getVert
  have adj (i : ℕ) (hi : i < w.length) : G.Adj (p i) (p (i+1)) :=
    w.adj_getVert_succ hi
  have ne (i j : ℕ) (hi : i < w.length) (hj : j < w.length) (hij : i ≠ j) :
      p i ≠ p j := fun he => hij (hw.getVert_injOn' hi hj he)
  have last : G.Adj (p (w.length-1)) (p 0) := by
    have he := w.adj_getVert_succ (i := w.length-1) (by omega)
    simpa [p, Nat.sub_add_cancel (show 1 ≤ w.length by omega)] using he
  have hcases : w.length = 3 ∨ w.length = 4 ∨ w.length = 5 := by omega
  rcases hcases with h₃ | h₄ | h₅
  · have h₂ := (two_steps G tree (adj 0 (by omega)) (adj 1 (by omega))
      (ne 0 2 (by omega) (by omega) (by decide))).2
    have hl : G.Adj (p 2) (p 0) := by simpa [h₃] using last
    have h₂' := (mem_layer G).mpr (edist_eq_one_iff_adj.mpr hl.symm)
    exact layer_ne G (by decide : 2 ≠ 1) h₂ h₂' rfl
  · obtain ⟨h₁,h₂⟩ := two_steps G tree (adj 0 (by omega)) (adj 1 (by omega))
      (ne 0 2 (by omega) (by omega) (by decide))
    have hl : G.Adj (p 3) (p 0) := by simpa [h₄] using last
    have hm := (mem_layer G).mpr (edist_eq_one_iff_adj.mpr hl.symm)
    exact ne 1 3 (by omega) (by omega) (by decide)
      (parent_ident G (tree.unique (p 0) 1 (by decide) (p 2) h₂) h₁ hm
        (adj 1 (by omega)).symm (adj 2 (by omega)))
  · have h₂ := (two_steps G tree (adj 0 (by omega)) (adj 1 (by omega))
      (ne 0 2 (by omega) (by omega) (by decide))).2
    have hl : G.Adj (p 4) (p 0) := by simpa [h₅] using last
    have h₃ := (two_steps G tree hl.symm (adj 3 (by omega)).symm
      (ne 0 3 (by omega) (by omega) (by decide))).2
    exact (Nat.ne_of_gt (within_pos G h₂ h₃ (adj 2 (by omega))))
      (tree.independent (p 0) 2 (by decide) (by decide))

private def orientedEdges (S : Finset V) : Finset (V × V) :=
  (S ×ˢ S).filter (fun e => G.Adj e.1 e.2)

omit [Fintype V] [DecidableEq V] in
private lemma mem_orientedEdges {S : Finset V} {x y : V} :
    (x,y) ∈ orientedEdges G S ↔ x ∈ S ∧ y ∈ S ∧ G.Adj x y := by
  simp [orientedEdges, and_assoc]

omit [Fintype V] [DecidableEq V] in
private lemma sum_orientedEdges (S : Finset V) {M : Type*} [AddCommMonoid M]
    (f : V × V → M) :
    ∑ e ∈ orientedEdges G S, f e = ∑ x ∈ S, ∑ y ∈ nbr G S x, f (x,y) := by
  simp only [orientedEdges, nbr, sum_filter, sum_product]

omit [Fintype V] [DecidableEq V] in
private lemma card_orientedEdges (S : Finset V) :
    (orientedEdges G S).card = ∑ x ∈ S, (nbr G S x).card := by
  simpa using sum_orientedEdges G S (fun _ => (1 : ℕ))

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma layer_outer {u x : V} {i : ℕ} (hx : x ∈ layer G u i) :
    x ∈ outer G u i := (mem_outer G).mpr (le_of_eq ((mem_layer G).mp hx).symm)

omit [DecidableEq V] in
private lemma three_chain {u c : V} (hc : c ∈ layer G u 3) :
    ∃ a b : V, a ∈ layer G u 1 ∧ b ∈ layer G u 2 ∧
      G.Adj u a ∧ G.Adj a b ∧ G.Adj b c := by
  obtain ⟨b,hb⟩ := parent G hc
  obtain ⟨hb,hcb⟩ := (mem_nbr G).mp hb
  obtain ⟨a,ha⟩ := parent G hb
  obtain ⟨ha,hba⟩ := (mem_nbr G).mp ha
  exact ⟨a,b,ha,hb,edist_eq_one_iff_adj.mp ((mem_layer G).mp ha),hba.symm,hcb.symm⟩

private lemma directions_four {u v x : V} :
    v ∈ directions G u 4 x ↔ ∃ b c : V, v ∈ layer G u 1 ∧
      b ∈ layer G u 2 ∧ c ∈ layer G u 3 ∧ G.Adj v b ∧ G.Adj b c ∧ G.Adj c x := by
  simp only [directions, mem_biUnion, mem_nbr, mem_singleton]
  constructor
  · rintro ⟨c,⟨hc,hxc⟩,b,⟨hb,hcb⟩,a,⟨ha,hba⟩,rfl⟩
    exact ⟨b,c,ha,hb,hc,hba.symm,hcb.symm,hxc.symm⟩
  · rintro ⟨b,c,hv,hb,hc,hvb,hbc,hcx⟩
    exact ⟨c,⟨hc,hcx.symm⟩,b,⟨hb,hbc.symm⟩,v,⟨hv,hvb.symm⟩,rfl⟩

private lemma directions_four_nonempty {u x : V} (hx : x ∈ outer G u 4)
    (h : (directions G u 4 x).Nonempty) : x ∈ layer G u 4 := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨_,_,_,_,hc,_,_,hcx⟩ := (directions_four G).mp hv
  exact next_layer G hc hx hcx

private def aCount (u x : V) : ℕ := (nbr G (layer G u 3) x).card


private lemma neighbor_layer_card {u x : V} {i : ℕ} (hx : x ∈ layer G u (i+1)) :
    (nbr G (layer G u i) x).card + (nbr G (layer G u (i+1)) x).card +
      (nbr G (layer G u (i+2)) x).card = G.degree x := by
  let S := nbr G (layer G u i) x
  let T := nbr G (layer G u (i+1)) x
  let R := nbr G (layer G u (i+2)) x
  have hdis {a b : ℕ} (h : a ≠ b) :
      Disjoint (nbr G (layer G u a) x) (nbr G (layer G u b) x) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    exact layer_ne G h ((mem_nbr G).mp hz).1 ((mem_nbr G).mp hz').1 rfl
  have hcover : (S ∪ T) ∪ R = G.neighborFinset x := by
    apply Subset.antisymm (union_subset (union_subset (nbr_subset G) (nbr_subset G)) (nbr_subset G))
    intro z hz
    have hxz : G.Adj x z := by simpa using hz
    obtain ⟨j,hj,h₁,h₂⟩ := adj_layer_bounds G hx hxz
    have he : j = i ∨ j = i+1 ∨ j = i+2 := by omega
    rcases he with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ ((mem_nbr G).mpr ⟨hj,hxz⟩ : z ∈ S))
    · exact mem_union_left _ (mem_union_right _ ((mem_nbr G).mpr ⟨hj,hxz⟩ : z ∈ T))
    · exact mem_union_right _ ((mem_nbr G).mpr ⟨hj,hxz⟩ : z ∈ R)
  rw [← card_neighborFinset_eq_degree, ← hcover,
    card_union_of_disjoint (disjoint_union_left.mpr ⟨hdis (by omega),hdis (by omega)⟩),
    card_union_of_disjoint (hdis (by omega))]

private lemma outer_neighbor_card {u x : V} (hx : x ∈ outer G u 4) :
    aCount G u x + (nbr G (outer G u 4) x).card = G.degree x := by
  let A := nbr G (layer G u 3) x
  let B := nbr G (outer G u 4) x
  have hdis : Disjoint A B := (layer_outer_disjoint G u 3).mono (filter_subset _ _) (filter_subset _ _)
  have hcover : A ∪ B = G.neighborFinset x := by
    apply Subset.antisymm (union_subset (nbr_subset G) (nbr_subset G))
    intro y hy
    have hxy : G.Adj x y := by simpa using hy
    by_cases hy4 : y ∈ outer G u 4
    · exact mem_union_right _ ((mem_nbr G).mpr ⟨hy4,hxy⟩ : y ∈ B)
    · have hlt : G.edist u y < 4 := lt_of_not_ge (fun h => hy4 ((mem_outer G).mpr h))
      have hb := ((mem_outer G).mp hx).trans (dist_step G (u := u) hxy.symm)
      lift G.edist u y to ℕ using hlt.ne_top with i hi
      norm_cast at hlt hb
      have hi3 : i = 3 := by omega
      subst i
      exact mem_union_left _ ((mem_nbr G).mpr ⟨(mem_layer G).mpr hi.symm,hxy⟩ : y ∈ A)
  change A.card + B.card = _
  rw [← card_union_of_disjoint hdis, hcover, card_neighborFinset_eq_degree]

omit [Fintype V] [DecidableEq V] in
private lemma incidence_swap (S T : Finset V) :
    ∑ x ∈ S, (nbr G T x).card = ∑ y ∈ T, (nbr G S y).card := by
  simpa using swap_sum G S T (fun _ _ => (1 : ℕ))

/-- The threshold follows from excluding the 2534-edge boundary on the active vertices. -/
theorem h_four_seven_le_of_exclusion
    (exclude : ∀ n (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.edgeFinset.card = 2534 →
      (∀ v, 0 < G.degree v → G.degree v = 7) → ¬ HasFarEdges G 4 → False) :
    h 4 7 ≤ 2528 := by
  classical
  unfold h
  apply Nat.sInf_le
  intro n G hd hm
  by_contra hf
  have hdeg (v : Fin n) : G.degree v ≤ 7 := by
    simpa only [SimpleGraph.ncard_neighborSet] using hd v
  rw [← coe_edgeFinset, Set.ncard_coe_finset] at hm
  obtain ⟨he, hr⟩ := large_regular_seven G hdeg hf hm
  exact exclude n G he (fun v hv => hr v ((mem_active G).mpr hv)) hf

#print axioms h_four_seven_le_of_exclusion

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma edist_induce_support (u v : G.support) :
    (G.induce G.support).edist u v ≤ G.edist u v := by
  by_cases ht : G.edist u v = ⊤
  · simp [ht]
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top ht
  have hsupport {x y : V} (w : G.Walk x y) (hx : x ∈ G.support) :
      ∀ z ∈ w.support, z ∈ G.support := by
    induction w with
    | nil => simpa using hx
    | cons h w ih =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact ih h.mem_support_right z hz
  have h := (p.induce G.support (hsupport p u.property)).edist_le
  simpa only [Walk.length_induce, hp] using h

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma far_induce_support (hf : ¬ HasFarEdges G 4) :
    ¬ HasFarEdges (G.induce G.support) 4 := by
  rintro ⟨u,v,w,x,huv,hwx,h⟩
  apply hf
  refine ⟨u,v,w,x,huv,hwx,?_⟩
  intro a ha b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  all_goals exact (h _ (by simp) _ (by simp)).trans (edist_induce_support G _ _)

/-- The threshold follows from excluding finite 7-regular 2534-edge graphs
of line-graph diameter at most four. -/
theorem h_four_seven_le_of_regular_exclusion
    (exclude : ∀ (X : Type) [Fintype X] [DecidableEq X] (J : SimpleGraph X)
      [DecidableRel J.Adj], J.edgeFinset.card = 2534 → (∀ x, J.degree x = 7) →
        ¬ HasFarEdges J 4 → False) : h 4 7 ≤ 2528 := by
  apply h_four_seven_le_of_exclusion
  intro n J _ hm reg hf
  classical
  apply exclude J.support (J.induce J.support)
  · rwa [card_edgeFinset_induce_support]
  · intro u
    rw [degree_induce_support]
    obtain ⟨v,hv⟩ := J.mem_support.mp u.property
    exact reg u ((mem_active J).mp (adj_active J hv))
  · exact far_induce_support J hf

private lemma paths_two (tree : ShortLayers G) {u x : V} (hx : x ∈ layer G u 2) :
    paths G u 2 x = 1 := by
  rw [paths, sum_congr rfl (fun y hy => paths_one G ((mem_nbr G).mp hy).1)]
  simpa using tree.unique u 1 (by decide) x hx

private def pCount (u x : V) : ℕ := (nbr G (layer G u 2) x).card

private def collision (u x : V) : ℕ := pCount G u x - 1

private def merge (u : V) : ℕ := ∑ x ∈ layer G u 3, collision G u x

private lemma paths_three (tree : ShortLayers G) (u x : V) :
    paths G u 3 x = pCount G u x := by
  rw [paths, sum_congr rfl (fun y hy => paths_two G tree ((mem_nbr G).mp hy).1)]
  simp [pCount]

omit [DecidableEq V] in
private lemma collision_eq (u : V) {x : V} (hx : x ∈ layer G u 3) :
    collision G u x + 1 = pCount G u x := by
  have hp : 1 ≤ pCount G u x := (parent G hx).card_pos
  unfold collision
  omega

private lemma two_merge_le_loss (tree : ShortLayers G) (u : V) :
    (2 : ℚ) * merge G u ≤ parentLoss G u 2 := by
  rw [merge, Nat.cast_sum, mul_sum, parentLoss]
  apply sum_le_sum
  intro x hx
  have hp : (pCount G u x : ℚ) = collision G u x + 1 := by
    exact_mod_cast (collision_eq G u hx).symm
  have h : (1 : ℚ) ≤ collision G u x ∨ (collision G u x : ℚ) = 0 := by
    rcases Nat.eq_zero_or_pos (collision G u x) with h | h
    · exact Or.inr (by simp [h])
    · exact Or.inl (by exact_mod_cast h)
  rw [paths_three G tree]
  change 2 * (collision G u x : ℚ) ≤ (pCount G u x : ℚ) * ((pCount G u x : ℚ) - 1)
  rcases h with h | h
  · nlinarith [mul_nonneg (show 0 ≤ (collision G u x : ℚ) by positivity) (sub_nonneg.mpr h)]
  · simp [hp, h]

private lemma merge_le_one (tree : ShortLayers G) (reg : ∀ x : V, G.degree x = 7)
    (hf : ¬ HasFarEdges G 4) (hm : G.edgeFinset.card = 2534) (u : V) : merge G u ≤ 1 := by
  have h := short_budget_seven G (reg u) (fun x => (reg x).le) hf hm
  have hH i : 0 ≤ H G u i := by unfold H; positivity
  have h' : (merge G u : ℚ) < 2 := by
    linarith [hH 1, hH 2, hH 3, parentLoss_nonneg G u 0, parentLoss_nonneg G u 1,
      two_merge_le_loss G tree u]
  exact Nat.le_of_lt_succ (by exact_mod_cast h')

omit [DecidableEq V] in
private lemma collision_le_merge {u x : V} (hx : x ∈ layer G u 3) :
    collision G u x ≤ merge G u :=
  single_le_sum (fun _ _ => Nat.zero_le _) hx

private lemma layer_flow_seven (tree : ShortLayers G) (reg : ∀ x : V, G.degree x = 7)
    (u : V) (i : ℕ) (hi : i < 2) :
    (∑ x ∈ layer G u (i+2), (nbr G (layer G u (i+1)) x).card) =
      6 * (layer G u (i+1)).card := by
  have hsum := tree.independent u (i+1) (by omega) (by omega)
  rw [incidence_swap G]
  calc
    _ = ∑ x ∈ layer G u (i+1), ((nbr G (layer G u (i+2)) x).card +
        (nbr G (layer G u (i+1)) x).card) := by
      rw [sum_add_distrib]
      change _ = _ + within G u (i+1)
      rw [hsum, add_zero]
    _ = ∑ _x ∈ layer G u (i+1), 6 := by
      apply sum_congr rfl
      intro x hx
      have h := neighbor_layer_card G hx
      rw [tree.unique u i hi x hx, reg x] at h
      omega
    _ = _ := by simp [Nat.mul_comm]

private lemma layer_sizes_seven (tree : ShortLayers G) (reg : ∀ x : V, G.degree x = 7)
    (u : V) :
    (layer G u 1).card = 7 ∧ (layer G u 2).card = 42 ∧
      (layer G u 3).card + merge G u = 252 := by
  have h₁ : (layer G u 1).card = 7 := by rw [layer_one, card_neighborFinset_eq_degree, reg]
  have h₂ : (layer G u 2).card = 42 := by
    have h := layer_flow_seven G tree reg u 0 (by decide)
    rw [h₁, sum_congr rfl (fun x hx => tree.unique u 1 (by decide) x hx)] at h
    simpa using h
  have h₃ := layer_flow_seven G tree reg u 1 (by decide)
  rw [h₂] at h₃
  refine ⟨h₁, h₂, ?_⟩
  have he : (∑ x ∈ layer G u 3, pCount G u x) =
      merge G u + (layer G u 3).card := by
    rw [sum_congr rfl (fun x hx => (collision_eq G u hx).symm), sum_add_distrib]
    simp [merge]
  change (∑ x ∈ layer G u 3, pCount G u x) = 252 at h₃
  omega

omit [DecidableEq V] in
private lemma card_vertices_seven (reg : ∀ x : V, G.degree x = 7)
    (hm : G.edgeFinset.card = 2534) : Fintype.card V = 724 := by
  have hn := G.sum_degrees_eq_twice_card_edges
  simp [reg, hm] at hn
  omega

private lemma outer_sizes_seven (tree : ShortLayers G) (reg : ∀ x : V, G.degree x = 7)
    (hm : G.edgeFinset.card = 2534) (u : V) :
    (outer G u 4).card = 422 + merge G u := by
  have hN := card_vertices_seven G reg hm
  have hparts (i : ℕ) : (outer G u i).card = (layer G u i).card + (outer G u (i+1)).card := by
    rw [outer_split G u i, card_union_of_disjoint (layer_outer_disjoint G u i)]
  have h := hparts 0
  have hzero : outer G u 0 = univ := by ext x; simp [outer]
  rw [hzero, card_univ, hN, layer_zero, card_singleton] at h
  obtain ⟨h₁,h₂,h₃⟩ := layer_sizes_seven G tree reg u
  have h₄ := hparts 1
  have h₅ := hparts 2
  have h₆ := hparts 3
  norm_num at h h₄ h₅ h₆
  omega

private def innerDeg (u x : V) : ℕ := (nbr G (outer G u 4) x).card

private def innerTotal (u : V) : ℕ := ∑ x ∈ outer G u 4, innerDeg G u x

private def parentTotal (u : V) : ℕ := ∑ x ∈ outer G u 4, aCount G u x

private lemma parentTotal_seven (tree : ShortLayers G) (reg : ∀ x : V, G.degree x = 7)
    (u : V) :
    parentTotal G u + 7 * merge G u + within G u 3 = 1512 := by
  have hthird : (∑ x ∈ layer G u 3, pCount G u x) = 252 := by
    simpa [pCount, (layer_sizes_seven G tree reg u).2.1] using
      layer_flow_seven G tree reg u 1 (by decide)
  have hsum : (∑ x ∈ layer G u 3, (pCount G u x +
      (nbr G (layer G u 3) x).card + (nbr G (outer G u 4) x).card)) =
      7 * (layer G u 3).card := by
    calc
      _ = ∑ _x ∈ layer G u 3, 7 := by
        apply sum_congr rfl
        intro x hx
        have hn := neighbor_layer_card G hx
        rw [reg x] at hn
        have hf : nbr G (outer G u 4) x = nbr G (layer G u 4) x := by
          ext y
          simp only [mem_nbr]
          exact ⟨fun ⟨hy,ha⟩ => ⟨next_layer G hx hy ha,ha⟩,
            fun ⟨hy,ha⟩ => ⟨layer_outer G hy,ha⟩⟩
        rwa [hf]
      _ = _ := by simp [Nat.mul_comm]
  rw [sum_add_distrib, sum_add_distrib, hthird, incidence_swap G (layer G u 3) (outer G u 4)] at hsum
  change 252 + within G u 3 + parentTotal G u = _ at hsum
  have h := (layer_sizes_seven G tree reg u).2.2
  omega

private lemma innerTotal_seven (tree : ShortLayers G) (reg : ∀ x : V, G.degree x = 7)
    (hm : G.edgeFinset.card = 2534) (u : V) :
    innerTotal G u = 1442 + 14 * merge G u + within G u 3 := by
  have hsum : parentTotal G u + innerTotal G u = 7 * (outer G u 4).card := by
    rw [parentTotal, innerTotal, ← sum_add_distrib]
    calc
      _ = ∑ _x ∈ outer G u 4, 7 := sum_congr rfl (fun x hx => (outer_neighbor_card G hx).trans (reg x))
      _ = _ := by simp [Nat.mul_comm]
  rw [outer_sizes_seven G tree reg hm] at hsum
  have h := parentTotal_seven G tree reg u
  omega

private def delta (u x : V) : ℕ := ∑ c ∈ nbr G (layer G u 3) x, collision G u c

omit [DecidableEq V] in
private lemma delta_le {u x : V} : delta G u x ≤ merge G u :=
  sum_le_sum_of_subset (filter_subset _ _)

private lemma paths_four_sum (tree : ShortLayers G) (u x : V) :
    paths G u 4 x = aCount G u x + delta G u x := by
  rw [paths, sum_congr rfl (fun c hc =>
    (paths_three G tree u c).trans (collision_eq G u ((mem_nbr G).mp hc).1).symm),
    sum_add_distrib]
  simp [aCount, delta, add_comm]

private lemma deltaTotal_le (reg : ∀ x : V, G.degree x = 7) (u : V) :
    (∑ x ∈ outer G u 4, delta G u x) ≤ 5 * merge G u := by
  simp only [delta]
  rw [swap_sum G, merge, mul_sum]
  apply sum_le_sum
  intro c hc
  have hsum : (∑ _x ∈ nbr G (outer G u 4) c, collision G u c) =
      (nbr G (outer G u 4) c).card * collision G u c := by simp
  rw [hsum]
  by_cases hzero : collision G u c = 0
  · simp [hzero]
  apply Nat.mul_le_mul_right
  have hinj : nbr G (outer G u 4) c = nbr G (layer G u 4) c := by
    ext x
    simp only [mem_nbr]
    exact ⟨fun ⟨hx,hcx⟩ => ⟨next_layer G hc hx hcx,hcx⟩,
      fun ⟨hx,hcx⟩ => ⟨layer_outer G hx,hcx⟩⟩
  rw [hinj]
  have hcard := neighbor_layer_card G hc
  have hp := collision_eq G u hc
  rw [reg c] at hcard
  change pCount G u c + (nbr G (layer G u 3) c).card + (nbr G (layer G u 4) c).card = 7 at hcard
  omega

private lemma directions_four_outer {u x : V} (hx : x ∈ outer G u 4) :
    outerDirections G u 4 x = directions G u 4 x := by
  by_cases he : x ∈ layer G u 4
  · simp [outerDirections, he]
  · have hz : directions G u 4 x = ∅ := by
      by_contra h
      exact he (directions_four_nonempty G hx (ne_empty_iff_nonempty.mp h))
    simp [outerDirections, he, hz]

private lemma directions_union (hf : ¬ HasFarEdges G 4) {u x y : V}
    (hx : x ∈ outer G u 4) (hy : y ∈ outer G u 4) (hxy : G.Adj x y) :
    directions G u 4 x ∪ directions G u 4 y = G.neighborFinset u := by
  apply le_antisymm
  · intro v hv
    have hv₁ : v ∈ layer G u 1 := by
      rcases mem_union.mp hv with h | h
      all_goals exact ((directions_four G).mp h).choose_spec.choose_spec.1
    rwa [layer_one] at hv₁
  · simpa only [directions_four_outer G hx, directions_four_outer G hy] using
      outer_direction_cover G hf hx hy hxy

private def dirRepeat (u x : V) : ℕ := paths G u 4 x - (directions G u 4 x).card

private def repeatTotal (u : V) : ℕ :=
  ∑ x ∈ outer G u 4, dirRepeat G u x * innerDeg G u x

private def sigmaTotal (u : V) : ℕ :=
  ∑ e ∈ orientedEdges G (outer G u 4), (directions G u 4 e.1 ∩ directions G u 4 e.2).card

private def degreeProduct (u : V) : ℕ :=
  ∑ x ∈ outer G u 4, paths G u 4 x * innerDeg G u x

private lemma dir_card_le {u x : V} (hx : x ∈ outer G u 4) :
    (directions G u 4 x).card ≤ paths G u 4 x := by
  by_cases he : x ∈ layer G u 4
  · exact directions_card G (by decide) he
  have hz := directions_four_outer G hx
  simp [outerDirections, he] at hz
  simp [← hz]

private lemma direction_balance (hf : ¬ HasFarEdges G 4) (reg : ∀ x : V, G.degree x = 7)
    (u : V) :
    7 * innerTotal G u + sigmaTotal G u + 2 * repeatTotal G u = 2 * degreeProduct G u := by
  let S := outer G u 4
  let d x := (directions G u 4 x).card
  have hsum (f : V → ℕ) :
      (∑ e ∈ orientedEdges G S, (f e.1 + f e.2)) =
        2 * ∑ x ∈ S, f x * innerDeg G u x := by
    rw [sum_add_distrib]
    simp only [sum_orientedEdges]
    have hfirst : (∑ x ∈ S, ∑ y ∈ nbr G S x, f x) =
        ∑ x ∈ S, f x * innerDeg G u x := by simp [S, innerDeg, mul_comm]
    have hsecond := swap_sum G S S (fun _ y => f y)
    rw [hsecond, hfirst]
    omega
  have hlocal : 7 * innerTotal G u + sigmaTotal G u =
      ∑ e ∈ orientedEdges G S, (d e.1 + d e.2) := by
    unfold sigmaTotal
    rw [show innerTotal G u = (orientedEdges G S).card by
      simpa [innerTotal, innerDeg, S] using (card_orientedEdges G S).symm]
    rw [show 7 * (orientedEdges G S).card = ∑ _e ∈ orientedEdges G S, 7 by simp [Nat.mul_comm],
      ← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨x,y⟩ he
    obtain ⟨hx,hy,hxy⟩ := (mem_orientedEdges G).mp he
    have h := card_union_add_card_inter (directions G u 4 x) (directions G u 4 y)
    simpa [directions_union G hf hx hy hxy, card_neighborFinset_eq_degree, reg, d] using h
  rw [hsum] at hlocal
  have he : degreeProduct G u = (∑ x ∈ S, d x * innerDeg G u x) + repeatTotal G u := by
    unfold degreeProduct repeatTotal
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rw [← add_mul]
    congr 1
    exact (Nat.add_sub_of_le (dir_card_le G hx)).symm
  omega

private def defect (u x : V) : ℕ :=
  12 + 4 * delta G u x - paths G u 4 x * innerDeg G u x

private lemma product_bound (tree : ShortLayers G) (reg : ∀ x : V, G.degree x = 7)
    {u x : V} (hm : merge G u ≤ 1) (hx : x ∈ outer G u 4) :
    paths G u 4 x * innerDeg G u x ≤ 12 + 4 * delta G u x := by
  have hd : delta G u x ≤ 1 := (delta_le G).trans hm
  have hb := outer_neighbor_card G hx
  rw [reg x] at hb
  change aCount G u x + innerDeg G u x = 7 at hb
  rw [paths_four_sum G tree]
  have ha : aCount G u x ≤ 7 := by omega
  interval_cases delta G u x <;> interval_cases aCount G u x <;> omega

private lemma defect_cases (tree : ShortLayers G) (reg : ∀ x : V, G.degree x = 7)
    {u x : V} (hm : merge G u ≤ 1) (hx : x ∈ outer G u 4)
    (hzero : defect G u x = 0) :
    (delta G u x = 0 ∧ (aCount G u x = 3 ∨ aCount G u x = 4)) ∨
      (delta G u x = 1 ∧ aCount G u x = 3) := by
  have hd : delta G u x ≤ 1 := (delta_le G).trans hm
  have hb := outer_neighbor_card G hx
  rw [reg x] at hb
  change aCount G u x + innerDeg G u x = 7 at hb
  unfold defect at hzero
  rw [paths_four_sum G tree] at hzero
  have ha : aCount G u x ≤ 7 := by omega
  interval_cases delta G u x <;> interval_cases aCount G u x <;> omega

-- The nonnegative defects exhaust the local budget at a root with a collision.
private lemma local_balance (tree : ShortLayers G) (reg : ∀ x : V, G.degree x = 7)
    (hf : ¬ HasFarEdges G 4) (hm : G.edgeFinset.card = 2534) (u : V) :
    7 * within G u 3 + 34 * merge G u + sigmaTotal G u + 2 * repeatTotal G u +
      2 * (∑ x ∈ outer G u 4, defect G u x) +
      8 * (5 * merge G u - ∑ x ∈ outer G u 4, delta G u x) = 34 := by
  have hm1 := merge_le_one G tree reg hf hm u
  have heq : degreeProduct G u + (∑ x ∈ outer G u 4, defect G u x) =
      12 * (outer G u 4).card + 4 * (∑ x ∈ outer G u 4, delta G u x) := by
    rw [degreeProduct, ← sum_add_distrib, mul_sum,
      show 12 * (outer G u 4).card = ∑ _x ∈ outer G u 4, 12 by simp [Nat.mul_comm],
      ← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    unfold defect
    exact Nat.add_sub_of_le (product_bound G tree reg hm1 hx)
  have hdelta := deltaTotal_le G reg u
  rw [outer_sizes_seven G tree reg hm] at heq
  have hdir := direction_balance G hf reg u
  rw [innerTotal_seven G tree reg hm] at hdir
  omega

private lemma merge_one_extremal (tree : ShortLayers G) (reg : ∀ x : V, G.degree x = 7)
    (hf : ¬ HasFarEdges G 4) (hm : G.edgeFinset.card = 2534) {u : V}
    (hmerge : merge G u = 1) :
    within G u 3 = 0 ∧ sigmaTotal G u = 0 ∧ repeatTotal G u = 0 ∧
      (∀ x ∈ outer G u 4, defect G u x = 0) ∧
      (∑ x ∈ outer G u 4, delta G u x) = 5 := by
  have h := local_balance G tree reg hf hm u
  have hb := deltaTotal_le G reg u
  rw [hmerge] at h hb
  refine ⟨by omega, by omega, by omega, ?_, by omega⟩
  intro x hx
  have hs := single_le_sum (f := defect G u) (fun _ _ => Nat.zero_le _) hx
  omega

private lemma merge_one_no_repeat (tree : ShortLayers G) (reg : ∀ x : V, G.degree x = 7)
    (hf : ¬ HasFarEdges G 4) (hm : G.edgeFinset.card = 2534) {u x : V}
    (hmerge : merge G u = 1) (hx : x ∈ outer G u 4) :
    paths G u 4 x = (directions G u 4 x).card := by
  obtain ⟨_,_,hr,hdef,_⟩ := merge_one_extremal G tree reg hf hm hmerge
  have hcase := defect_cases G tree reg hmerge.le hx (hdef x hx)
  have hb := outer_neighbor_card G hx
  rw [reg x] at hb
  change aCount G u x + innerDeg G u x = 7 at hb
  have hpos : 0 < innerDeg G u x := by omega
  have hp := single_le_sum (f := fun y => dirRepeat G u y * innerDeg G u y)
    (fun _ _ => Nat.zero_le _) hx
  rw [← repeatTotal, hr] at hp
  have hz : dirRepeat G u x = 0 := by
    exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hp)).resolve_right (Nat.ne_of_gt hpos)
  have hl := dir_card_le G hx
  unfold dirRepeat at hz
  omega

/-! ### Finite sets of shortest paths -/

private def geod3 (u x : V) : Finset (V × V) :=
  univ.filter fun ab => G.Adj u ab.1 ∧ G.Adj ab.1 ab.2 ∧ G.Adj ab.2 x ∧
    u ≠ ab.2 ∧ ab.1 ≠ x

private lemma mem_geod3 {u a b x : V} :
    (a,b) ∈ geod3 G u x ↔ G.Adj u a ∧ G.Adj a b ∧ G.Adj b x ∧ u ≠ b ∧ a ≠ x := by
  simp [geod3]

private lemma geod3_layers (tree : ShortLayers G) {u a b x : V}
    (h : (a,b) ∈ geod3 G u x) :
    a ∈ layer G u 1 ∧ b ∈ layer G u 2 ∧ x ∈ layer G u 3 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := (mem_geod3 G).mp h
  exact three_steps G tree h₀ h₁ h₂ h₃ h₄

private lemma geod3_of_layers {u a b x : V} (ha : a ∈ layer G u 1)
    (hb : b ∈ layer G u 2) (hx : x ∈ layer G u 3)
    (hab : G.Adj a b) (hbx : G.Adj b x) : (a,b) ∈ geod3 G u x :=
  (mem_geod3 G).mpr ⟨edist_eq_one_iff_adj.mp ((mem_layer G).mp ha), hab,hbx,
    layer_ne G (by decide : 0 ≠ 2) ((mem_layer G).mpr edist_self) hb,
    layer_ne G (by decide : 1 ≠ 3) ha hx⟩

private lemma geod3_rev {u a b x : V} (h : (a,b) ∈ geod3 G u x) :
    (b,a) ∈ geod3 G x u := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := (mem_geod3 G).mp h
  exact (mem_geod3 G).mpr ⟨h₂.symm,h₁.symm,h₀.symm,h₄.symm,h₃.symm⟩

private lemma card_geod3 (tree : ShortLayers G) {u x : V} (hx : x ∈ layer G u 3) :
    (geod3 G u x).card = pCount G u x := by
  apply card_bij (fun ab _ => ab.2)
  · rintro ⟨a,b⟩ hab
    exact (mem_nbr G).mpr ⟨(geod3_layers G tree hab).2.1, ((mem_geod3 G).mp hab).2.2.1.symm⟩
  · rintro ⟨a,b⟩ hab ⟨d,e⟩ hde he
    change b = e at he
    subst e
    have h := parent_ident G (tree.unique u 1 (by decide) b (geod3_layers G tree hab).2.1)
      (geod3_layers G tree hab).1 (geod3_layers G tree hde).1
      ((mem_geod3 G).mp hab).2.1.symm ((mem_geod3 G).mp hde).2.1.symm
    cases h
    rfl
  · intro b hb
    obtain ⟨hb,hxb⟩ := (mem_nbr G).mp hb
    obtain ⟨a,ha⟩ := parent G hb
    obtain ⟨ha,hba⟩ := (mem_nbr G).mp ha
    exact ⟨(a,b),geod3_of_layers G ha hb hx hba.symm hxb.symm,rfl⟩

private lemma card_geod3_rev (u x : V) : (geod3 G u x).card = (geod3 G x u).card := by
  apply card_bij (fun ab _ => ab.swap)
  · rintro ⟨a,b⟩ h
    exact geod3_rev G h
  · intro a _ b _ h
    exact Prod.swap_injective h
  · rintro ⟨a,b⟩ h
    exact ⟨(b,a),geod3_rev G h,rfl⟩

private lemma geod3_le_two (tree : ShortLayers G) {u x : V} (hm : merge G u ≤ 1) :
    (geod3 G u x).card ≤ 2 := by
  by_cases hx : x ∈ layer G u 3
  · rw [card_geod3 G tree hx, ← collision_eq G u hx]
    have h := collision_le_merge G hx
    omega
  · have hn : geod3 G u x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨a,b⟩ hab
      exact hx (geod3_layers G tree hab).2.2
    simp [hn]

private def geod4 (u x : V) : Finset (V × V × V) :=
  univ.filter fun abc => abc.2.2 ∈ nbr G (layer G u 3) x ∧
    (abc.1,abc.2.1) ∈ geod3 G u abc.2.2

private lemma mem_geod4 {u a b c x : V} :
    (a,b,c) ∈ geod4 G u x ↔
      c ∈ layer G u 3 ∧ G.Adj c x ∧ (a,b) ∈ geod3 G u c := by
  simp [geod4, mem_nbr, G.adj_comm x c, and_assoc]

private lemma geod4_layers (tree : ShortLayers G) {u a b c x : V}
    (h : (a,b,c) ∈ geod4 G u x) : a ∈ layer G u 1 ∧ b ∈ layer G u 2 ∧ c ∈ layer G u 3 :=
  geod3_layers G tree ((mem_geod4 G).mp h).2.2

private lemma card_geod4 (tree : ShortLayers G) (u x : V) :
    (geod4 G u x).card = paths G u 4 x := by
  rw [paths, card_eq_sum_card_fiberwise (f := fun abc : V × V × V => abc.2.2)
    (t := nbr G (layer G u 3) x) (by
      intro abc h
      exact (mem_filter.mp h).2.1)]
  apply sum_congr rfl
  intro c hc
  rw [paths_three G tree, ← card_geod3 G tree ((mem_nbr G).mp hc).1]
  apply card_bij (fun abc _ => (abc.1,abc.2.1))
  · rintro ⟨a,b,d⟩ h
    obtain ⟨hh,he⟩ := mem_filter.mp h
    change d = c at he
    subst d
    exact ((mem_geod4 G).mp hh).2.2
  · rintro ⟨a,b,d⟩ h ⟨a',b',d'⟩ h' he
    have hd : d = c := (mem_filter.mp h).2
    have hd' : d' = c := (mem_filter.mp h').2
    simpa [hd, hd'] using he
  · rintro ⟨a,b⟩ h
    exact ⟨(a,b,c),mem_filter.mpr ⟨(mem_geod4 G).mpr
      ⟨(mem_nbr G).mp hc |>.1, ((mem_nbr G).mp hc).2.symm,h⟩,rfl⟩,rfl⟩

private lemma directions_image (tree : ShortLayers G) (u x : V) :
    directions G u 4 x = (geod4 G u x).image Prod.fst := by
  ext a
  rw [directions_four]
  constructor
  · rintro ⟨b,c,ha,hb,hc,hab,hbc,hcx⟩
    exact mem_image.mpr ⟨(a,b,c),(mem_geod4 G).mpr
      ⟨hc,hcx,geod3_of_layers G ha hb hc hab hbc⟩,rfl⟩
  · intro hv
    obtain ⟨⟨v,b,c⟩,h,hva⟩ := mem_image.mp hv
    change v = a at hva
    subst a
    obtain ⟨hc,hcx,hg⟩ := (mem_geod4 G).mp h
    exact ⟨b,c,(geod3_layers G tree hg).1,(geod3_layers G tree hg).2.1,
      hc,((mem_geod3 G).mp hg).2.1,((mem_geod3 G).mp hg).2.2.1,hcx⟩

private lemma geod4_rev (tree : ShortLayers G) {u a b c x : V}
    (hx : x ∈ layer G u 4) (h : (a,b,c) ∈ geod4 G u x) :
    (c,b,a) ∈ geod4 G x u := by
  have ⟨hc,hcx,hg⟩ := (mem_geod4 G).mp h
  have ⟨hua,hab,hbc,hub,hac⟩ := (mem_geod3 G).mp hg
  have hxb : x ≠ b := layer_ne G (by decide : 4 ≠ 2) hx (geod3_layers G tree hg).2.1
  have hn : (c,b) ∈ geod3 G x a := (mem_geod3 G).mpr ⟨hcx.symm,hbc.symm,hab.symm,hxb,hac.symm⟩
  exact (mem_geod4 G).mpr ⟨(geod3_layers G tree hn).2.2, hua.symm, hn⟩

private def sixVertices : Finset V := univ.filter fun u => merge G u = 1

omit [DecidableEq V] in
private lemma mem_sixVertices {u : V} : u ∈ sixVertices G ↔ merge G u = 1 := by
  simp [sixVertices]

private lemma merge_one_unique {u : V} (hu : u ∈ sixVertices G) :
    ∃! x, x ∈ layer G u 3 ∧ collision G u x = 1 := by
  have hm := (mem_sixVertices G).mp hu
  obtain ⟨x,hx,hpos⟩ : ∃ x ∈ layer G u 3, 0 < collision G u x := by
    by_contra! hh
    have hsum : merge G u = 0 := sum_eq_zero (fun x hx => Nat.eq_zero_of_le_zero (hh x hx))
    omega
  have hx₁ : collision G u x = 1 := by have := collision_le_merge G hx; omega
  refine ⟨x,⟨hx,hx₁⟩,?_⟩
  rintro y ⟨hy,hy₁⟩
  by_contra hne
  have hs : ({x,y} : Finset V) ⊆ layer G u 3 :=
    insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
  have hle := sum_le_sum_of_subset (f := collision G u) hs
  simp [Ne.symm hne, hx₁, hy₁] at hle
  change 2 ≤ merge G u at hle
  omega

private lemma geod3_collision (tree : ShortLayers G) {u x : V} (hm : merge G u ≤ 1)
    (h : 2 ≤ (geod3 G u x).card) :
    u ∈ sixVertices G ∧ x ∈ layer G u 3 ∧ collision G u x = 1 := by
  obtain ⟨⟨a,b⟩,hab⟩ := card_pos.mp (show 0 < (geod3 G u x).card by omega)
  have hx := (geod3_layers G tree hab).2.2
  rw [card_geod3 G tree hx, ← collision_eq G u hx] at h
  have hl := collision_le_merge G hx
  exact ⟨(mem_sixVertices G).mpr (by omega),hx,by omega⟩

private lemma geod3_two_of_collision (tree : ShortLayers G) {u x : V}
    (hx : x ∈ layer G u 3) (hc : collision G u x = 1) : (geod3 G u x).card = 2 := by
  rw [card_geod3 G tree hx, ← collision_eq G u hx, hc]

private lemma geod3_unique_of_not_six (tree : ShortLayers G) {u x : V}
    (hm : merge G u ≤ 1) (hu : u ∉ sixVertices G) {p q : V × V}
    (hp : p ∈ geod3 G u x) (hq : q ∈ geod3 G u x) : p = q := by
  apply card_le_one.mp _ p hp q hq
  by_contra! h
  exact hu (geod3_collision G tree hm h).1

private structure Boundary : Prop where
  regular : ∀ x : V, G.degree x = 7
  noFar : ¬ HasFarEdges G 4
  edges : G.edgeFinset.card = 2534

private lemma Boundary.tree (B : Boundary G) : ShortLayers G :=
  shortLayers_seven G B.regular B.noFar B.edges

private lemma Boundary.merges (B : Boundary G) (u : V) : merge G u ≤ 1 :=
  merge_le_one G B.tree B.regular B.noFar B.edges u

private lemma Boundary.six_no_third (B : Boundary G) {u : V} (hu : u ∈ sixVertices G) :
    within G u 3 = 0 :=
  (merge_one_extremal G B.tree B.regular B.noFar B.edges ((mem_sixVertices G).mp hu)).1

private lemma Boundary.third_le_four (B : Boundary G) (u : V) : within G u 3 ≤ 4 := by
  have h := short_budget_seven G (B.regular u) (fun x => (B.regular x).le) B.noFar B.edges
  have hH i : 0 ≤ H G u i := by unfold H; positivity
  rw [H_eq_within G u 3] at h
  have h' : (within G u 3 : ℚ) < 5 := by
    linarith [hH 1, hH 2, parentLoss_nonneg G u 0, parentLoss_nonneg G u 1,
      parentLoss_nonneg G u 2]
  exact Nat.le_of_lt_succ (by exact_mod_cast h')

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private abbrev Cyclic (n : ℕ) :=
  {c : ZMod n → V // Function.Injective c ∧ ∀ i, G.Adj (c i) (c (i+1))}

private noncomputable instance cyclicFintype (n : ℕ) [NeZero n] : Fintype (Cyclic G n) :=
  Fintype.ofFinite _

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private def cycleShift {n : ℕ} (c : Cyclic G n) (s : ZMod n) : Cyclic G n := by
  refine ⟨fun i => c.1 (s+i), fun _ _ h => add_left_cancel (c.2.1 h), ?_⟩
  intro i
  simpa only [add_assoc] using c.2.2 (s+i)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private def cycleFlip {n : ℕ} (c : Cyclic G n) : Cyclic G n := by
  refine ⟨fun i => c.1 (-i), fun _ _ h => neg_injective (c.2.1 h), ?_⟩
  intro i
  have h : -(i+1) + 1 = -i := by abel
  change G.Adj (c.1 (-i)) (c.1 (-(i+1)))
  rw [← h]
  exact (c.2.2 _).symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma cycleFlip_twice {n : ℕ} (c : Cyclic G n) :
    cycleFlip G (cycleFlip G c) = c := by
  apply Subtype.ext
  funext i
  simp [cycleFlip]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma cycle_ne {n : ℕ} (c : Cyclic G n) {i j : ZMod n} (h : i ≠ j) :
    c.1 i ≠ c.1 j := c.2.1.ne h

omit [DecidableEq V] in
private lemma no_closed_three (tree : ShortLayers G) {u a b : V}
    (h₁ : G.Adj u a) (h₂ : G.Adj a b) (h₃ : G.Adj b u) : False := by
  have ha : a ∈ layer G u 1 := (mem_layer G).mpr (edist_eq_one_iff_adj.mpr h₁)
  have hb : b ∈ layer G u 1 := (mem_layer G).mpr (edist_eq_one_iff_adj.mpr h₃.symm)
  exact (Nat.ne_of_gt (within_pos G ha hb h₂)) (tree.independent u 1 (by decide) (by decide))

omit [DecidableEq V] in
private lemma no_closed_five (tree : ShortLayers G) {u a b c d : V}
    (h₀ : G.Adj u a) (h₁ : G.Adj a b) (h₂ : G.Adj b c) (h₃ : G.Adj c d)
    (h₄ : G.Adj d u) : False := by
  by_cases hub : u = b
  · cases hub
    exact no_closed_three G tree h₂ h₃ h₄
  by_cases huc : u = c
  · cases huc
    exact no_closed_three G tree h₀ h₁ h₂
  have hb := (two_steps G tree h₀ h₁ hub).2
  have hc := (two_steps G tree h₄.symm h₃.symm huc).2
  exact (Nat.ne_of_gt (within_pos G hb hc h₂)) (tree.independent u 2 (by decide) (by decide))

omit [DecidableEq V] in
private lemma cyclic_seven_injective (tree : ShortLayers G) (c : ZMod 7 → V)
    (h : ∀ i, G.Adj (c i) (c (i+1))) : Function.Injective c := by
  have h₁ (i : ZMod 7) : c i ≠ c (i+1) := (h i).ne
  have h₃ (i : ZMod 7) : c i ≠ c (i+3) := by
    intro he
    have h₂ : G.Adj (c (i+2)) (c i) := by
      simpa only [show i+2+1 = i+3 by ring, ← he] using h (i+2)
    exact no_closed_three G tree (h i) (by simpa only [show i+1+1 = i+2 by ring] using h (i+1)) h₂
  have h₂ (i : ZMod 7) : c i ≠ c (i+2) := by
    intro he
    have hlast : G.Adj (c (i+6)) (c i) := by
      have hi : i+6+1 = i := by rw [add_assoc, show (6 : ZMod 7)+1 = 0 by decide, add_zero]
      simpa only [hi] using h (i+6)
    have hh (j : ZMod 7) : G.Adj (c (i+j)) (c (i+(j+1))) := by
      simpa only [add_assoc] using h (i+j)
    exact no_closed_five G tree (hh 2) (hh 3) (hh 4) (hh 5) (he ▸ hlast)
  intro i j hij
  have hj : j = i + (j-i) := by abel
  generalize he : j-i = k at hj
  fin_cases k
  · change j = i + (0 : ZMod 7) at hj
    simpa only [add_zero] using hj.symm
  · change j = i + (1 : ZMod 7) at hj
    exact (h₁ i (hj ▸ hij)).elim
  · change j = i + (2 : ZMod 7) at hj
    exact (h₂ i (hj ▸ hij)).elim
  · change j = i + (3 : ZMod 7) at hj
    exact (h₃ i (hj ▸ hij)).elim
  · change j = i + (4 : ZMod 7) at hj
    have hi : j+3 = i := by rw [hj, add_assoc, show (4 : ZMod 7)+3 = 0 by decide, add_zero]
    exact (h₃ j (hi.symm ▸ hij.symm)).elim
  · change j = i + (5 : ZMod 7) at hj
    have hi : j+2 = i := by rw [hj, add_assoc, show (5 : ZMod 7)+2 = 0 by decide, add_zero]
    exact (h₂ j (hi.symm ▸ hij.symm)).elim
  · change j = i + (6 : ZMod 7) at hj
    have hi : j+1 = i := by rw [hj, add_assoc, show (6 : ZMod 7)+1 = 0 by decide, add_zero]
    exact (h₁ j (hi.symm ▸ hij.symm)).elim

omit [DecidableEq V] in
private def makeSeven (tree : ShortLayers G) (u a b x y d e : V)
    (h₀ : G.Adj u a) (h₁ : G.Adj a b) (h₂ : G.Adj b x) (h₃ : G.Adj x y)
    (h₄ : G.Adj y d) (h₅ : G.Adj d e) (h₆ : G.Adj e u) : Cyclic G 7 := by
  let c : ZMod 7 → V := ![u,a,b,x,y,d,e]
  have h (i : ZMod 7) : G.Adj (c i) (c (i+1)) := by fin_cases i <;> assumption
  exact ⟨c,cyclic_seven_injective G tree c h,h⟩

private lemma cycle7_arms (c : Cyclic G 7) :
    (c.1 1,c.1 2) ∈ geod3 G (c.1 0) (c.1 3) ∧
      (c.1 6,c.1 5) ∈ geod3 G (c.1 0) (c.1 4) := by
  constructor
  · exact (mem_geod3 G).mpr ⟨c.2.2 0,c.2.2 1,c.2.2 2,
      cycle_ne G c (by decide),cycle_ne G c (by decide)⟩
  · exact (mem_geod3 G).mpr ⟨(c.2.2 6).symm,(c.2.2 5).symm,(c.2.2 4).symm,
      cycle_ne G c (by decide),cycle_ne G c (by decide)⟩

private lemma cycle7_not_six (B : Boundary G) (c : Cyclic G 7) (i : ZMod 7) :
    c.1 i ∉ sixVertices G := by
  intro hu
  let d := cycleShift G c i
  have hroot : d.1 0 = c.1 i := by simp [d, cycleShift]
  have h := Boundary.six_no_third G B (hroot.symm ▸ hu)
  have ⟨hp,hq⟩ := cycle7_arms G d
  exact (Nat.ne_of_gt (within_pos G (geod3_layers G B.tree hp).2.2
    (geod3_layers G B.tree hq).2.2 (d.2.2 3))) h

private def sixPairs : Finset (V × V) :=
  univ.filter fun vz => (geod3 G vz.1 vz.2).card = 2

private lemma mem_sixPairs {v z : V} : (v,z) ∈ sixPairs G ↔ (geod3 G v z).card = 2 := by
  simp [sixPairs]

private lemma card_sixPairs (B : Boundary G) : (sixPairs G).card = (sixVertices G).card := by
  apply card_bij (fun vz _ => vz.1)
  · rintro ⟨v,z⟩ h
    exact (geod3_collision G B.tree (B.merges G v) ((mem_sixPairs G).mp h).ge).1
  · rintro ⟨v,z⟩ h ⟨v',z'⟩ h' he
    change v = v' at he
    subst v'
    have hp := geod3_collision G B.tree (B.merges G v) ((mem_sixPairs G).mp h).ge
    have hq := geod3_collision G B.tree (B.merges G v) ((mem_sixPairs G).mp h').ge
    obtain ⟨x,_,hx⟩ := merge_one_unique G hp.1
    have hzz := (hx _ hp.2).trans (hx _ hq.2).symm
    cases hzz
    rfl
  · intro v hv
    obtain ⟨z,⟨hz,hc⟩,_⟩ := merge_one_unique G hv
    exact ⟨(v,z),(mem_sixPairs G).mpr (geod3_two_of_collision G B.tree hz hc),rfl⟩

private lemma swap_sixPairs {v z : V} (h : (v,z) ∈ sixPairs G) : (z,v) ∈ sixPairs G :=
  (mem_sixPairs G).mpr ((card_geod3_rev G v z).symm.trans ((mem_sixPairs G).mp h))

private lemma sixPairs_ne (B : Boundary G) {v z : V} (h : (v,z) ∈ sixPairs G) : v ≠ z := by
  have hx := (geod3_collision G B.tree (B.merges G v) ((mem_sixPairs G).mp h).ge).2.1
  exact layer_ne G (by decide : 0 ≠ 3) ((mem_layer G).mpr edist_self) hx

private lemma six_pairs_neighbors (B : Boundary G) {v z : V} (h : (v,z) ∈ sixPairs G) :
    (nbr G (layer G z 4) v).card = 5 := by
  have hn := geod3_collision G B.tree (B.merges G z) ((mem_sixPairs G).mp (swap_sixPairs G h)).ge
  have hzero : (nbr G (layer G z 3) v).card = 0 := by
    have hs := single_le_sum (f := fun x => (nbr G (layer G z 3) x).card)
      (fun _ _ => Nat.zero_le _) hn.2.1
    rw [← within, Boundary.six_no_third G B hn.1] at hs
    omega
  have hc := neighbor_layer_card G hn.2.1
  have hp := collision_eq G z hn.2.1
  rw [B.regular v] at hc
  change pCount G z v + (nbr G (layer G z 3) v).card + (nbr G (layer G z 4) v).card = 7 at hc
  omega

private lemma delta_of_six_child (B : Boundary G) {v z u : V} (hvz : (v,z) ∈ sixPairs G)
    (hu : u ∈ nbr G (layer G z 4) v) : delta G z u = 1 := by
  have hn := geod3_collision G B.tree (B.merges G z) ((mem_sixPairs G).mp (swap_sixPairs G hvz)).ge
  have hv : v ∈ nbr G (layer G z 3) u := (mem_nbr G).mpr ⟨hn.2.1,((mem_nbr G).mp hu).2.symm⟩
  have h := single_le_sum (f := collision G z) (fun _ _ => Nat.zero_le _) hv
  have h' := (delta_le G (u := z) (x := u)).trans (B.merges G z)
  change collision G z v ≤ delta G z u at h
  omega

private lemma geod4_six_child (B : Boundary G) {v z u : V} (hvz : (v,z) ∈ sixPairs G)
    (hu : u ∈ nbr G (layer G z 4) v) : (geod4 G u z).card = 4 := by
  have hz := (geod3_collision G B.tree (B.merges G z) ((mem_sixPairs G).mp (swap_sixPairs G hvz)).ge).1
  have hzu := ((mem_nbr G).mp hu).1
  have huz : z ∈ layer G u 4 := (mem_layer G).mpr (G.edist_comm.trans ((mem_layer G).mp hzu))
  have hdef := (merge_one_extremal G B.tree B.regular B.noFar B.edges ((mem_sixVertices G).mp hz)).2.2.2.1
    u (layer_outer G hzu)
  have hcase := defect_cases G B.tree B.regular (B.merges G z) (layer_outer G hzu) hdef
  have hδ := delta_of_six_child G B hvz hu
  have hw := paths_four_sum G B.tree z u
  have h : (geod4 G z u).card = 4 := by rw [card_geod4 G B.tree]; omega
  rw [← h]
  apply card_bij (fun abc _ => (abc.2.2,abc.2.1,abc.1))
  · rintro ⟨a,b,c⟩ hp
    exact geod4_rev G B.tree huz hp
  · rintro ⟨a,b,c⟩ _ ⟨d,e,f⟩ _ h
    simpa [and_assoc, and_comm, and_left_comm] using h
  · rintro ⟨a,b,c⟩ hp
    exact ⟨(c,b,a),geod4_rev G B.tree hzu hp,rfl⟩

private lemma geod4_prefix_fiber (tree : ShortLayers G) {u x v : V}
    (hx : x ∈ layer G u 4) (huv : G.Adj u v) :
    ((geod4 G u x).filter (fun abc => abc.1 = v)).card = (geod3 G v x).card := by
  apply card_bij (fun abc _ => (abc.2.1,abc.2.2))
  · rintro ⟨a,b,c⟩ hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    change a = v at he
    subst a
    have hc := (mem_geod4 G).mp hp
    have hg := (mem_geod3 G).mp hc.2.2
    exact (mem_geod3 G).mpr ⟨hg.2.1,hg.2.2.1,hc.2.1,hg.2.2.2.2,
      layer_ne G (by decide : 2 ≠ 4) (geod4_layers G tree hp).2.1 hx⟩
  · rintro ⟨a,b,c⟩ h ⟨d,e,f⟩ h' hbc
    have ha : a = v := (mem_filter.mp h).2
    have hd : d = v := (mem_filter.mp h').2
    simpa [ha,hd] using hbc
  · rintro ⟨b,c⟩ h
    have hp := (mem_geod3 G).mp h
    have hne : u ≠ b := by
      intro he
      subst b
      have hux := G.edist_triangle (u := u) (v := c) (w := x)
      rw [(mem_layer G).mp hx,edist_eq_one_iff_adj.mpr hp.2.1,
        edist_eq_one_iff_adj.mpr hp.2.2.1] at hux
      norm_num at hux
    have h₃ := (mem_geod3 G).mpr ⟨huv,hp.1,hp.2.1,hne,hp.2.2.2.1⟩
    exact ⟨(v,b,c),mem_filter.mpr ⟨(mem_geod4 G).mpr
      ⟨(geod3_layers G tree h₃).2.2,hp.2.2.1,h₃⟩,rfl⟩,rfl⟩

private lemma repeat_child_not_six (B : Boundary G) {v z u : V}
    (hvz : (v,z) ∈ sixPairs G) (hu : u ∈ nbr G (layer G z 4) v) :
    u ∉ sixVertices G := by
  intro hz
  have hzu := ((mem_nbr G).mp hu).1
  have huz : z ∈ layer G u 4 := (mem_layer G).mpr (G.edist_comm.trans ((mem_layer G).mp hzu))
  have hv : G.Adj u v := ((mem_nbr G).mp hu).2.symm
  have hrep := merge_one_no_repeat G B.tree B.regular B.noFar B.edges
    ((mem_sixVertices G).mp hz) (layer_outer G huz)
  have hre := hrep.symm
  rw [← card_geod4 G B.tree, directions_image G B.tree, card_image_iff] at hre
  have h := geod4_prefix_fiber G B.tree huz hv
  rw [(mem_sixPairs G).mp hvz] at h
  have hl : ((geod4 G u z).filter (fun abc => abc.1 = v)).card ≤ 1 :=
    card_le_one.mpr fun a ha b hb => hre (mem_filter.mp ha).1 (mem_filter.mp hb).1
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  omega

private lemma repeat_child_inner_degree (B : Boundary G) {v z u : V}
    (hvz : (v,z) ∈ sixPairs G) (hu : u ∈ nbr G (layer G z 4) v) :
    innerDeg G u z = 3 := by
  have h0 : merge G u = 0 := by
    have hn : merge G u ≠ 1 := mt (mem_sixVertices G).mpr (repeat_child_not_six G B hvz hu)
    have hm := B.merges G u
    omega
  have hδ : delta G u z = 0 := by have h := delta_le G (u := u) (x := z); omega
  have hw := paths_four_sum G B.tree u z
  rw [← card_geod4 G B.tree, geod4_six_child G B hvz hu, hδ, add_zero] at hw
  have huz : z ∈ layer G u 4 :=
    (mem_layer G).mpr (G.edist_comm.trans ((mem_layer G).mp ((mem_nbr G).mp hu).1))
  have hb := (outer_neighbor_card G (layer_outer G huz)).trans (B.regular z)
  change aCount G u z + innerDeg G u z = 7 at hb
  omega

private def orderedPairTotal (u : V) : ℕ :=
  ∑ x ∈ outer G u 4, paths G u 4 x * (paths G u 4 x - 1)

private lemma local_pair_balance (B : Boundary G) (u : V) :
    2 * orderedPairTotal G u + sigmaTotal G u + 2 * repeatTotal G u +
      82 * merge G u + 19 * within G u 3 = 8050 := by
  have hδ : (∑ x ∈ outer G u 4, delta G u x) = 5 * merge G u := by
    have hl := deltaTotal_le G B.regular u
    have hm := B.merges G u
    by_cases h : merge G u = 1
    · rw [h]
      exact (merge_one_extremal G B.tree B.regular B.noFar B.edges h).2.2.2.2
    · omega
  have hw :
      (∑ x ∈ outer G u 4, paths G u 4 x) = parentTotal G u + 5 * merge G u := by
    simp_rw [paths_four_sum G B.tree]
    rw [sum_add_distrib, hδ, parentTotal]
  have hwδ :
      (∑ x ∈ outer G u 4, paths G u 4 x * delta G u x) = 4 * (5 * merge G u) := by
    rw [← hδ, mul_sum]
    apply sum_congr rfl
    intro x hx
    by_cases hz : delta G u x = 0
    · simp [hz]
    have hm := B.merges G u
    have hl := delta_le G (u := u) (x := x)
    have hmerge : merge G u = 1 := by omega
    have hdef := (merge_one_extremal G B.tree B.regular B.noFar B.edges hmerge).2.2.2.1 x hx
    have hc := defect_cases G B.tree B.regular hm hx hdef
    have hp : paths G u 4 x = 4 := by rw [paths_four_sum G B.tree]; omega
    rw [hp]
  have hprod :
      orderedPairTotal G u + degreeProduct G u =
        6 * (∑ x ∈ outer G u 4, paths G u 4 x) +
        (∑ x ∈ outer G u 4, paths G u 4 x * delta G u x) := by
    rw [orderedPairTotal, degreeProduct, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    have hb := (outer_neighbor_card G hx).trans (B.regular x)
    change aCount G u x + innerDeg G u x = 7 at hb
    have hp := paths_four_sum G B.tree u x
    by_cases hz : paths G u 4 x = 0
    · simp [hz]
    calc
      _ = paths G u 4 x * ((paths G u 4 x - 1) + innerDeg G u x) := by rw [Nat.mul_add]
      _ = paths G u 4 x * (6 + delta G u x) := by congr 1; omega
      _ = _ := by rw [Nat.mul_add, Nat.mul_comm 6]
  rw [hw, hwδ] at hprod
  have hdir := direction_balance G B.noFar B.regular u
  rw [innerTotal_seven G B.tree B.regular B.edges] at hdir
  have hp := parentTotal_seven G B.tree B.regular u
  omega

/-! ### Counting the contributions from pairs of shortest paths that meet -/

private lemma even_card_of_involution {α : Type*} [Fintype α] (S : Finset α)
    (f : α → α) (hmap : ∀ a ∈ S, f a ∈ S) (hinv : Function.Involutive f)
    (hfree : ∀ a ∈ S, a ≠ f a) : Even S.card := by
  classical
  let e := Fintype.equivFin α
  let L := S.filter (fun a => e a < e (f a))
  let R := S.filter (fun a => e (f a) < e a)
  have hdis : Disjoint L R := by
    exact disjoint_left.mpr fun a ha hb => lt_asymm (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hcover : L ∪ R = S := by
    apply le_antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro a ha
    rcases lt_or_gt_of_ne (e.injective.ne (hfree a ha)) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)
  have he : L.card = R.card := by
    apply card_bij (fun a _ => f a)
    · intro a ha
      have ⟨hm,hl⟩ := mem_filter.mp ha
      apply mem_filter.mpr
      refine ⟨hmap a hm, ?_⟩
      rwa [hinv a]
    · intro a _ b _ h
      exact hinv.injective h
    · intro a ha
      have ⟨hm,hr⟩ := mem_filter.mp ha
      refine ⟨f a,mem_filter.mpr ⟨hmap a hm, ?_⟩,hinv a⟩
      rwa [hinv a]
  exact ⟨L.card, by rw [← hcover, card_union_of_disjoint hdis, ← he]⟩

private lemma sixVertices_even (B : Boundary G) : Even (sixVertices G).card := by
  rw [← card_sixPairs G B]
  apply even_card_of_involution (sixPairs G) Prod.swap
  · rintro ⟨v,z⟩ h
    exact swap_sixPairs G h
  · rintro ⟨v,z⟩
    rfl
  · rintro ⟨v,z⟩ h he
    exact sixPairs_ne G B h (congrArg Prod.fst he)

private lemma geod4_empty_of_not_layer {u x : V}
    (hx : x ∈ outer G u 4) (hn : x ∉ layer G u 4) : geod4 G u x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,b,c⟩ h
  have hp := (mem_geod4 G).mp h
  exact hn (next_layer G hp.1 hx hp.2.1)

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma sum_layer_four {u : V} (f : V → ℕ)
    (hz : ∀ x ∈ outer G u 4, x ∉ layer G u 4 → f x = 0) :
    (∑ x ∈ outer G u 4, f x) = ∑ x ∈ layer G u 4, f x :=
  (sum_subset (fun _ hx => layer_outer G hx) hz).symm

private lemma sum_merge (B : Boundary G) :
    ∑ u : V, merge G u = (sixVertices G).card := by
  have h (u : V) : merge G u = if merge G u = 1 then 1 else 0 := by
    have hl := B.merges G u
    split <;> omega
  rw [sum_congr rfl (fun u _ => h u)]
  simp [sixVertices]

private def repeatDirs (u x : V) : Finset V :=
  (directions G u 4 x).filter fun v => (v,x) ∈ sixPairs G

private lemma repeatDirs_eq (B : Boundary G) {u x : V} (hx : x ∈ layer G u 4) :
    dirRepeat G u x = (repeatDirs G u x).card := by
  rw [dirRepeat, ← card_geod4 G B.tree,
    card_eq_sum_card_fiberwise (f := Prod.fst) (t := directions G u 4 x) (by
      intro abc habc
      rw [directions_image G B.tree]
      exact mem_image_of_mem _ habc)]
  have hlocal (v : V) (hv : v ∈ directions G u 4 x) :
      ((geod4 G u x).filter (fun abc => abc.1 = v)).card =
        1 + if v ∈ repeatDirs G u x then 1 else 0 := by
    have h₁ := ((directions_four G).mp hv).choose_spec.choose_spec.1
    have huv := edist_eq_one_iff_adj.mp ((mem_layer G).mp h₁)
    have hf := geod4_prefix_fiber G B.tree hx huv
    have hl := geod3_le_two G B.tree (x := x) (B.merges G v)
    have hp : 0 < ((geod4 G u x).filter (fun abc => abc.1 = v)).card := by
      rw [directions_image G B.tree] at hv
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
    have he : v ∈ repeatDirs G u x ↔ (geod3 G v x).card = 2 := by
      simp [repeatDirs,hv,mem_sixPairs]
    rw [hf] at hp ⊢
    by_cases ht : v ∈ repeatDirs G u x
    · simp [ht, he.mp ht]
    · have hn := mt he.mpr ht
      simp [ht]
      omega
  rw [sum_congr rfl hlocal, sum_add_distrib, ← sum_filter]
  have hd : (directions G u 4 x).filter (· ∈ repeatDirs G u x) = repeatDirs G u x :=
    by
      ext v
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun h => (mem_filter.mp h).1
  simp [hd]

private lemma mem_repeatDirs_iff (B : Boundary G) {u x v : V} (hx : x ∈ layer G u 4) :
    v ∈ repeatDirs G u x ↔ (v,x) ∈ sixPairs G ∧ G.Adj u v := by
  constructor
  · intro hv
    obtain ⟨hdir,hsix⟩ := mem_filter.mp hv
    have hl := ((directions_four G).mp hdir).choose_spec.choose_spec.1
    exact ⟨hsix,edist_eq_one_iff_adj.mp ((mem_layer G).mp hl)⟩
  · rintro ⟨hsix,huv⟩
    apply mem_filter.mpr
    refine ⟨?_,hsix⟩
    rw [directions_image G B.tree]
    have h := geod4_prefix_fiber G B.tree hx huv
    rw [(mem_sixPairs G).mp hsix] at h
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < ((geod4 G u x).filter (fun abc => abc.1 = v)).card by omega)
    exact mem_image.mpr ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

private def repeatIncidences : Finset (Σ _u : V, Σ _x : V, V) :=
  (univ : Finset V).sigma fun u => (layer G u 4).sigma fun x => repeatDirs G u x

private lemma mem_repeatIncidences (B : Boundary G) {u x v : V} :
    (⟨u,x,v⟩ : Σ _u : V, Σ _x : V, V) ∈ repeatIncidences G ↔
      (v,x) ∈ sixPairs G ∧ u ∈ nbr G (layer G x 4) v := by
  simp only [repeatIncidences, mem_sigma, mem_univ, true_and, mem_nbr]
  constructor
  · rintro ⟨hx,hv⟩
    obtain ⟨hm,h⟩ := (mem_repeatDirs_iff G B hx).mp hv
    exact ⟨hm,(mem_layer G).mpr (G.edist_comm.trans ((mem_layer G).mp hx)),h.symm⟩
  · rintro ⟨hm,hx,h⟩
    have hd : x ∈ layer G u 4 := (mem_layer G).mpr (G.edist_comm.trans ((mem_layer G).mp hx))
    exact ⟨hd,(mem_repeatDirs_iff G B hd).mpr ⟨hm,h.symm⟩⟩

private lemma card_repeatIncidences (B : Boundary G) :
    (repeatIncidences G).card = 5 * (sixVertices G).card := by
  let S := (sixPairs G).sigma (fun p => nbr G (layer G p.2 4) p.1)
  have h : (repeatIncidences G).card = S.card := by
    apply card_bij (fun r _ => ⟨(r.2.2,r.2.1),r.1⟩)
    · rintro ⟨u,x,v⟩ hr
      exact mem_sigma.mpr ((mem_repeatIncidences G B).mp hr)
    · rintro ⟨u,x,v⟩ _ ⟨u',x',v'⟩ _ he
      cases he
      rfl
    · rintro ⟨⟨v,x⟩,u⟩ hr
      exact ⟨⟨u,x,v⟩,(mem_repeatIncidences G B).mpr (mem_sigma.mp hr),rfl⟩
  rw [h, Finset.card_sigma, sum_congr rfl (fun p hp => six_pairs_neighbors G B hp)]
  simp [card_sixPairs G B, Nat.mul_comm]

private lemma sum_repeatTotal (B : Boundary G) :
    ∑ u : V, repeatTotal G u = 15 * (sixVertices G).card := by
  have h (u : V) : repeatTotal G u = ∑ x ∈ layer G u 4, 3 * (repeatDirs G u x).card := by
    rw [repeatTotal, sum_layer_four G _ (by
      intro x hx hn
      have hz := geod4_empty_of_not_layer G hx hn
      have hp := card_geod4 G B.tree u x
      simp [hz] at hp
      simp [dirRepeat, ← hp])]
    apply sum_congr rfl
    intro x hx
    rw [repeatDirs_eq G B hx]
    by_cases he : (repeatDirs G u x).Nonempty
    · obtain ⟨v,hv⟩ := he
      have h' := (mem_repeatIncidences G B).mp (show
          (⟨u,x,v⟩ : Σ _u : V, Σ _x : V, V) ∈ repeatIncidences G from
          mem_sigma.mpr ⟨mem_univ _,mem_sigma.mpr ⟨hx,hv⟩⟩)
      rw [repeat_child_inner_degree G B h'.1 h'.2, Nat.mul_comm]
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  have hc := card_repeatIncidences G B
  simp only [repeatIncidences, Finset.card_sigma] at hc
  simp_rw [h, ← mul_sum]
  rw [hc]
  omega

private lemma two_le_card_of_ne {α : Type*} {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) : 2 ≤ S.card := by
  by_contra! h
  exact hne (card_le_one.mp (by omega) a ha b hb)

private lemma geod4_middle_first (tree : ShortLayers G) {u a b c d e x : V}
    (hp : (a,b,c) ∈ geod4 G u x) (hq : (d,b,e) ∈ geod4 G u x) : a = d := by
  have h₁ := (mem_geod3 G).mp ((mem_geod4 G).mp hp).2.2
  have h₂ := (mem_geod3 G).mp ((mem_geod4 G).mp hq).2.2
  have h₃ := geod4_layers G tree hp
  have h₄ := geod4_layers G tree hq
  exact parent_ident G (tree.unique u 1 (by decide) b h₃.2.1) h₃.1 h₄.1 h₁.2.1.symm h₂.2.1.symm

private lemma geod4_shared_ends_eq (tree : ShortLayers G) {u a b c e x : V}
    (hp : (a,b,c) ∈ geod4 G u x) (hq : (a,e,c) ∈ geod4 G u x) : b = e := by
  have h₁ := (mem_geod3 G).mp ((mem_geod4 G).mp hp).2.2
  have h₂ := (mem_geod3 G).mp ((mem_geod4 G).mp hq).2.2
  have h₃ := geod4_layers G tree hp
  have h₄ := geod4_layers G tree hq
  have hba : b ∈ layer G a 1 := (mem_layer G).mpr (edist_eq_one_iff_adj.mpr h₁.2.1)
  have hea : e ∈ layer G a 1 := (mem_layer G).mpr (edist_eq_one_iff_adj.mpr h₂.2.1)
  have hac : a ≠ c := layer_ne G (by decide : 1 ≠ 3) h₃.1 h₄.2.2
  have hca := (two_steps G tree h₁.2.1 h₁.2.2.1 hac).2
  exact parent_ident G (tree.unique a 1 (by decide) c hca) hba hea h₁.2.2.1.symm h₂.2.2.1.symm

private def joinEight (tree : ShortLayers G) {u a b c x f e d : V}
    (hp : (a,b,c) ∈ geod4 G u x) (hq : (d,e,f) ∈ geod4 G u x)
    (hx : x ∈ layer G u 3 ∨ x ∈ layer G u 4) (h₁ : a ≠ d) (h₃ : c ≠ f) :
    Cyclic G 8 := by
  have habc := geod4_layers G tree hp
  have hdef := geod4_layers G tree hq
  have hcx := ((mem_geod4 G).mp hp).2.1
  have hfx := ((mem_geod4 G).mp hq).2.1
  have h₂ : b ≠ e := by
    intro hh
    subst e
    exact h₁ (geod4_middle_first G tree hp hq)
  have ⟨hua,hab,hbc,_,_⟩ := (mem_geod3 G).mp ((mem_geod4 G).mp hp).2.2
  have ⟨hud,hde,hef,_,_⟩ := (mem_geod3 G).mp ((mem_geod4 G).mp hq).2.2
  let q : ZMod 8 → V := ![u,a,b,c,x,f,e,d]
  refine ⟨q, ?_, ?_⟩
  · obtain ⟨l, hl, hxl⟩ : ∃ l : ℕ, (l = 3 ∨ l = 4) ∧ x ∈ layer G u l := by
      rcases hx with h | h
      · exact ⟨3,Or.inl rfl,h⟩
      · exact ⟨4,Or.inr rfl,h⟩
    let depth : ZMod 8 → ℕ := ![0,1,2,3,l,3,2,1]
    have hlevel (i : ZMod 8) : q i ∈ layer G u (depth i) := by
      have h0 : u ∈ layer G u 0 := (mem_layer G).mpr edist_self
      obtain ⟨ha,hb,hc⟩ := habc
      obtain ⟨hd,he,hf⟩ := hdef
      fin_cases i <;> assumption
    intro i j hij
    have hdepth : depth i = depth j := by
      by_contra h
      exact layer_ne G h (hlevel i) (hlevel j) hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals try solve
      | exact (h₁ hij).elim
      | exact (h₁ hij.symm).elim
      | exact (h₂ hij).elim
      | exact (h₂ hij.symm).elim
      | exact (h₃ hij).elim
      | exact (h₃ hij.symm).elim
      | exact (hcx.ne hij).elim
      | exact (hcx.ne hij.symm).elim
      | exact (hfx.ne hij).elim
      | exact (hfx.ne hij.symm).elim
    all_goals
      exfalso
      dsimp [depth] at hdepth
      omega
  · intro i
    have h₄ := hfx.symm
    have h₅ := hef.symm
    have h₆ := hde.symm
    have h₇ := hud.symm
    fin_cases i <;> assumption


private lemma cycle8_arms (tree : ShortLayers G) (c : Cyclic G 8) :
    (c.1 1,c.1 2,c.1 3) ∈ geod4 G (c.1 0) (c.1 4) ∧
      (c.1 7,c.1 6,c.1 5) ∈ geod4 G (c.1 0) (c.1 4) := by
  have h₁ : (c.1 1,c.1 2) ∈ geod3 G (c.1 0) (c.1 3) :=
    (mem_geod3 G).mpr ⟨c.2.2 0,c.2.2 1,c.2.2 2,cycle_ne G c (by decide),cycle_ne G c (by decide)⟩
  have h₂ : (c.1 7,c.1 6) ∈ geod3 G (c.1 0) (c.1 5) :=
    (mem_geod3 G).mpr ⟨(c.2.2 7).symm,(c.2.2 6).symm,(c.2.2 5).symm,
      cycle_ne G c (by decide),cycle_ne G c (by decide)⟩
  exact ⟨(mem_geod4 G).mpr ⟨(geod3_layers G tree h₁).2.2,c.2.2 3,h₁⟩,
    (mem_geod4 G).mpr ⟨(geod3_layers G tree h₂).2.2,(c.2.2 4).symm,h₂⟩⟩

private lemma cycle8_opposite_layers (B : Boundary G) (c : Cyclic G 8) :
    c.1 4 ∈ layer G (c.1 0) 3 ∨ c.1 4 ∈ layer G (c.1 0) 4 := by
  obtain ⟨hp,hq⟩ := cycle8_arms G B.tree c
  have h₃ := ((mem_geod4 G).mp hp).1
  obtain ⟨j,hj,hj₁,hj₂⟩ := adj_layer_bounds G h₃ (c.2.2 3)
  have he : j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases he with rfl | rfl | rfl
  · obtain ⟨a,ha⟩ := parent G hj
    obtain ⟨ha,hxa⟩ := (mem_nbr G).mp ha
    have hp' := geod3_of_layers G ha hj h₃ hxa.symm (c.2.2 3).symm
    have hq' := geod3_of_layers G ha hj ((mem_geod4 G).mp hq).1 hxa.symm (c.2.2 4)
    have hn₁ := two_le_card_of_ne ((mem_geod4 G).mp hp).2.2 hp'
      (fun he => cycle_ne G c (by decide : (2 : ZMod 8) ≠ 4) (congrArg Prod.snd he))
    have hn₂ := two_le_card_of_ne ((mem_geod4 G).mp hq).2.2 hq'
      (fun he => cycle_ne G c (by decide : (6 : ZMod 8) ≠ 4) (congrArg Prod.snd he))
    obtain ⟨hu,h₁⟩ := geod3_collision G B.tree (B.merges G (c.1 0)) hn₁
    have h₂ := (geod3_collision G B.tree (B.merges G (c.1 0)) hn₂).2
    obtain ⟨x,_,huniq⟩ := merge_one_unique G hu
    exact (cycle_ne G c (by decide : (3 : ZMod 8) ≠ 5) ((huniq _ h₁).trans (huniq _ h₂).symm)).elim
  · exact Or.inl hj
  · exact Or.inr hj

private def nearEight : Finset (Cyclic G 8) :=
  univ.filter fun c => c.1 4 ∈ layer G (c.1 0) 3

private def deepEight : Finset (Cyclic G 8) :=
  univ.filter fun c => c.1 4 ∈ layer G (c.1 0) 4

omit [DecidableRel G.Adj] in
private lemma mem_nearEight {c : Cyclic G 8} : c ∈ nearEight G ↔ c.1 4 ∈ layer G (c.1 0) 3 := by
  simp [nearEight]

omit [DecidableRel G.Adj] in
private lemma mem_deepEight {c : Cyclic G 8} : c ∈ deepEight G ↔ c.1 4 ∈ layer G (c.1 0) 4 := by
  simp [deepEight]

private lemma card_split_eight (B : Boundary G) :
    Fintype.card (Cyclic G 8) = (nearEight G).card + (deepEight G).card := by
  have hd : Disjoint (nearEight G) (deepEight G) :=
    disjoint_left.mpr fun c hc hd => layer_ne G (by decide : 3 ≠ 4) ((mem_nearEight G).mp hc)
      ((mem_deepEight G).mp hd) rfl
  have hc : nearEight G ∪ deepEight G = univ := by
    ext c
    simpa only [mem_union, mem_nearEight, mem_deepEight, mem_univ, iff_true] using
      cycle8_opposite_layers G B c
  rw [← card_union_of_disjoint hd, hc, card_univ]

private abbrev PathTriple := V × V × V

private abbrev RootPair := Σ _u : V, Σ _x : V, PathTriple (V := V) × PathTriple (V := V)

private def rootPairs : Finset (RootPair (V := V)) :=
  (univ : Finset V).sigma fun u => (layer G u 4).sigma fun x => (geod4 G u x).offDiag

private lemma mem_rootPairs {u x : V} {p q : PathTriple (V := V)} :
    (⟨u,x,p,q⟩ : RootPair (V := V)) ∈ rootPairs G ↔
      x ∈ layer G u 4 ∧ p ∈ geod4 G u x ∧ q ∈ geod4 G u x ∧ p ≠ q := by
  simp [rootPairs, mem_offDiag]

private lemma card_rootPairs (B : Boundary G) :
    (rootPairs G).card = ∑ u : V, orderedPairTotal G u := by
  simp only [rootPairs, Finset.card_sigma, offDiag_card, card_geod4 G B.tree, ← Nat.mul_sub_one]
  apply sum_congr rfl
  intro u _
  symm
  apply sum_layer_four G
  intro x hx hn
  have h := card_geod4 G B.tree u x
  simp [geod4_empty_of_not_layer G hx hn] at h
  simp [← h]

private def sharedFirst : Finset (RootPair (V := V)) :=
  (rootPairs G).filter fun r => r.2.2.1.1 = r.2.2.2.1

private def sharedLast : Finset (RootPair (V := V)) :=
  (rootPairs G).filter fun r => r.2.2.1.2.2 = r.2.2.2.2.2

private def separatePairs : Finset (RootPair (V := V)) :=
  (rootPairs G).filter fun r => r.2.2.1.1 ≠ r.2.2.2.1 ∧ r.2.2.1.2.2 ≠ r.2.2.2.2.2

private lemma card_sharedFirst (B : Boundary G) :
    (sharedFirst G).card = 2 * (repeatIncidences G).card := by
  let f (r : RootPair (V := V)) : Σ _u : V, Σ _x : V, V := ⟨r.1,r.2.1,r.2.2.1.1⟩
  have hmap : ∀ r ∈ sharedFirst G, f r ∈ repeatIncidences G := by
    rintro ⟨u,x,p,q⟩ hr
    obtain ⟨hroot,he⟩ := mem_filter.mp hr
    obtain ⟨hx,hp,hq,hne⟩ := (mem_rootPairs G).mp hroot
    have ha : p.1 ∈ layer G u 1 := by
      rcases p with ⟨a,b,c⟩
      exact (geod4_layers G B.tree hp).1
    have huv := edist_eq_one_iff_adj.mp ((mem_layer G).mp ha)
    have hpre := geod4_prefix_fiber G B.tree hx huv
    have h₂ : 2 ≤ ((geod4 G u x).filter (fun abc => abc.1 = p.1)).card :=
      two_le_card_of_ne (mem_filter.mpr ⟨hp,rfl⟩) (mem_filter.mpr ⟨hq,he.symm⟩) hne
    rw [hpre] at h₂
    have hle := geod3_le_two G B.tree (x := x) (B.merges G p.1)
    have hh : (p.1,x) ∈ sixPairs G := (mem_sixPairs G).mpr (by omega)
    exact mem_sigma.mpr ⟨mem_univ _,mem_sigma.mpr ⟨hx,(mem_repeatDirs_iff G B hx).mpr ⟨hh,huv⟩⟩⟩
  have hfib : ∀ a ∈ repeatIncidences G, ((sharedFirst G).filter (fun r => f r = a)).card = 2 := by
    rintro ⟨u,x,v⟩ ha
    have ⟨hpair,hv⟩ := (mem_repeatIncidences G B).mp ha
    obtain ⟨_, hx, _⟩ := show u ∈ (univ : Finset V) ∧ x ∈ layer G u 4 ∧ v ∈ repeatDirs G u x by
      simpa only [repeatIncidences, mem_sigma] using ha
    let T := (geod4 G u x).filter fun p => p.1 = v
    have hT : T.card = 2 :=
      (geod4_prefix_fiber G B.tree hx ((mem_nbr G).mp hv).2.symm).trans ((mem_sixPairs G).mp hpair)
    have hcard : ((sharedFirst G).filter (fun r => f r = ⟨u,x,v⟩)).card = T.offDiag.card := by
      apply card_bij (fun r _ => r.2.2)
      · rintro ⟨u',x',p,q⟩ hr
        obtain ⟨hs,he⟩ := mem_filter.mp hr
        have he₁ : u' = u := congrArg Sigma.fst he
        subst u'
        have he₂ : x' = x := congrArg (fun r : Σ _u : V, Σ _x : V, V => r.2.1) he
        subst x'
        have hv' : p.1 = v := congrArg (fun r : Σ _u : V, Σ _x : V, V => r.2.2) he
        obtain ⟨hr,hpq⟩ := mem_filter.mp hs
        obtain ⟨_,hp,hq,hn⟩ := (mem_rootPairs G).mp hr
        exact mem_offDiag.mpr ⟨mem_filter.mpr ⟨hp,hv'⟩,
          mem_filter.mpr ⟨hq,hpq.symm.trans hv'⟩,hn⟩
      · rintro ⟨u₁,x₁,p₁,q₁⟩ h₁ ⟨u₂,x₂,p₂,q₂⟩ h₂ he
        have hu₁ : u₁ = u := congrArg Sigma.fst (mem_filter.mp h₁).2
        have hu₂ : u₂ = u := congrArg Sigma.fst (mem_filter.mp h₂).2
        have hx₁ : x₁ = x := congrArg (fun r : Σ _u : V, Σ _x : V, V => r.2.1) (mem_filter.mp h₁).2
        have hx₂ : x₂ = x := congrArg (fun r : Σ _u : V, Σ _x : V, V => r.2.1) (mem_filter.mp h₂).2
        subst u₁ u₂ x₁ x₂
        exact congrArg (fun pq : PathTriple (V := V) × PathTriple (V := V) =>
          (⟨u,x,pq⟩ : RootPair (V := V))) he
      · rintro ⟨p,q⟩ h
        obtain ⟨hp,hq,hne⟩ := mem_offDiag.mp h
        obtain ⟨hp,hvp⟩ := mem_filter.mp hp
        obtain ⟨hq,hvq⟩ := mem_filter.mp hq
        have hroot := (mem_rootPairs G).mpr ⟨hx,hp,hq,hne⟩
        exact ⟨⟨u,x,p,q⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨hroot,hvp.trans hvq.symm⟩,
          congrArg (fun a => (⟨u,x,a⟩ : Σ _u : V, Σ _x : V, V)) hvp⟩,rfl⟩
    rw [hcard, offDiag_card, hT]
  rw [card_eq_sum_card_fiberwise hmap, sum_congr rfl hfib]
  simp [Nat.mul_comm]

private lemma card_sharedLast (B : Boundary G) : (sharedLast G).card = (sharedFirst G).card := by
  let rev (p : PathTriple (V := V)) : PathTriple (V := V) := (p.2.2,p.2.1,p.1)
  let f (r : RootPair (V := V)) : RootPair (V := V) :=
    ⟨r.2.1,r.1,rev r.2.2.1,rev r.2.2.2⟩
  have hinv : Function.Involutive f := by
    rintro ⟨u,x,⟨a,b,c⟩,⟨d,e,g⟩⟩
    rfl
  have hin : Function.Injective rev := fun _ _ h => congrArg rev h
  have hroot {r : RootPair (V := V)} (hr : r ∈ rootPairs G) : f r ∈ rootPairs G := by
    obtain ⟨u,x,⟨a,b,c⟩,⟨d,e,g⟩⟩ := r
    obtain ⟨hx,hp,hq,hne⟩ := (mem_rootPairs G).mp hr
    have hu : u ∈ layer G x 4 := (mem_layer G).mpr (G.edist_comm.trans ((mem_layer G).mp hx))
    exact (mem_rootPairs G).mpr ⟨hu,geod4_rev G B.tree hx hp,geod4_rev G B.tree hx hq,hin.ne hne⟩
  apply card_bij (fun r _ => f r)
  · intro r hr
    obtain ⟨hg,he⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hroot hg,he⟩
  · intro a _ b _ h
    exact hinv.injective h
  · intro r hr
    obtain ⟨hg,he⟩ := mem_filter.mp hr
    exact ⟨f r,mem_filter.mpr ⟨hroot hg,he⟩,hinv r⟩

private lemma card_pair_partition (B : Boundary G) :
    (rootPairs G).card = (separatePairs G).card + 2 * (sharedFirst G).card := by
  have hd : Disjoint (sharedFirst G) (sharedLast G) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨u,x,⟨a,b,c⟩,⟨d,e,f⟩⟩ h₁ h₃
    obtain ⟨hr,h₁⟩ := mem_filter.mp h₁
    have h₃ := (mem_filter.mp h₃).2
    change a = d at h₁
    change c = f at h₃
    subst d f
    obtain ⟨_,hp,hq,hne⟩ := (mem_rootPairs G).mp hr
    exact hne (congrArg (fun v => (a,v,c)) (geod4_shared_ends_eq G B.tree hp hq))
  have he : Disjoint (separatePairs G) (sharedFirst G ∪ sharedLast G) := by
    apply Finset.disjoint_left.mpr
    intro r hr h
    obtain ⟨h₁,h₃⟩ := (mem_filter.mp hr).2
    rcases mem_union.mp h with h | h
    · exact h₁ (mem_filter.mp h).2
    · exact h₃ (mem_filter.mp h).2
  have hcover : separatePairs G ∪ (sharedFirst G ∪ sharedLast G) = rootPairs G := by
    ext r
    simp only [mem_union, separatePairs, sharedFirst, sharedLast, mem_filter]
    tauto
  rw [← hcover, card_union_of_disjoint he, card_union_of_disjoint hd, card_sharedLast G B]
  omega

private lemma card_separatePairs (B : Boundary G) :
    (separatePairs G).card = (deepEight G).card := by
  symm
  apply card_bij (fun c _ =>
    ⟨c.1 0,c.1 4,(c.1 1,c.1 2,c.1 3),(c.1 7,c.1 6,c.1 5)⟩)
  · intro c hc
    obtain ⟨hp,hq⟩ := cycle8_arms G B.tree c
    have h₁ := cycle_ne G c (by decide : (1 : ZMod 8) ≠ 7)
    have h₃ := cycle_ne G c (by decide : (3 : ZMod 8) ≠ 5)
    exact mem_filter.mpr ⟨(mem_rootPairs G).mpr ⟨(mem_deepEight G).mp hc,hp,hq,
      fun he => h₁ (congrArg Prod.fst he)⟩,h₁,h₃⟩
  · intro c _ d _ he
    apply Subtype.ext
    funext i
    have h₀ := congrArg (fun r : RootPair (V := V) => r.1) he
    have hx := congrArg (fun r : RootPair (V := V) => r.2.1) he
    have hp := congrArg (fun r : RootPair (V := V) => r.2.2.1) he
    have hq := congrArg (fun r : RootPair (V := V) => r.2.2.2) he
    have h₁ := congrArg Prod.fst hp
    have h₂ := congrArg (fun p => p.2.1) hp
    have h₃ := congrArg (fun p => p.2.2) hp
    have h₇ := congrArg Prod.fst hq
    have h₆ := congrArg (fun p => p.2.1) hq
    have h₅ := congrArg (fun p => p.2.2) hq
    fin_cases i <;> assumption
  · rintro ⟨u,x,⟨a,b,c⟩,⟨d,e,f⟩⟩ hr
    obtain ⟨hm,h₁,h₃⟩ := mem_filter.mp hr
    obtain ⟨hx,hp,hq,_⟩ := (mem_rootPairs G).mp hm
    exact ⟨joinEight G B.tree hp hq (Or.inr hx) h₁ h₃,(mem_deepEight G).mpr hx,rfl⟩

private lemma global_ordered_pairs (B : Boundary G) :
    (∑ u : V, orderedPairTotal G u) + (nearEight G).card =
      Fintype.card (Cyclic G 8) + 20 * (sixVertices G).card := by
  have hparts := card_pair_partition G B
  rw [card_rootPairs G B, card_separatePairs G B, card_sharedFirst G B,
    card_repeatIncidences G B] at hparts
  have hsplit := card_split_eight G B
  omega

/-! ### Oriented seven-cycles and incidences with an external neighbor -/

private lemma geod3_exists {u x : V} (hx : x ∈ layer G u 3) : (geod3 G u x).Nonempty := by
  obtain ⟨a,b,ha,hb,_,hab,hbx⟩ := three_chain G hx
  exact ⟨(a,b),geod3_of_layers G ha hb hx hab hbx⟩

private lemma geod3_unique_on_seven (B : Boundary G) (c : Cyclic G 7) (i : ZMod 7)
    {x : V} {p q : V × V} (hp : p ∈ geod3 G (c.1 i) x) (hq : q ∈ geod3 G (c.1 i) x) :
    p = q :=
  geod3_unique_of_not_six G B.tree (B.merges G _) (cycle7_not_six G B c i) hp hq

private lemma cycle7_from_data_unique (B : Boundary G) {c d : Cyclic G 7}
    (h₀ : c.1 0 = d.1 0) (h₃ : c.1 3 = d.1 3) (h₄ : c.1 4 = d.1 4) : c = d := by
  obtain ⟨hp,hq⟩ := cycle7_arms G c
  obtain ⟨hp',hq'⟩ := cycle7_arms G d
  rw [← h₀, ← h₃] at hp'
  rw [← h₀, ← h₄] at hq'
  have h₁₂ := geod3_unique_on_seven G B c 0 hp hp'
  have h₆₅ := geod3_unique_on_seven G B c 0 hq hq'
  have h₁ := congrArg Prod.fst h₁₂
  have h₂ := congrArg Prod.snd h₁₂
  have h₅ := congrArg Prod.snd h₆₅
  have h₆ := congrArg Prod.fst h₆₅
  apply Subtype.ext
  funext i
  fin_cases i <;> assumption

private lemma sum_within_eq_cycles (B : Boundary G) :
    ∑ v : V, within G v 3 = Fintype.card (Cyclic G 7) := by
  classical
  let T := (univ : Finset V).sigma fun v => orientedEdges G (layer G v 3)
  have he : (univ : Finset (Cyclic G 7)).card = T.card := by
    apply card_bij (fun c _ => ⟨c.1 0,c.1 3,c.1 4⟩)
    · intro c _
      obtain ⟨hp,hq⟩ := cycle7_arms G c
      exact mem_sigma.mpr ⟨mem_univ _, (mem_orientedEdges G).mpr
        ⟨(geod3_layers G B.tree hp).2.2,(geod3_layers G B.tree hq).2.2,c.2.2 3⟩⟩
    · intro c _ d _ he
      have h₀ : c.1 0 = d.1 0 := congrArg Sigma.fst he
      have h₃ : c.1 3 = d.1 3 := congrArg (fun r : Σ _v : V, V × V => r.2.1) he
      have h₄ : c.1 4 = d.1 4 := congrArg (fun r : Σ _v : V, V × V => r.2.2) he
      exact cycle7_from_data_unique G B h₀ h₃ h₄
    · rintro ⟨v,x,y⟩ hv
      obtain ⟨hx,hy,hxy⟩ := (mem_orientedEdges G).mp (mem_sigma.mp hv).2
      obtain ⟨⟨a,b⟩,hp⟩ := geod3_exists G hx
      obtain ⟨⟨e,d⟩,hq⟩ := geod3_exists G hy
      obtain ⟨h₀,h₁,h₂,_,_⟩ := (mem_geod3 G).mp hp
      obtain ⟨h₆,h₅,h₄,_,_⟩ := (mem_geod3 G).mp hq
      exact ⟨makeSeven G B.tree v a b x y d e h₀ h₁ h₂ hxy h₄.symm h₅.symm h₆.symm,
        mem_univ _, rfl⟩
  rw [card_univ, Finset.card_sigma] at he
  simp only [card_orientedEdges] at he
  exact he.symm

private def outsideNeighbors (c : Cyclic G 7) : Finset V :=
  ((G.neighborFinset (c.1 0)).erase (c.1 1)).erase (c.1 6)

private lemma mem_outsideNeighbors {c : Cyclic G 7} {u : V} :
    u ∈ outsideNeighbors G c ↔ G.Adj u (c.1 0) ∧ u ≠ c.1 1 ∧ u ≠ c.1 6 := by
  simp [outsideNeighbors, G.adj_comm, and_assoc, and_comm]

private lemma card_outsideNeighbors (B : Boundary G) (c : Cyclic G 7) :
    (outsideNeighbors G c).card = 5 := by
  have h₁ : c.1 1 ∈ G.neighborFinset (c.1 0) := by simpa using c.2.2 0
  have h₆ : c.1 6 ∈ (G.neighborFinset (c.1 0)).erase (c.1 1) :=
    mem_erase.mpr ⟨cycle_ne G c (by decide),by
      have h : G.Adj (c.1 0) (c.1 6) := (c.2.2 6).symm
      simpa using h⟩
  rw [outsideNeighbors, card_erase_of_mem h₆, card_erase_of_mem h₁, card_neighborFinset_eq_degree,
    B.regular]

private lemma outside_first_opposite (B : Boundary G) {c : Cyclic G 7} {u : V}
    (hu : u ∈ outsideNeighbors G c) :
    c.1 3 ∈ layer G u 3 ∨ c.1 3 ∈ layer G u 4 := by
  have hp := (cycle7_arms G c).1
  have hx := (geod3_layers G B.tree hp).2.2
  have hv : c.1 0 ∈ layer G (c.1 3) 3 :=
    (geod3_layers G B.tree (geod3_rev G hp)).2.2
  obtain ⟨hua,hu₁,_⟩ := (mem_outsideNeighbors G).mp hu
  obtain ⟨j,hj,hj₁,hj₂⟩ := adj_layer_bounds G hv hua.symm
  have he : j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases he with rfl | rfl | rfl
  · obtain ⟨w,hw⟩ := parent G hj
    obtain ⟨hw,huw⟩ := (mem_nbr G).mp hw
    have h : (u,w) ∈ geod3 G (c.1 0) (c.1 3) := (mem_geod3 G).mpr
      ⟨hua.symm,huw,edist_eq_one_iff_adj.mp ((mem_layer G).mp hw) |>.symm,
        layer_ne G (by decide : 3 ≠ 1) hv hw,
        layer_ne G (by decide : 2 ≠ 0) hj ((mem_layer G).mpr edist_self)⟩
    exact (hu₁ (congrArg Prod.fst (geod3_unique_on_seven G B c 0 h hp))).elim
  · exact Or.inl ((mem_layer G).mpr (G.edist_comm.trans ((mem_layer G).mp hj)))
  · exact Or.inr ((mem_layer G).mpr (G.edist_comm.trans ((mem_layer G).mp hj)))

private lemma outside_flip {c : Cyclic G 7} {u : V} (hu : u ∈ outsideNeighbors G c) :
    u ∈ outsideNeighbors G (cycleFlip G c) := by
  obtain ⟨h,h₁,h₆⟩ := (mem_outsideNeighbors G).mp hu
  exact (mem_outsideNeighbors G).mpr ⟨h,h₆,h₁⟩

private lemma outside_second_opposite (B : Boundary G) {c : Cyclic G 7} {u : V}
    (hu : u ∈ outsideNeighbors G c) :
    c.1 4 ∈ layer G u 3 ∨ c.1 4 ∈ layer G u 4 :=
  outside_first_opposite G B (outside_flip G hu)

-- If both opposite endpoints are close, the root lies on three seven-cycles.
private lemma outside_not_both_near (B : Boundary G) {c : Cyclic G 7} {u : V}
    (hu : u ∈ outsideNeighbors G c) (hx : c.1 3 ∈ layer G u 3) (hy : c.1 4 ∈ layer G u 3) :
    False := by
  obtain ⟨⟨a,b⟩,hp⟩ := geod3_exists G hx
  obtain ⟨⟨d,e⟩,hq⟩ := geod3_exists G hy
  obtain ⟨hua,hab,hbx,_,_⟩ := (mem_geod3 G).mp hp
  obtain ⟨hud,hde,hey,_,_⟩ := (mem_geod3 G).mp hq
  have huv := ((mem_outsideNeighbors G).mp hu).1
  let p := makeSeven G B.tree (c.1 0) (c.1 1) (c.1 2) (c.1 3) b a u
    (c.2.2 0) (c.2.2 1) (c.2.2 2) hbx.symm hab.symm hua.symm huv
  let q := makeSeven G B.tree (c.1 0) (c.1 6) (c.1 5) (c.1 4) e d u
    (c.2.2 6).symm (c.2.2 5).symm (c.2.2 4).symm hey.symm hde.symm hud.symm huv
  let S := orientedEdges G (layer G (c.1 0) 3)
  have hcx := (geod3_layers G B.tree (cycle7_arms G c).1).2.2
  have hcy := (geod3_layers G B.tree (cycle7_arms G c).2).2.2
  have hb : b ∈ layer G (c.1 0) 3 := (geod3_layers G B.tree (cycle7_arms G p).2).2.2
  have he : e ∈ layer G (c.1 0) 3 := (geod3_layers G B.tree (cycle7_arms G q).2).2.2
  have hxy : c.1 3 ≠ c.1 4 := (c.2.2 3).ne
  have hbx' : b ≠ c.1 3 := hbx.ne
  have hey' : e ≠ c.1 4 := hey.ne
  have hby : b ≠ c.1 4 := layer_ne G (by decide : 2 ≠ 3) (geod3_layers G B.tree hp).2.1 hy
  have hex : e ≠ c.1 3 := layer_ne G (by decide : 2 ≠ 3) (geod3_layers G B.tree hq).2.1 hx
  let E : Finset (V × V) :=
    {(c.1 3,c.1 4),(c.1 4,c.1 3),(c.1 3,b),(b,c.1 3),(c.1 4,e),(e,c.1 4)}
  have hsub : E ⊆ S := by
    intro w hw
    simp only [E, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals apply (mem_orientedEdges G).mpr
    all_goals first
      | exact ⟨hcx,hcy,c.2.2 3⟩
      | exact ⟨hcy,hcx,(c.2.2 3).symm⟩
      | exact ⟨hcx,hb,hbx.symm⟩
      | exact ⟨hb,hcx,hbx⟩
      | exact ⟨hcy,he,hey.symm⟩
      | exact ⟨he,hcy,hey⟩
  have hcard : E.card = 6 := by
    simp [E, Finset.card_insert_of_notMem, hxy, hxy.symm, hbx', hbx'.symm,
      hey', hey'.symm, hby, hby.symm, hex.symm]
  have hle := card_le_card hsub
  rw [hcard, card_orientedEdges] at hle
  have hh := Boundary.third_le_four G B (c.1 0)
  change 6 ≤ within G (c.1 0) 3 at hle
  omega

private abbrev MarkedSeven := Σ _c : Cyclic G 7, V

private def markedSeven : Finset (MarkedSeven G) :=
  (univ : Finset (Cyclic G 7)).sigma (outsideNeighbors G)

private def nearSeven : Finset (MarkedSeven G) :=
  (markedSeven G).filter fun r => r.1.1 3 ∈ layer G r.2 3

private def nearSevenOther : Finset (MarkedSeven G) :=
  (markedSeven G).filter fun r => r.1.1 4 ∈ layer G r.2 3

private def farSeven : Finset (MarkedSeven G) :=
  (markedSeven G).filter fun r => r.1.1 3 ∈ layer G r.2 4 ∧ r.1.1 4 ∈ layer G r.2 4

private lemma mem_markedSeven {c : Cyclic G 7} {u : V} :
    (⟨c,u⟩ : MarkedSeven G) ∈ markedSeven G ↔ u ∈ outsideNeighbors G c := by
  simp [markedSeven]

private lemma card_split_markedSeven (B : Boundary G) :
    (farSeven G).card + 2 * (nearSeven G).card = 5 * Fintype.card (Cyclic G 7) := by
  have hd : Disjoint (nearSeven G) (nearSevenOther G) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨c,u⟩ h₁ h₂
    obtain ⟨hm,hx⟩ := mem_filter.mp h₁
    obtain ⟨_,hy⟩ := mem_filter.mp h₂
    exact outside_not_both_near G B ((mem_markedSeven G).mp hm) hx hy
  have he : Disjoint (farSeven G) (nearSeven G ∪ nearSevenOther G) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨c,u⟩ h₁ h₂
    obtain ⟨_,hx,hy⟩ := mem_filter.mp h₁
    rcases mem_union.mp h₂ with h | h
    · exact layer_ne G (by decide : 3 ≠ 4) (mem_filter.mp h).2 hx rfl
    · exact layer_ne G (by decide : 3 ≠ 4) (mem_filter.mp h).2 hy rfl
  have hcover : farSeven G ∪ (nearSeven G ∪ nearSevenOther G) = markedSeven G := by
    ext r
    obtain ⟨c,u⟩ := r
    simp only [mem_union, nearSeven, nearSevenOther, farSeven, mem_filter]
    constructor
    · tauto
    · intro hr
      have hu := (mem_markedSeven G).mp hr
      rcases outside_first_opposite G B hu with hx | hx
      · exact Or.inr (Or.inl ⟨hr,hx⟩)
      rcases outside_second_opposite G B hu with hy | hy
      · exact Or.inr (Or.inr ⟨hr,hy⟩)
      · exact Or.inl ⟨hr,hx,hy⟩
  have hf : (nearSevenOther G).card = (nearSeven G).card := by
    apply card_bij (fun r _ => ⟨cycleFlip G r.1,r.2⟩)
    · rintro ⟨c,u⟩ hr
      obtain ⟨hm,hy⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨(mem_markedSeven G).mpr (outside_flip G ((mem_markedSeven G).mp hm)),hy⟩
    · rintro ⟨c,u⟩ _ ⟨d,v⟩ _ hh
      have he' : cycleFlip G c = cycleFlip G d := congrArg Sigma.fst hh
      have hu : u = v := congrArg (fun r : MarkedSeven G => r.2) hh
      have hc : c = d := by simpa only [cycleFlip_twice G] using congrArg (cycleFlip G) he'
      cases hc
      cases hu
      rfl
    · rintro ⟨c,u⟩ hr
      obtain ⟨hm,hx⟩ := mem_filter.mp hr
      exact ⟨⟨cycleFlip G c,u⟩,mem_filter.mpr ⟨(mem_markedSeven G).mpr
        (outside_flip G ((mem_markedSeven G).mp hm)),hx⟩,
        congrArg (fun d : Cyclic G 7 => (⟨d,u⟩ : MarkedSeven G)) (cycleFlip_twice G c)⟩
  have htotal : (markedSeven G).card = 5 * Fintype.card (Cyclic G 7) := by
    simp [markedSeven, Finset.card_sigma, card_outsideNeighbors G B, Nat.mul_comm]
  rw [← hcover, card_union_of_disjoint he, card_union_of_disjoint hd, hf] at htotal
  omega

private lemma direction_iff_geod3 (tree : ShortLayers G) {u v x : V}
    (hx : x ∈ layer G u 4) (huv : G.Adj u v) :
    v ∈ directions G u 4 x ↔ (geod3 G v x).Nonempty := by
  rw [directions_image G tree, ← card_pos, ← geod4_prefix_fiber G tree hx huv, card_pos]
  constructor
  · intro hv
    obtain ⟨p,hp,he⟩ := mem_image.mp hv
    exact ⟨p,mem_filter.mpr ⟨hp,he⟩⟩
  · rintro ⟨p,hp⟩
    exact mem_image.mpr ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

private lemma not_first_of_geod3 (tree : ShortLayers G) {u v a b x : V}
    (h : (a,b) ∈ geod3 G v x) {k : ℕ} (hk : k ≠ 2) (hx : x ∈ layer G u k) : u ≠ a := by
  have ha := (geod3_layers G tree (geod3_rev G h)).2.1
  have hu : u ∈ layer G x k := (mem_layer G).mpr (G.edist_comm.trans ((mem_layer G).mp hx))
  exact layer_ne G hk hu ha

private abbrev SigmaIncidence := Σ _u : V, Σ _xy : V × V, V

private def sigmaIncidences : Finset (SigmaIncidence (V := V)) :=
  (univ : Finset V).sigma fun u => (orientedEdges G (outer G u 4)).sigma
    fun xy => directions G u 4 xy.1 ∩ directions G u 4 xy.2

private lemma card_sigmaIncidences (B : Boundary G) :
    (sigmaIncidences G).card = (farSeven G).card := by
  symm
  apply card_bij (fun r _ => ⟨r.2,(r.1.1 3,r.1.1 4),r.1.1 0⟩)
  · rintro ⟨c,u⟩ hr
    obtain ⟨hm,hx,hy⟩ := mem_filter.mp hr
    have hv := ((mem_outsideNeighbors G).mp ((mem_markedSeven G).mp hm)).1
    obtain ⟨hp,hq⟩ := cycle7_arms G c
    refine mem_sigma.mpr ⟨mem_univ _,mem_sigma.mpr ⟨?_,mem_inter.mpr ⟨?_,?_⟩⟩⟩
    · exact (mem_orientedEdges G).mpr ⟨layer_outer G hx,layer_outer G hy,c.2.2 3⟩
    · exact (direction_iff_geod3 G B.tree hx hv).mpr ⟨_,hp⟩
    · exact (direction_iff_geod3 G B.tree hy hv).mpr ⟨_,hq⟩
  · rintro ⟨c,u⟩ _ ⟨d,v⟩ _ he
    have hu : u = v := congrArg Sigma.fst he
    have h₀ : c.1 0 = d.1 0 := congrArg (fun r : SigmaIncidence (V := V) => r.2.2) he
    have h₃ : c.1 3 = d.1 3 := congrArg (fun r : SigmaIncidence (V := V) => r.2.1.1) he
    have h₄ : c.1 4 = d.1 4 := congrArg (fun r : SigmaIncidence (V := V) => r.2.1.2) he
    cases hu
    cases cycle7_from_data_unique G B h₀ h₃ h₄
    rfl
  · rintro ⟨u,⟨x,y⟩,v⟩ hr
    obtain ⟨_,hrest⟩ := mem_sigma.mp hr
    obtain ⟨hxy,hv⟩ := mem_sigma.mp hrest
    obtain ⟨hx,hy,hxy⟩ := (mem_orientedEdges G).mp hxy
    obtain ⟨hvx,hvy⟩ := mem_inter.mp hv
    have hx₄ := directions_four_nonempty G hx ⟨v,hvx⟩
    have hy₄ := directions_four_nonempty G hy ⟨v,hvy⟩
    have hvl := ((directions_four G).mp hvx).choose_spec.choose_spec.1
    have huv := edist_eq_one_iff_adj.mp ((mem_layer G).mp hvl)
    obtain ⟨⟨a,b⟩,hp⟩ := (direction_iff_geod3 G B.tree hx₄ huv).mp hvx
    obtain ⟨⟨e,d⟩,hq⟩ := (direction_iff_geod3 G B.tree hy₄ huv).mp hvy
    obtain ⟨h₀,h₁,h₂,_,_⟩ := (mem_geod3 G).mp hp
    obtain ⟨h₆,h₅,h₄,_,_⟩ := (mem_geod3 G).mp hq
    let c := makeSeven G B.tree v a b x y d e h₀ h₁ h₂ hxy h₄.symm h₅.symm h₆.symm
    have hm : u ∈ outsideNeighbors G c :=
      (mem_outsideNeighbors G).mpr ⟨huv,not_first_of_geod3 G B.tree hp (by decide) hx₄,
        not_first_of_geod3 G B.tree hq (by decide) hy₄⟩
    exact ⟨⟨c,u⟩,mem_filter.mpr ⟨(mem_markedSeven G).mpr hm,hx₄,hy₄⟩,rfl⟩

private lemma global_sigma (B : Boundary G) :
    (∑ u : V, sigmaTotal G u) + 2 * (nearSeven G).card =
      5 * Fintype.card (Cyclic G 7) := by
  have h := card_split_markedSeven G B
  rw [← card_sigmaIncidences G B] at h
  simpa only [sigmaIncidences, Finset.card_sigma, sigmaTotal] using h

/-! ### A short antipodal path in an eight-cycle -/

private lemma geod4_tail (tree : ShortLayers G) {u a b c x : V}
    (hp : (a,b,c) ∈ geod4 G u x) (hx : x ∈ layer G u 3 ∨ x ∈ layer G u 4) :
    (b,c) ∈ geod3 G a x := by
  have hh := (mem_geod4 G).mp hp
  obtain ⟨_,hab,hbc,_,hac⟩ := (mem_geod3 G).mp hh.2.2
  have hb := (geod4_layers G tree hp).2.1
  refine (mem_geod3 G).mpr ⟨hab,hbc,hh.2.1,hac,?_⟩
  rcases hx with hx | hx
  · exact layer_ne G (by decide : 2 ≠ 3) hb hx
  · exact layer_ne G (by decide : 2 ≠ 4) hb hx

private lemma geod3_prepend_near (tree : ShortLayers G) {v u a b x : V}
    (hvu : G.Adj v u) (hx : x ∈ layer G v 3) (hp : (a,b) ∈ geod3 G u x) :
    (u,a,b) ∈ geod4 G v x := by
  have hva := not_first_of_geod3 G tree hp (by decide : 3 ≠ 2) hx
  obtain ⟨hua,hab,hbx,hub,_⟩ := (mem_geod3 G).mp hp
  have h := (mem_geod3 G).mpr ⟨hvu,hua,hab,hva,hub⟩
  exact (mem_geod4 G).mpr ⟨(geod3_layers G tree h).2.2,hbx,h⟩

private noncomputable def chooseGeod3 {u x : V} (hx : x ∈ layer G u 3) : V × V :=
  (geod3_exists G hx).choose

private lemma chooseGeod3_mem {u x : V} (hx : x ∈ layer G u 3) :
    chooseGeod3 G hx ∈ geod3 G u x := (geod3_exists G hx).choose_spec

private def nearEightCycle (B : Boundary G) (d : Cyclic G 8) (hd : d ∈ nearEight G) :
    Cyclic G 7 := by
  let p := chooseGeod3 G ((mem_nearEight G).mp hd)
  have hp : p ∈ geod3 G (d.1 0) (d.1 4) := chooseGeod3_mem G _
  have hp' : (p.1,p.2) ∈ geod3 G (d.1 0) (d.1 4) := hp
  obtain ⟨h₀,h₁,h₂,_,_⟩ := (mem_geod3 G).mp hp'
  exact makeSeven G B.tree (d.1 0) p.1 p.2 (d.1 4) (d.1 5) (d.1 6) (d.1 7)
    h₀ h₁ h₂ (d.2.2 4) (d.2.2 5) (d.2.2 6) (d.2.2 7)

private lemma nearEight_mark (B : Boundary G) {d : Cyclic G 8} (hd : d ∈ nearEight G) :
    (⟨nearEightCycle G B d hd,d.1 1⟩ : MarkedSeven G) ∈ nearSeven G := by
  have hx := (mem_nearEight G).mp hd
  have hp := (cycle8_arms G B.tree d).1
  have ht := geod4_tail G B.tree hp (Or.inl hx)
  have hux := (geod3_layers G B.tree ht).2.2
  let p := chooseGeod3 G hx
  have h : (p.1,p.2) ∈ geod3 G (d.1 0) (d.1 4) := chooseGeod3_mem G hx
  have h₁ := not_first_of_geod3 G B.tree h (by decide : 3 ≠ 2) hux
  have h₇ := cycle_ne G d (by decide : (1 : ZMod 8) ≠ 7)
  have hm : d.1 1 ∈ outsideNeighbors G (nearEightCycle G B d hd) :=
    (mem_outsideNeighbors G).mpr ⟨(d.2.2 0).symm,h₁,h₇⟩
  exact mem_filter.mpr ⟨(mem_markedSeven G).mpr hm,hux⟩

private lemma card_nearSeven_eq_nearEight (B : Boundary G) :
    (nearSeven G).card = (nearEight G).card := by
  symm
  apply card_bij (fun d hd => ⟨nearEightCycle G B d hd,d.1 1⟩)
  · intro d hd
    exact nearEight_mark G B hd
  · intro d hd e he h
    have h₀ : d.1 0 = e.1 0 := congrArg (fun r : MarkedSeven G => r.1.1 0) h
    have h₁ : d.1 1 = e.1 1 := congrArg (fun r : MarkedSeven G => r.2) h
    have h₄ : d.1 4 = e.1 4 := congrArg (fun r : MarkedSeven G => r.1.1 3) h
    have h₅ : d.1 5 = e.1 5 := congrArg (fun r : MarkedSeven G => r.1.1 4) h
    have h₆ : d.1 6 = e.1 6 := congrArg (fun r : MarkedSeven G => r.1.1 5) h
    have h₇ : d.1 7 = e.1 7 := congrArg (fun r : MarkedSeven G => r.1.1 6) h
    have hp := geod3_rev G (geod4_tail G B.tree (cycle8_arms G B.tree d).1
      (Or.inl ((mem_nearEight G).mp hd)))
    have hq := geod3_rev G (geod4_tail G B.tree (cycle8_arms G B.tree e).1
      (Or.inl ((mem_nearEight G).mp he)))
    rw [← h₄,← h₁] at hq
    have hnear := geod3_unique_on_seven G B (nearEightCycle G B d hd) 3 hp hq
    have h₂ := congrArg Prod.snd hnear
    have h₃ := congrArg Prod.fst hnear
    apply Subtype.ext
    funext i
    fin_cases i <;> assumption
  · rintro ⟨c,u⟩ hc
    obtain ⟨hm,hux⟩ := mem_filter.mp hc
    obtain ⟨huv,_,hu₆⟩ := (mem_outsideNeighbors G).mp ((mem_markedSeven G).mp hm)
    obtain ⟨hp,hq⟩ := cycle7_arms G c
    have hx := (geod3_layers G B.tree hp).2.2
    obtain ⟨⟨a,b⟩,ht⟩ := geod3_exists G hux
    have hfirst := geod3_prepend_near G B.tree huv.symm hx ht
    have hlast : (c.1 6,c.1 5,c.1 4) ∈ geod4 G (c.1 0) (c.1 3) :=
      (mem_geod4 G).mpr ⟨(geod3_layers G B.tree hq).2.2,(c.2.2 3).symm,hq⟩
    have hsep : b ≠ c.1 4 := by
      intro hb
      have h' := ((mem_geod4 G).mp hfirst).2.2
      rw [hb] at h'
      exact hu₆ (congrArg Prod.fst (geod3_unique_on_seven G B c 0 h' hq))
    let d := joinEight G B.tree hfirst hlast (Or.inl hx) hu₆ hsep
    have hd : d ∈ nearEight G := (mem_nearEight G).mpr hx
    have he : nearEightCycle G B d hd = c :=
      cycle7_from_data_unique G B rfl rfl rfl
    exact ⟨d,hd,congrArg (fun k => (⟨k,u⟩ : MarkedSeven G)) he⟩

/-! ### Divisibility and the contradiction -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma cycleShift_comp {n : ℕ} (c : Cyclic G n) (s t : ZMod n) :
    cycleShift G (cycleShift G c s) t = cycleShift G c (s+t) := by
  apply Subtype.ext
  funext i
  simp [cycleShift, add_assoc]

private def rotations (c : Cyclic G 8) : Finset (Cyclic G 8) :=
  open Classical in univ.image (cycleShift G c)

omit [Fintype V] [DecidableRel G.Adj] in
private lemma rotations_card (c : Cyclic G 8) : (rotations G c).card = 8 := by
  classical
  have h : Function.Injective (cycleShift G c) := by
    intro i j he
    have hh : c.1 (i+0) = c.1 (j+0) := congrArg (fun d : Cyclic G 8 => d.1 0) he
    simpa only [add_zero] using c.2.1 hh
  rw [rotations, card_image_of_injective _ h, card_univ, ZMod.card]

omit [Fintype V] [DecidableRel G.Adj] in
private lemma rotations_self (c : Cyclic G 8) : c ∈ rotations G c := by
  classical
  refine mem_image.mpr ⟨0,mem_univ _,?_⟩
  apply Subtype.ext
  funext i
  simp [cycleShift]

omit [Fintype V] [DecidableRel G.Adj] in
private lemma rotations_eq_of_mem {c d : Cyclic G 8} (hd : d ∈ rotations G c) :
    rotations G d = rotations G c := by
  classical
  obtain ⟨s,_,rfl⟩ := mem_image.mp hd
  apply le_antisymm
  · intro e he
    obtain ⟨t,_,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨s+t,mem_univ _,(cycleShift_comp G c s t).symm⟩
  · intro e he
    obtain ⟨t,_,rfl⟩ := mem_image.mp he
    refine mem_image.mpr ⟨t-s,mem_univ _,?_⟩
    rw [cycleShift_comp G c s (t-s), show s+(t-s)=t by abel]

omit [DecidableRel G.Adj] in
private lemma eight_dvd_cycle8 : 8 ∣ Fintype.card (Cyclic G 8) := by
  classical
  let A := (univ : Finset (Cyclic G 8)).image (rotations G)
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Cyclic G 8))) (t := A)
    (f := rotations G) (fun c _ => mem_image_of_mem _ (mem_univ c))
  have hf (S : Finset (Cyclic G 8)) (hS : S ∈ A) :
      ((univ : Finset (Cyclic G 8)).filter (fun c => rotations G c = S)).card = 8 := by
    obtain ⟨c,_,rfl⟩ := mem_image.mp hS
    have hset : (univ.filter fun d => rotations G d = rotations G c) = rotations G c := by
      ext d
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hd
        rw [← hd]
        exact rotations_self G d
      · exact rotations_eq_of_mem G
    rw [hset, rotations_card G c]
  rw [card_univ, sum_congr rfl hf] at h
  exact ⟨A.card,by simpa [Nat.mul_comm] using h⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma even_cycle7 : Even (Fintype.card (Cyclic G 7)) := by
  rw [← card_univ]
  apply even_card_of_involution (univ : Finset (Cyclic G 7)) (cycleFlip G)
  · simp
  · exact cycleFlip_twice G
  · intro c _ he
    exact cycle_ne G c (by decide : (1 : ZMod 7) ≠ 6)
      (congrArg (fun d : Cyclic G 7 => d.1 1) he)

omit [DecidableRel G.Adj] in
-- Swap the antipodes and reverse the orientation to get four markings.
private lemma four_dvd_nearEight : 4 ∣ (nearEight G).card := by
  classical
  let i := Fintype.equivFin V
  let L := (nearEight G).filter fun c => i (c.1 0) < i (c.1 4)
  let R := (nearEight G).filter fun c => i (c.1 4) < i (c.1 0)
  have hd : Disjoint L R :=
    Finset.disjoint_left.mpr fun _ hl hr => lt_asymm (mem_filter.mp hl).2 (mem_filter.mp hr).2
  have hu : L ∪ R = nearEight G := by
    apply le_antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro c hc
    rcases lt_or_gt_of_ne (i.injective.ne (cycle_ne G c (by decide : (0 : ZMod 8) ≠ 4))) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hc,h⟩)
  have hs (c : Cyclic G 8) : cycleShift G (cycleShift G c 4) 4 = c := by
    rw [cycleShift_comp G, show (4 : ZMod 8)+4 = 0 by decide]
    apply Subtype.ext
    funext j
    simp [cycleShift]
  have hnear {c : Cyclic G 8} (hc : c ∈ nearEight G) : cycleShift G c 4 ∈ nearEight G :=
    (mem_nearEight G).mpr ((mem_layer G).mpr (G.edist_comm.trans ((mem_layer G).mp ((mem_nearEight G).mp hc))))
  have he : L.card = R.card := by
    apply card_bij (fun c _ => cycleShift G c 4)
    · intro c hc
      obtain ⟨h,hlt⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨hnear h,hlt⟩
    · intro c _ d _ h
      simpa only [hs] using congrArg (fun k => cycleShift G k 4) h
    · intro c hc
      obtain ⟨h,hlt⟩ := mem_filter.mp hc
      exact ⟨cycleShift G c 4,mem_filter.mpr ⟨hnear h,hlt⟩,hs c⟩
  have hL : Even L.card := by
    apply even_card_of_involution L (cycleFlip G)
    · intro c hc
      have hn := (mem_nearEight G (c := c)).mp (mem_filter.mp hc).1
      exact mem_filter.mpr ⟨(mem_nearEight G).mpr hn,(mem_filter.mp hc).2⟩
    · exact cycleFlip_twice G
    · intro c _ hc
      exact cycle_ne G c (by decide : (1 : ZMod 8) ≠ 7)
        (congrArg (fun d : Cyclic G 8 => d.1 1) hc)
  obtain ⟨k,hk⟩ := hL
  refine ⟨k,?_⟩
  rw [← hu, card_union_of_disjoint hd, ← he, hk]
  omega

private lemma exclude_2534 (B : Boundary G) : False := by
  have hN := card_vertices_seven G B.regular B.edges
  have he := sum_congr (s₁ := (univ : Finset V)) rfl (fun u _ => local_pair_balance G B u)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, hN] at he
  rw [sum_repeatTotal G B, sum_merge G B, sum_within_eq_cycles G B] at he
  have hp := global_ordered_pairs G B
  have hs := global_sigma G B
  rw [card_nearSeven_eq_nearEight G B] at hs
  have hmain : 2 * Fintype.card (Cyclic G 8) + 152 * (sixVertices G).card +
      24 * Fintype.card (Cyclic G 7) = 8050 * 724 + 4 * (nearEight G).card := by omega
  obtain ⟨a,ha⟩ := eight_dvd_cycle8 G
  obtain ⟨b,hb⟩ := sixVertices_even G B
  obtain ⟨c,hc⟩ := even_cycle7 G
  obtain ⟨d,hd⟩ := four_dvd_nearEight G
  rw [ha,hb,hc,hd] at hmain
  omega

/-- A finite 7-regular graph with 2534 edges has two edges at distance at least four. -/
theorem far_edges_of_regular_2534 (hm : G.edgeFinset.card = 2534)
    (reg : ∀ x, G.degree x = 7) : HasFarEdges G 4 := by
  by_contra hf
  exact exclude_2534 G ⟨reg,hf,hm⟩

/-- Erdős problem 934 at distance four and maximum degree seven. -/
theorem h_four_seven_le : h 4 7 ≤ 2528 := by
  classical
  unfold h
  apply Nat.sInf_le
  intro n J hd hm
  by_contra hf
  have hdeg (v : Fin n) : J.degree v ≤ 7 := by
    simpa only [SimpleGraph.ncard_neighborSet] using hd v
  rw [← coe_edgeFinset, Set.ncard_coe_finset] at hm
  obtain ⟨he, hreg⟩ := large_regular_seven J hdeg hf hm
  let K := J.induce J.support
  have hK : K.edgeFinset.card = 2534 := (card_edgeFinset_induce_support (G := J)).trans he
  have hKr (v : J.support) : K.degree v = 7 := by
    change (J.induce J.support).degree v = 7
    rw [degree_induce_support]
    obtain ⟨w,hw⟩ := J.mem_support.mp v.property
    exact hreg v (adj_active J hw)
  exact far_induce_support J hf (far_edges_of_regular_2534 K hK hKr)

#print axioms far_edges_of_regular_2534
#print axioms h_four_seven_le

end
end Erdos934
