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


/-- At distance three the odd-degree improvement subtracts one full degree. -/
theorem h_three_le_odd {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    h 3 d ≤ 1 + d + d*(d-1) + 3*d*(d-1)^2/2 - d := by
  let q := d-1
  have hq : (q : ℚ) = (d : ℚ)-1 := by
    dsimp [q]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have heven : 2 ∣ q := by
    obtain ⟨k,hk⟩ := hodd
    exact ⟨k, by dsimp [q]; omega⟩
  have he₁ : 2 ∣ 3*q^2 := by
    obtain ⟨k,hk⟩ := heven
    exact ⟨3 * (2 * k^2), by rw [hk]; ring⟩
  have he₂ : 2 ∣ 3*d*q^2 := by
    rw [show 3*d*q^2 = d*(3*q^2) by ring]
    exact dvd_mul_of_dvd_right he₁ d
  let n := 1 + q + 3*q^2/2
  have hd' : (3 : ℚ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℚ) < d := by linarith
  have hn : (n : ℚ) = 1 + ((d : ℚ)-1) + 3*((d : ℚ)-1)^2/2 := by
    dsimp [n]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_div he₁ (by norm_num)]
    push_cast
    rw [hq]
  have hB : ccjkBound 3 d = (n : ℚ)*d := by
    rw [ccjkBound, hn]
    norm_num [Finset.sum_range_succ]
    ring
  have hlt : oddBound 3 d / d < (n : ℚ) := by
    apply (div_lt_iff₀ hdpos).mpr
    unfold oddBound
    rw [hB]
    apply sub_lt_self
    have hqpos : (0 : ℚ) < (d : ℚ)-1 := by linarith
    positivity
  have hfloor : ⌊oddBound 3 d / d⌋₊ < n := by
    by_cases hh : 0 ≤ oddBound 3 d / d
    · exact_mod_cast (Nat.floor_le hh).trans_lt hlt
    · rw [Nat.floor_of_nonpos (le_of_not_ge hh)]
      dsimp [n]
      omega
  have hmul := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hfloor)
  rw [Nat.mul_succ] at hmul
  have hM : d*n = d + d*q + 3*d*q^2/2 := by
    have hcast : (d : ℚ)*(n : ℚ) = (d : ℚ) + d*(q : ℚ) + ((3*d*q^2/2 : ℕ) : ℚ) := by
      rw [hn, Nat.cast_div he₂ (by norm_num)]
      push_cast
      simp only [hq]
      ring
    exact_mod_cast hcast
  rw [hM] at hmul
  have hh := h_le_odd (t := 3) (by omega) hd hodd
  change h 3 d ≤ 1 + d + d*q + 3*d*q^2/2 - d
  omega

end
end Erdos934

namespace Erdos934

open Finset SimpleGraph
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## The equality case at distance four and degree five -/

private def active : Finset V := univ.filter (fun x => 0 < G.degree x)

omit [DecidableEq V] in
private lemma mem_active {x : V} : x ∈ active G ↔ 0 < G.degree x := by
  simp [active]

omit [DecidableEq V] in
private lemma adj_active {x y : V} (h : G.Adj x y) : x ∈ active G := by
  apply (mem_active G).mpr
  exact card_pos.mpr ⟨y, by simpa using h⟩

omit [DecidableEq V] in
private lemma card_active_five (reg : ∀ x ∈ active G, G.degree x = 5) :
    5 * (active G).card = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc
    _ = ∑ _x ∈ active G, 5 := by simp [Nat.mul_comm]
    _ = ∑ x ∈ active G, G.degree x := sum_congr rfl (fun x hx => (reg x hx).symm)
    _ = _ := sum_subset (subset_univ _) (by simp [active])

private lemma large_regular_five (hd : ∀ x, G.degree x ≤ 5)
    (hf : ¬ HasFarEdges G 4) (hm : 566 ≤ G.edgeFinset.card) :
    G.edgeFinset.card = 570 ∧ ∀ x ∈ active G, G.degree x = 5 := by
  have hodd : Odd (5 : ℕ) := ⟨2, rfl⟩
  have hb : 0 ≤ oddWeight 5 := by norm_num [oddWeight]
  have hfull : ∃ u, G.degree u = 5 := by
    by_contra! hn
    have h := graph_ccjk G (t := 4) (d := 4) (by decide) (by decide)
      (fun x => Nat.lt_succ_iff.mp (lt_of_le_of_ne (hd x) (hn x))) hf
    norm_num [ccjkBound, Finset.sum_range_succ] at h
    omega
  obtain ⟨u, hu⟩ := hfull
  have bound (x : V) (hx : G.degree x = 5) :=
    max_root_bound G (u := x) (d := 5) (by decide) hb
      (fun v _ => odd_product hodd v) hx hd 3 hf
  have hclosed : ∀ x y, G.degree x = 5 → G.Adj x y → G.degree y = 5 := by
    by_contra! hn
    obtain ⟨x,y,hx,hxy,hy⟩ := hn
    have hh := (bound x hx).2 2 rfl
    have hD := D_one_ge G hxy (lt_of_le_of_ne (hd y) hy) hd
    have hm' : (566 : ℚ) ≤ G.edgeFinset.card := by exact_mod_cast hm
    norm_num [coefficient, oddWeight] at hh
    linarith
  have reg x (hx : x ∈ active G) :=
    full_support G (by decide : 3 ≤ 5) hu hf hclosed x ((mem_active G).mp hx)
  have hdiv := regular_dvd G hodd (fun x hx => reg x ((mem_active G).mpr hx))
  have h := (bound u hu).1
  norm_num [coefficient, oddWeight] at h
  have h573' : (G.edgeFinset.card : ℚ) < 573 := by linarith
  have h573 : G.edgeFinset.card < 573 := by exact_mod_cast h573'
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

private lemma short_budget_five {u : V} (hu : G.degree u = 5)
    (hd : ∀ x, G.degree x ≤ 5) (hf : ¬ HasFarEdges G 4)
    (hm : G.edgeFinset.card = 570) :
    725 * H G u 1 + 165 * H G u 2 + 25 * H G u 3 +
      369 * parentLoss G u 0 + 89 * parentLoss G u 1 + 19 * parentLoss G u 2 ≤ 35 := by
  have hodd : Odd (5 : ℕ) := ⟨2, rfl⟩
  have hb := outer_budget G (u := u) (t := 4) (d := 5) (by decide)
    (show 0 ≤ oddWeight 5 by norm_num [oddWeight]) (fun v _ => odd_product hodd v) hu hd hf
  norm_num [oddWeight] at hb
  have h₁ := W_loss_with_parents G u 0 5
  have h₂ := W_loss_with_parents G u 1 5
  have h₃ := W_loss_with_parents G u 2 5
  have d₁ := D_nonneg G u 1 5 hd
  have d₂ := D_nonneg G u 2 5 hd
  have d₃ := D_nonneg G u 3 5 hd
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

omit [DecidableEq V] in
private lemma no_layer_of_inactive {u : V} (hu : u ∉ active G) (i : ℕ) :
    layer G u (i+1) = ∅ := by
  induction i with
  | zero =>
    rw [layer_one]
    apply card_eq_zero.mp
    rw [card_neighborFinset_eq_degree]
    have hn := mt (mem_active G).mpr hu
    omega
  | succ i ih =>
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨y,hy⟩ := parent G hx
    rw [ih] at hy
    simp [nbr] at hy

private structure ShortLayers : Prop where
  unique : ∀ u i, i < 3 → ∀ x ∈ layer G u (i+1),
    (nbr G (layer G u i) x).card = 1
  independent : ∀ u i, 1 ≤ i → i ≤ 2 → within G u i = 0
  third : ∀ u, within G u 3 ≤ 2

private lemma shortLayers_five (hd : ∀ x, G.degree x ≤ 5)
    (reg : ∀ x ∈ active G, G.degree x = 5) (hf : ¬ HasFarEdges G 4)
    (hm : G.edgeFinset.card = 570) : ShortLayers G := by
  have localBudget u (hu : u ∈ active G) := short_budget_five G (reg u hu) hd hf hm
  have hH u i : 0 ≤ H G u i := by unfold H; positivity
  have hP u i := parentLoss_nonneg G u i
  constructor
  · intro u i hi x hx
    by_cases hu : u ∈ active G
    · have hpos := (parent G hx).card_pos
      by_contra hn
      have hp := parentLoss_ge_two G hx (by omega)
      have hb := localBudget u hu
      interval_cases i <;> linarith [hH u 1, hH u 2, hH u 3, hP u 0, hP u 1, hP u 2]
    · rw [no_layer_of_inactive G hu] at hx
      exact (notMem_empty _ hx).elim
  · intro u i hi hi'
    by_cases hu : u ∈ active G
    · have hb := localBudget u hu
      have hlt : (within G u i : ℚ) < 1 := by
        interval_cases i
        · rw [H_eq_within G u 1] at hb
          linarith [hH u 2, hH u 3, hP u 0, hP u 1, hP u 2]
        · rw [H_eq_within G u 2] at hb
          linarith [hH u 1, hH u 3, hP u 0, hP u 1, hP u 2]
      have : within G u i < 1 := by exact_mod_cast hlt
      omega
    · interval_cases i <;> simp [within, no_layer_of_inactive G hu]
  · intro u
    by_cases hu : u ∈ active G
    · have hb := localBudget u hu
      have hlt : (within G u 3 : ℚ) < 3 := by
        rw [H_eq_within G u 3] at hb
        linarith [hH u 1, hH u 2, hP u 0, hP u 1, hP u 2]
      have : within G u 3 < 3 := by exact_mod_cast hlt
      omega
    · simp [within, no_layer_of_inactive G hu 2]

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
private lemma step_layers (tree : ShortLayers G) {u a b c : V} {i : ℕ} (hi : i < 3)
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
private lemma four_steps (tree : ShortLayers G) {u a b c d : V}
    (h₀ : G.Adj u a) (h₁ : G.Adj a b) (h₂ : G.Adj b c) (h₃ : G.Adj c d)
    (hub : u ≠ b) (hac : a ≠ c) (hbd : b ≠ d) :
    c ∈ layer G u 3 ∧ (d ∈ layer G u 3 ∨ d ∈ layer G u 4) := by
  obtain ⟨_,hb,hc⟩ := three_steps G tree h₀ h₁ h₂ hub hac
  exact ⟨hc, step_layers G tree (by decide) hb hc h₂ h₃ hbd⟩

omit [DecidableEq V] in
private lemma egirth_ge_seven (tree : ShortLayers G) : (7 : ℕ∞) ≤ G.egirth := by
  apply le_egirth.mpr
  intro u w hw
  suffices 7 ≤ w.length by exact_mod_cast this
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
  have hcases : w.length = 3 ∨ w.length = 4 ∨ w.length = 5 ∨ w.length = 6 := by omega
  rcases hcases with h₃ | h₄ | h₅ | h₆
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
  · obtain ⟨_,h₂,h₃⟩ := three_steps G tree (adj 0 (by omega)) (adj 1 (by omega)) (adj 2 (by omega))
      (ne 0 2 (by omega) (by omega) (by decide)) (ne 1 3 (by omega) (by omega) (by decide))
    have hl : G.Adj (p 5) (p 0) := by simpa [h₆] using last
    have h₄ := (two_steps G tree hl.symm (adj 4 (by omega)).symm
      (ne 0 4 (by omega) (by omega) (by decide))).2
    exact ne 2 4 (by omega) (by omega) (by decide)
      (parent_ident G (tree.unique (p 0) 2 (by decide) (p 3) h₃) h₂ h₄
        (adj 2 (by omega)).symm (adj 3 (by omega)))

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

private lemma thirdEdges_eq (tree : ShortLayers G) {u x y : V}
    (hx : x ∈ layer G u 3) (hy : y ∈ layer G u 3) (hxy : G.Adj x y) :
    orientedEdges G (layer G u 3) = {(x,y), (y,x)} := by
  have hne : (x,y) ≠ (y,x) := fun h => hxy.ne (congrArg Prod.fst h)
  have hsub : ({(x,y), (y,x)} : Finset (V × V)) ⊆ orientedEdges G (layer G u 3) := by
    simp [insert_subset_iff, mem_orientedEdges, hx, hy, hxy, hxy.symm]
  apply (eq_of_subset_of_card_le hsub ?_).symm
  rw [card_orientedEdges, card_pair hne]
  exact tree.third u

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

private lemma directions_cover_four (hf : ¬ HasFarEdges G 4) {u x y : V}
    (hx : x ∈ outer G u 4) (hy : y ∈ outer G u 4) (hxy : G.Adj x y) :
    directions G u 4 x ∪ directions G u 4 y = layer G u 1 := by
  have hEq {z : V} (hz : z ∈ outer G u 4) : outerDirections G u 4 z = directions G u 4 z := by
    by_cases h : z ∈ layer G u 4
    · simp [outerDirections, h]
    · have he := not_nonempty_iff_eq_empty.mp (mt (directions_four_nonempty G hz) h)
      simp [outerDirections, h, he]
  apply Subset.antisymm
  · apply union_subset <;> intro v hv <;>
      exact ((directions_four G).mp hv).choose_spec.choose_spec.1
  · simpa only [hEq hx, hEq hy, ← layer_one] using outer_direction_cover G hf hx hy hxy

private def aCount (u x : V) : ℕ := (nbr G (layer G u 3) x).card

private def bCount (u x : V) : ℕ := (nbr G (layer G u 4) x).card

private lemma directions_card_four (tree : ShortLayers G) {u x : V}
    (hx : x ∈ outer G u 4) : (directions G u 4 x).card = aCount G u x := by
  classical
  let P := nbr G (layer G u 3) x
  have chain (c : V) (hc : c ∈ P) := three_chain G ((mem_nbr G).mp hc).1
  let first (c : V) (hc : c ∈ P) := (chain c hc).choose
  symm
  change P.card = _
  apply card_bij first
  · intro c hc
    obtain ⟨b,ha,hb,_,hab,hbc⟩ := (chain c hc).choose_spec
    exact (directions_four G).mpr ⟨b,c,ha,hb,((mem_nbr G).mp hc).1,hab,hbc,
      ((mem_nbr G).mp hc).2.symm⟩
  · intro c hc d hd he
    obtain ⟨hc,hxc⟩ := (mem_nbr G).mp hc
    obtain ⟨hd,hxd⟩ := (mem_nbr G).mp hd
    have hx4 := next_layer G hc hx hxc.symm
    obtain ⟨b,ha,hb,_,hab,hbc⟩ := (chain c ‹c ∈ P›).choose_spec
    obtain ⟨e,hf,he',_,hfe,hed⟩ := (chain d ‹d ∈ P›).choose_spec
    change (chain c ‹c ∈ P›).choose = (chain d ‹d ∈ P›).choose at he
    rw [← he] at hfe
    obtain ⟨_,hc',hx'⟩ := three_steps G tree hab hbc hxc.symm
      (layer_ne G (by decide) ha hc) (layer_ne G (by decide) hb hx4)
    obtain ⟨_,hd',_⟩ := three_steps G tree hfe hed hxd.symm
      (layer_ne G (by decide) ha hd) (layer_ne G (by decide) he' hx4)
    exact parent_ident G (tree.unique _ 2 (by decide) x hx') hc' hd' hxc hxd
  · intro a ha
    obtain ⟨b,c,ha,hb,hc,hab,hbc,hcx⟩ := (directions_four G).mp ha
    have hcP : c ∈ P := (mem_nbr G).mpr ⟨hc,hcx.symm⟩
    obtain ⟨d,ha',hd,_,ha'd,hdc⟩ := (chain c hcP).choose_spec
    have h := parent_ident G (tree.unique u 2 (by decide) c hc) hd hb hdc.symm hbc.symm
    subst d
    exact ⟨c,hcP,parent_ident G (tree.unique u 1 (by decide) b hb) ha' ha ha'd.symm hab.symm⟩

omit [DecidableEq V] in
private lemma layer_active {u x : V} {i : ℕ} (hx : x ∈ layer G u (i+1)) : x ∈ active G := by
  obtain ⟨y,hy⟩ := parent G hx
  exact adj_active G ((mem_nbr G).mp hy).2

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

private lemma active_outer_eq_four (tree : ShortLayers G)
    (reg : ∀ x ∈ active G, G.degree x = 5) (hf : ¬ HasFarEdges G 4) {u : V} (hu : u ∈ active G) :
    active G ∩ outer G u 4 = layer G u 4 := by
  ext x
  refine ⟨fun h => ?_, fun hx => mem_inter.mpr ⟨layer_active G hx, layer_outer G hx⟩⟩
  obtain ⟨ha,hx⟩ := mem_inter.mp h
  by_contra hn
  have hx5 : x ∈ outer G u 5 := by
    rw [outer_split G u 4] at hx
    exact (mem_union.mp hx).resolve_left hn
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.neighborFinset x).card by
    rw [card_neighborFinset_eq_degree, reg x ha]; decide)
  have hxy : G.Adj x y := by simpa using hy
  have hy4 : y ∈ outer G u 4 := by
    apply (mem_outer G).mpr
    by_contra! hlt
    have hb := ((mem_outer G).mp hx5).trans (dist_step G (u := u) hxy.symm)
    lift G.edist u y to ℕ using hlt.ne_top with i hi
    norm_cast at hb hlt
    omega
  have hzero := not_nonempty_iff_eq_empty.mp (mt (directions_four_nonempty G hx) hn)
  have hdir := directions_cover_four G hf hx hy4 hxy
  rw [hzero, empty_union] at hdir
  have he := congrArg card hdir
  rw [directions_card_four G tree hy4, layer_one, card_neighborFinset_eq_degree] at he
  have hd := outer_neighbor_card G hy4
  rw [reg y (adj_active G hxy.symm)] at hd
  rw [reg u hu] at he
  have hp := card_pos.mpr ⟨x, (mem_nbr G).mpr ⟨hx,hxy.symm⟩⟩
  omega

private lemma outer_ab (tree : ShortLayers G) (reg : ∀ x ∈ active G, G.degree x = 5)
    (hf : ¬ HasFarEdges G 4) {u x : V} (hu : u ∈ active G) (hx : x ∈ layer G u 4) :
    aCount G u x + bCount G u x = 5 := by
  have he := active_outer_eq_four G tree reg hf hu
  have hnb : nbr G (outer G u 4) x = nbr G (layer G u 4) x := by
    ext y
    simp only [mem_nbr]
    constructor
    · rintro ⟨hy,hxy⟩
      exact ⟨he ▸ mem_inter.mpr ⟨adj_active G hxy.symm,hy⟩,hxy⟩
    · exact fun ⟨hy,hxy⟩ => ⟨layer_outer G hy,hxy⟩
  have h := outer_neighbor_card G (layer_outer G hx)
  rwa [hnb, reg x (layer_active G hx)] at h

omit [Fintype V] [DecidableEq V] in
private lemma incidence_swap (S T : Finset V) :
    ∑ x ∈ S, (nbr G T x).card = ∑ y ∈ T, (nbr G S y).card := by
  simpa using swap_sum G S T (fun _ _ => (1 : ℕ))

private lemma layer_flow (tree : ShortLayers G) (reg : ∀ x ∈ active G, G.degree x = 5)
    (u : V) (i : ℕ) (hi : i < 3) :
    (∑ x ∈ layer G u (i+2), (nbr G (layer G u (i+1)) x).card) + within G u (i+1) =
      4 * (layer G u (i+1)).card := by
  rw [incidence_swap G, within, ← sum_add_distrib]
  calc
    _ = ∑ _x ∈ layer G u (i+1), 4 := by
      apply sum_congr rfl
      intro x hx
      have h := neighbor_layer_card G hx
      rw [tree.unique u i hi x hx, reg x (layer_active G hx)] at h
      omega
    _ = _ := by simp [Nat.mul_comm]

private lemma short_layer_sizes (tree : ShortLayers G) (reg : ∀ x ∈ active G, G.degree x = 5)
    {u : V} (hu : u ∈ active G) :
    (layer G u 1).card = 5 ∧ (layer G u 2).card = 20 ∧ (layer G u 3).card = 80 := by
  have h₁ : (layer G u 1).card = 5 := by rw [layer_one, card_neighborFinset_eq_degree, reg u hu]
  have h₂ : (layer G u 2).card = 20 := by
    have h := layer_flow G tree reg u 0 (by decide)
    rw [tree.independent u 1 (by decide) (by decide), h₁,
      sum_congr rfl (fun x hx => tree.unique u 1 (by decide) x hx)] at h
    simpa using h
  have h₃ : (layer G u 3).card = 80 := by
    have h := layer_flow G tree reg u 1 (by decide)
    rw [tree.independent u 2 (by decide) (by decide), h₂,
      sum_congr rfl (fun x hx => tree.unique u 2 (by decide) x hx)] at h
    simpa using h
  exact ⟨h₁,h₂,h₃⟩

private def parentTotal (u : V) : ℕ := ∑ x ∈ layer G u 4, aCount G u x

private def innerTotal (u : V) : ℕ := ∑ x ∈ layer G u 4, bCount G u x

private lemma fourth_layer_stats (tree : ShortLayers G) (reg : ∀ x ∈ active G, G.degree x = 5)
    (hf : ¬ HasFarEdges G 4) (hm : G.edgeFinset.card = 570) {u : V} (hu : u ∈ active G) :
    (layer G u 4).card = 122 ∧ parentTotal G u + within G u 3 = 320 ∧
      parentTotal G u + innerTotal G u = 610 := by
  obtain ⟨h₁,h₂,h₃⟩ := short_layer_sizes G tree reg hu
  have hactive := card_active_five G reg
  rw [hm] at hactive
  have count (i : ℕ) (hi : layer G u i ⊆ active G) :
      (active G ∩ outer G u i).card = (layer G u i).card + (active G ∩ outer G u (i+1)).card := by
    have hdis : Disjoint (layer G u i) (active G ∩ outer G u (i+1)) :=
      (layer_outer_disjoint G u i).mono_right inter_subset_right
    rw [outer_split G u i, inter_union_distrib_left, inter_eq_right.mpr hi, card_union_of_disjoint hdis]
  have h₀ := count 0 (by simpa [layer_zero] using hu)
  have hL₁ := count 1 (fun _ hx => layer_active G hx)
  have hL₂ := count 2 (fun _ hx => layer_active G hx)
  have hL₃ := count 3 (fun _ hx => layer_active G hx)
  have hU := active_outer_eq_four G tree reg hf hu
  rw [hU] at hL₃
  have houter0 : outer G u 0 = univ := by ext x; simp [outer]
  rw [houter0, inter_univ, layer_zero, card_singleton] at h₀
  norm_num at h₀ hL₁ hL₂ hL₃
  have h₄ : (layer G u 4).card = 122 := by omega
  refine ⟨h₄, ?_, ?_⟩
  · have h := layer_flow G tree reg u 2 (by decide)
    simpa [parentTotal, aCount, h₃] using h
  · rw [parentTotal, innerTotal, ← sum_add_distrib,
      sum_congr rfl (fun x hx => outer_ab G tree reg hf hu hx)]
    simp [h₄]

/-! ## Common directions at the endpoints of an outer edge -/

private def thirdSides (v : V) : Finset V := by
  classical
  exact (layer G v 1).filter fun a => ∃ b y z : V, b ∈ layer G v 2 ∧
    (y,z) ∈ orientedEdges G (layer G v 3) ∧ G.Adj a b ∧ G.Adj b y

private lemma mem_thirdSides {v a : V} :
    a ∈ thirdSides G v ↔ a ∈ layer G v 1 ∧ ∃ b y z : V, b ∈ layer G v 2 ∧
      (y,z) ∈ orientedEdges G (layer G v 3) ∧ G.Adj a b ∧ G.Adj b y := by
  classical
  simp [thirdSides]

omit [DecidableEq V] in
private lemma first_ident (tree : ShortLayers G) {v a b d e y : V}
    (ha : a ∈ layer G v 1) (hb : b ∈ layer G v 2) (hd : d ∈ layer G v 1)
    (he : e ∈ layer G v 2) (hy : y ∈ layer G v 3)
    (hab : G.Adj a b) (hby : G.Adj b y) (hde : G.Adj d e) (hey : G.Adj e y) :
    a = d := by
  have h := parent_ident G (tree.unique v 2 (by decide) y hy) hb he hby.symm hey.symm
  subst e
  exact parent_ident G (tree.unique v 1 (by decide) b hb) ha hd hab.symm hde.symm

-- The two branches of a third-layer edge give precisely two forbidden directions.
private lemma thirdSides_eq (tree : ShortLayers G) {v a b d e y z : V}
    (ha : a ∈ layer G v 1) (hb : b ∈ layer G v 2) (hd : d ∈ layer G v 1)
    (he : e ∈ layer G v 2) (hy : y ∈ layer G v 3) (hz : z ∈ layer G v 3)
    (hab : G.Adj a b) (hby : G.Adj b y) (hde : G.Adj d e) (hez : G.Adj e z) (hyz : G.Adj y z) :
    thirdSides G v = {a,d} ∧ a ≠ d := by
  have hedges := thirdEdges_eq G tree hy hz hyz
  have hforward : (y,z) ∈ orientedEdges G (layer G v 3) :=
    (mem_orientedEdges G).mpr ⟨hy,hz,hyz⟩
  have hbackward : (z,y) ∈ orientedEdges G (layer G v 3) :=
    (mem_orientedEdges G).mpr ⟨hz,hy,hyz.symm⟩
  constructor
  · ext u
    rw [mem_thirdSides, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hu,f,x,w,hf,hw,huf,hfx⟩
      rw [hedges, mem_insert, mem_singleton] at hw
      rcases hw with hw | hw
      · have hx : x = y := congrArg Prod.fst hw
        subst x
        exact Or.inl (first_ident G tree hu hf ha hb hy huf hfx hab hby)
      · have hx : x = z := congrArg Prod.fst hw
        subst x
        exact Or.inr (first_ident G tree hu hf hd he hz huf hfx hde hez)
    · rintro (rfl | rfl)
      · exact ⟨ha,b,y,z,hb,hforward,hab,hby⟩
      · exact ⟨hd,e,z,y,he,hbackward,hde,hez⟩
  · intro h
    subst d
    have hy' := (two_steps G tree hab hby (layer_ne G (by decide) ha hy)).2
    have hz' := (two_steps G tree hde hez (layer_ne G (by decide) ha hz)).2
    exact (Nat.ne_of_gt (within_pos G hy' hz' hyz)) (tree.independent a 2 (by decide) (by decide))

private abbrev Cycle7 :=
  {c : ZMod 7 → V // Function.Injective c ∧ ∀ i, G.Adj (c i) (c (i+1))}

private lemma thirdEdge_cycle7 (tree : ShortLayers G) {v a b d e y z : V}
    (ha : a ∈ layer G v 1) (hb : b ∈ layer G v 2) (hd : d ∈ layer G v 1)
    (he : e ∈ layer G v 2) (hy : y ∈ layer G v 3) (hz : z ∈ layer G v 3)
    (hab : G.Adj a b) (hby : G.Adj b y) (hde : G.Adj d e) (hez : G.Adj e z)
    (hyz : G.Adj y z) : ∃ c : Cycle7 G, c.1 0 = v ∧ c.1 1 = a := by
  have had := (thirdSides_eq G tree ha hb hd he hy hz hab hby hde hez hyz).2
  have hbe : b ≠ e := by
    intro hh
    subst e
    exact had (parent_ident G (tree.unique v 1 (by decide) b hb) ha hd hab.symm hde.symm)
  let q : ZMod 7 → V := ![v,a,b,y,z,e,d]
  let depth : ZMod 7 → ℕ := ![0,1,2,3,3,2,1]
  have hlevel (i : ZMod 7) : q i ∈ layer G v (depth i) := by
    have h0 : v ∈ layer G v 0 := (mem_layer G).mpr edist_self
    fin_cases i <;> assumption
  have hinj : Function.Injective q := by
    intro i j hij
    have hdepth : depth i = depth j := by
      by_contra h
      exact layer_ne G h (hlevel i) (hlevel j) hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals try solve | exfalso; exact had hij | exfalso; exact had hij.symm
    all_goals try solve | exfalso; exact hbe hij | exfalso; exact hbe hij.symm
    all_goals try solve | exfalso; exact hyz.ne hij | exfalso; exact hyz.ne hij.symm
    all_goals exfalso; revert hdepth; decide
  have hadj (i : ZMod 7) : G.Adj (q i) (q (i+1)) := by
    have h₀ := edist_eq_one_iff_adj.mp ((mem_layer G).mp ha)
    have h₄ := hez.symm
    have h₅ := hde.symm
    have h₆ := (edist_eq_one_iff_adj.mp ((mem_layer G).mp hd)).symm
    fin_cases i <;> assumption
  exact ⟨⟨q,hinj,hadj⟩,rfl,rfl⟩

omit [DecidableEq V] in
private lemma cycle7_layers (tree : ShortLayers G) (c : Cycle7 G) :
    c.1 1 ∈ layer G (c.1 0) 1 ∧ c.1 2 ∈ layer G (c.1 0) 2 ∧
    c.1 3 ∈ layer G (c.1 0) 3 ∧ c.1 4 ∈ layer G (c.1 0) 3 := by
  have ne {i j : ZMod 7} (h : i ≠ j) : c.1 i ≠ c.1 j := c.2.1.ne h
  obtain ⟨h1,h2,h3⟩ := three_steps G tree (c.2.2 0) (c.2.2 1) (c.2.2 2)
    (ne (by decide : (0 : ZMod 7) ≠ 2)) (ne (by decide : (1 : ZMod 7) ≠ 3))
  have h4 := (three_steps G tree (c.2.2 6).symm (c.2.2 5).symm (c.2.2 4).symm
    (ne (by decide : (0 : ZMod 7) ≠ 5)) (ne (by decide : (6 : ZMod 7) ≠ 4))).2.2
  exact ⟨h1,h2,h3,h4⟩

private lemma thirdSides_iff_cycle7 (tree : ShortLayers G) {v a : V} :
    a ∈ thirdSides G v ↔ ∃ c : Cycle7 G, c.1 0 = v ∧ c.1 1 = a := by
  constructor
  · intro h
    obtain ⟨ha,b,y,z,hb,hedge,hab,hby⟩ := (mem_thirdSides G).mp h
    obtain ⟨hy,hz,hyz⟩ := (mem_orientedEdges G).mp hedge
    obtain ⟨d,e,hd,he,_,hde,hez⟩ := three_chain G hz
    exact thirdEdge_cycle7 G tree ha hb hd he hy hz hab hby hde hez hyz
  · rintro ⟨c,rfl,rfl⟩
    obtain ⟨h1,h2,h3,h4⟩ := cycle7_layers G tree c
    exact (mem_thirdSides G).mpr ⟨h1,c.1 2,c.1 3,c.1 4,h2,
      (mem_orientedEdges G).mpr ⟨h3,h4,c.2.2 3⟩,c.2.2 1,c.2.2 2⟩

private lemma within_pos_iff_cycle7 (tree : ShortLayers G) {v : V} :
    0 < within G v 3 ↔ ∃ c : Cycle7 G, c.1 0 = v := by
  constructor
  · intro h
    have hc : (orientedEdges G (layer G v 3)).card = within G v 3 := card_orientedEdges G _
    obtain ⟨⟨y,z⟩,hedge⟩ := card_pos.mp (hc.symm ▸ h)
    obtain ⟨hy,hz,hyz⟩ := (mem_orientedEdges G).mp hedge
    obtain ⟨a,b,ha,hb,_,hab,hby⟩ := three_chain G hy
    obtain ⟨c,hc,_⟩ := (thirdSides_iff_cycle7 G tree).mp
      ((mem_thirdSides G).mpr ⟨ha,b,y,z,hb,hedge,hab,hby⟩)
    exact ⟨c,hc⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨_,_,h3,h4⟩ := cycle7_layers G tree c
    exact within_pos G h3 h4 (c.2.2 3)

private lemma fourth_across_third (tree : ShortLayers G) {u v a b d e y z : V}
    (ha : a ∈ layer G v 1) (hb : b ∈ layer G v 2) (hd : d ∈ layer G v 1)
    (he : e ∈ layer G v 2) (hy : y ∈ layer G v 3) (hz : z ∈ layer G v 3)
    (hva : G.Adj v a) (hab : G.Adj a b) (hby : G.Adj b y)
    (hde : G.Adj d e) (hez : G.Adj e z) (hyz : G.Adj y z)
    (huv : G.Adj u v) (hua : u ≠ a) (hud : u ≠ d) :
    y ∈ layer G u 4 ∧ v ∈ directions G u 4 y := by
  have hv : v ∈ layer G v 0 := (mem_layer G).mpr edist_self
  obtain ⟨hv3,hu34⟩ := four_steps G tree hby.symm hab.symm hva.symm huv.symm
    (layer_ne G (by decide) hy ha) (layer_ne G (by decide) hb hv) hua.symm
  have hd3 := (three_steps G tree hyz hez.symm hde.symm
    (layer_ne G (by decide) hy he) (layer_ne G (by decide) hz hd)).2.2
  have hvd : G.Adj v d := edist_eq_one_iff_adj.mp ((mem_layer G).mp hd)
  have hu4 : u ∈ layer G y 4 := hu34.resolve_left fun hu3 => by
    have hh := (mem_orientedEdges G).mpr ⟨hv3,hu3,huv.symm⟩
    rw [thirdEdges_eq G tree hv3 hd3 hvd, mem_insert, mem_singleton] at hh
    exact hh.elim (fun h => hud (congrArg Prod.snd h)) (fun h => hvd.ne (congrArg Prod.fst h))
  obtain ⟨hv',ha',hb'⟩ := three_steps G tree huv hva hab hua (layer_ne G (by decide) hv hb)
  exact ⟨(mem_layer G).mpr (by rw [edist_comm]; exact (mem_layer G).mp hu4),
    (directions_four G).mpr ⟨a,b,hv',ha',hb',hva,hab,hby⟩⟩

private def sigmaEdges (u v : V) : Finset (V × V) :=
  (orientedEdges G (layer G u 4)).filter fun e =>
    v ∈ directions G u 4 e.1 ∧ v ∈ directions G u 4 e.2

-- Identity (B), with both orientations of every edge kept in the finite sets.
private lemma sigmaEdges_eq (tree : ShortLayers G) {u v : V} (huv : G.Adj u v) :
    sigmaEdges G u v = (orientedEdges G (layer G v 3)).filter (fun _ => u ∉ thirdSides G v) := by
  classical
  ext ⟨y,z⟩
  simp only [sigmaEdges, mem_filter, mem_orientedEdges]
  constructor
  · rintro ⟨⟨hy,hz,hyz⟩,hvy,hvz⟩
    obtain ⟨b,c,hv,hb,hc,hvb,hbc,hcy⟩ := (directions_four G).mp hvy
    obtain ⟨e,f,_,he,hf,hve,hef,hfz⟩ := (directions_four G).mp hvz
    have hy' := (three_steps G tree hvb hbc hcy
      (layer_ne G (by decide) hv hc) (layer_ne G (by decide) hb hy)).2.2
    have hz' := (three_steps G tree hve hef hfz
      (layer_ne G (by decide) hv hf) (layer_ne G (by decide) he hz)).2.2
    refine ⟨⟨hy',hz',hyz⟩, fun hu => ?_⟩
    obtain ⟨hu,b,x,w,hb,hw,hub,hbx⟩ := (mem_thirdSides G).mp hu
    have hn := (two_steps G tree hub hbx
      (layer_ne G (by decide : 1 ≠ 3) hu ((mem_orientedEdges G).mp hw).1)).2
    rw [thirdEdges_eq G tree hy' hz' hyz, mem_insert, mem_singleton] at hw
    exact hw.elim
      (fun h => layer_ne G (by decide) hn hy (congrArg Prod.fst h))
      (fun h => layer_ne G (by decide) hn hz (congrArg Prod.fst h))
  · rintro ⟨⟨hy,hz,hyz⟩,hside⟩
    obtain ⟨a,b,ha,hb,hva,hab,hby⟩ := three_chain G hy
    obtain ⟨d,e,hd,he,hvd,hde,hez⟩ := three_chain G hz
    rw [(thirdSides_eq G tree ha hb hd he hy hz hab hby hde hez hyz).1,
      mem_insert, mem_singleton, not_or] at hside
    obtain ⟨hy4,hvy⟩ := fourth_across_third G tree ha hb hd he hy hz hva hab hby hde hez hyz huv
      hside.1 hside.2
    obtain ⟨hz4,hvz⟩ := fourth_across_third G tree hd he ha hb hz hy hvd hde hez hab hby hyz.symm huv
      hside.2 hside.1
    exact ⟨⟨hy4,hz4,hyz⟩,hvy,hvz⟩

private lemma within_three_eq_two (tree : ShortLayers G) {v : V} (h : 0 < within G v 3) :
    within G v 3 = 2 := by
  have hc : (orientedEdges G (layer G v 3)).card = within G v 3 := card_orientedEdges G _
  obtain ⟨⟨y,z⟩,hm⟩ := card_pos.mp (hc.symm ▸ h)
  obtain ⟨hy,hz,hyz⟩ := (mem_orientedEdges G).mp hm
  rw [← hc, thirdEdges_eq G tree hy hz hyz, card_pair]
  exact fun he => hyz.ne (congrArg Prod.fst he)

-- Here the indicator describes whether the edge uv lies on a seven-cycle.
private lemma identity_B (tree : ShortLayers G) {u v : V} (huv : G.Adj u v) :
    (sigmaEdges G u v).card +
      (open Classical in if ∃ c : Cycle7 G, c.1 0 = v ∧ c.1 1 = u then 2 else 0) =
        within G v 3 := by
  classical
  simp only [← thirdSides_iff_cycle7 G tree, sigmaEdges_eq G tree huv]
  by_cases hu : u ∈ thirdSides G v
  · obtain ⟨c,hc,_⟩ := (thirdSides_iff_cycle7 G tree).mp hu
    have hv := within_three_eq_two G tree ((within_pos_iff_cycle7 G tree).mpr ⟨c,hc⟩)
    simp [hu, hv]
  · simp [hu, card_orientedEdges, within]

private lemma sum_sigma_at (tree : ShortLayers G) (reg : ∀ v ∈ active G, G.degree v = 5)
    {v : V} (hv : v ∈ active G) :
    ∑ u ∈ layer G v 1, (sigmaEdges G u v).card = 3 * within G v 3 := by
  classical
  let F := orientedEdges G (layer G v 3)
  have heq : F.card = within G v 3 := card_orientedEdges G _
  have hpoint (u : V) (hu : u ∈ layer G v 1) :
      (sigmaEdges G u v).card = if u ∉ thirdSides G v then F.card else 0 := by
    have hB := identity_B G tree (edist_eq_one_iff_adj.mp ((mem_layer G).mp hu)).symm
    simp only [← thirdSides_iff_cycle7 G tree, ← heq] at hB
    by_cases h : u ∈ thirdSides G v
    · have hle : F.card ≤ 2 := heq.trans_le (tree.third v)
      simp only [h, not_true_eq_false, ite_false, ite_true] at hB ⊢
      omega
    · simpa [h] using hB
  rw [sum_congr rfl hpoint, ← sum_filter, ← heq]
  by_cases h : F.Nonempty
  · obtain ⟨⟨y,z⟩,hyz⟩ := h
    obtain ⟨hy,hz,hyz⟩ := (mem_orientedEdges G).mp hyz
    obtain ⟨a,b,ha,hb,_,hab,hby⟩ := three_chain G hy
    obtain ⟨d,e,hd,he,_,hde,hez⟩ := three_chain G hz
    obtain ⟨hs,had⟩ := thirdSides_eq G tree ha hb hd he hy hz hab hby hde hez hyz
    have hside : (thirdSides G v).card = 2 := by rw [hs, card_pair had]
    have hfilt : ((layer G v 1).filter fun u => u ∈ thirdSides G v) = thirdSides G v := by
      ext u
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun h => ((mem_thirdSides G).mp h).1
    have hc := card_filter_add_card_filter_not (s := layer G v 1) (fun u => u ∈ thirdSides G v)
    have hdeg : (layer G v 1).card = 5 := by rw [layer_one, card_neighborFinset_eq_degree, reg v hv]
    rw [hfilt, hside, hdeg] at hc
    have hc' : ((layer G v 1).filter fun u => u ∉ thirdSides G v).card = 3 := by omega
    simp [hc']
  · rw [not_nonempty_iff_eq_empty] at h
    simp [h]


private def sigmaTotal (u : V) : ℕ :=
  ∑ e ∈ orientedEdges G (layer G u 4), (directions G u 4 e.1 ∩ directions G u 4 e.2).card

private lemma sigmaTotal_eq (u : V) :
    sigmaTotal G u = ∑ v ∈ layer G u 1, (sigmaEdges G u v).card := by
  classical
  unfold sigmaTotal
  calc
    _ = ∑ e ∈ orientedEdges G (layer G u 4),
        ∑ v ∈ layer G u 1, if v ∈ directions G u 4 e.1 ∧ v ∈ directions G u 4 e.2 then 1 else 0 := by
      apply sum_congr rfl
      intro e _
      rw [← sum_filter]
      have he : (layer G u 1).filter (fun v => v ∈ directions G u 4 e.1 ∧ v ∈ directions G u 4 e.2) =
          directions G u 4 e.1 ∩ directions G u 4 e.2 := by
        ext v
        simp only [mem_filter, mem_inter, and_iff_right_iff_imp]
        exact fun h => ((directions_four G).mp h.1).choose_spec.choose_spec.1
      simp [he]
    _ = _ := by rw [sum_comm]; simp [sigmaEdges]

private lemma sum_sigmaTotal (tree : ShortLayers G) (reg : ∀ x ∈ active G, G.degree x = 5) :
    ∑ u ∈ active G, sigmaTotal G u = 3 * ∑ u ∈ active G, within G u 3 := by
  have hN (u : V) : layer G u 1 = nbr G (active G) u := by
    ext v
    rw [layer_one, mem_neighborFinset, mem_nbr]
    exact ⟨fun h => ⟨adj_active G h.symm,h⟩, And.right⟩
  rw [mul_sum]
  calc
    _ = ∑ u ∈ active G, ∑ v ∈ nbr G (active G) u, (sigmaEdges G u v).card := by
      exact sum_congr rfl (fun u _ => (sigmaTotal_eq G u).trans (by rw [hN]))
    _ = ∑ v ∈ active G, ∑ u ∈ nbr G (active G) v, (sigmaEdges G u v).card :=
      swap_sum G _ _ _
    _ = _ := sum_congr rfl (fun v hv => by rw [← hN]; exact sum_sigma_at G tree reg hv)

private def degreeProduct (u : V) : ℕ :=
  ∑ x ∈ layer G u 4, aCount G u x * bCount G u x

private def defectTotal (u : V) : ℕ :=
  ∑ x ∈ layer G u 4, (6 - aCount G u x * bCount G u x)

private lemma outer_product (tree : ShortLayers G) (hf : ¬ HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 5) {u : V} (hu : u ∈ active G) :
    2 * degreeProduct G u = 5 * innerTotal G u + sigmaTotal G u := by
  classical
  let U := layer G u 4
  let a := aCount G u
  let b := bCount G u
  let F := orientedEdges G U
  have hn : (layer G u 1).card = 5 := by rw [layer_one, card_neighborFinset_eq_degree, reg u hu]
  have hpoint (e : V × V) (he : e ∈ F) :
      a e.1 + a e.2 = 5 + (directions G u 4 e.1 ∩ directions G u 4 e.2).card := by
    obtain ⟨x,y⟩ := e
    obtain ⟨hx,hy,hxy⟩ := (mem_orientedEdges G).mp he
    have hx4 := layer_outer G hx
    have hy4 := layer_outer G hy
    have h := card_union_add_card_inter (directions G u 4 x) (directions G u 4 y)
    rw [directions_cover_four G hf hx4 hy4 hxy, hn,
      directions_card_four G tree hx4, directions_card_four G tree hy4] at h
    exact h.symm
  have hsum : (∑ e ∈ F, (a e.1 + a e.2)) = 5 * innerTotal G u + sigmaTotal G u := by
    rw [sum_congr rfl hpoint, sum_add_distrib]
    simp [F, U, sigmaTotal, card_orientedEdges, innerTotal, bCount, Nat.mul_comm]
  rw [← hsum, sum_orientedEdges G U]
  have hswap : (∑ x ∈ U, ∑ y ∈ nbr G U x, a y) = ∑ x ∈ U, ∑ y ∈ nbr G U x, a x :=
    swap_sum G U U (fun _ y => a y)
  simp only [sum_add_distrib]
  rw [hswap]
  simp [degreeProduct, a, U, bCount, two_mul, Nat.mul_comm]

private lemma defect_product (tree : ShortLayers G) (hf : ¬ HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 5) {u : V} (hu : u ∈ active G) :
    defectTotal G u + degreeProduct G u = 6 * (layer G u 4).card := by
  rw [defectTotal, degreeProduct, ← sum_add_distrib]
  calc
    _ = ∑ _x ∈ layer G u 4, 6 := by
      apply sum_congr rfl
      intro x hx
      have hab := outer_ab G tree reg hf hu hx
      have hle : aCount G u x ≤ 5 := by omega
      have hprod : aCount G u x * bCount G u x ≤ 6 := by
        interval_cases aCount G u x <;> omega
      exact Nat.sub_add_cancel hprod
    _ = _ := by simp [Nat.mul_comm]

-- Identity (A), doubled: each inner edge and each third-layer edge has two orientations.
private lemma identity_A (tree : ShortLayers G) (hf : ¬ HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 5) (hm : G.edgeFinset.card = 570)
    {u : V} (hu : u ∈ active G) :
    2 * defectTotal G u + sigmaTotal G u + 5 * within G u 3 = 14 := by
  obtain ⟨hn,hp,hi⟩ := fourth_layer_stats G tree reg hf hm hu
  have h := outer_product G tree hf reg hu
  have h₁ := defect_product G tree hf reg hu
  rw [hn] at h₁
  omega

private lemma sum_identity_A (tree : ShortLayers G) (hf : ¬ HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 5) (hm : G.edgeFinset.card = 570) :
    (∑ u ∈ active G, defectTotal G u) + 4 * (∑ u ∈ active G, within G u 3) =
      7 * (active G).card := by
  have h : (∑ u ∈ active G, (2 * defectTotal G u + sigmaTotal G u + 5 * within G u 3)) =
      14 * (active G).card := by
    rw [sum_congr rfl (fun u hu => identity_A G tree hf reg hm hu)]
    simp [Nat.mul_comm]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sigmaTotal G tree reg] at h
  omega

/-! ## Counting eight-cycles with a specified root and orientation -/

private abbrev RootPairs :=
  Σ u : (active G), Σ x : (layer G u.1 4), ↥(nbr G (layer G u.1 3) x.1).offDiag

omit [DecidableEq V] in
private lemma card_rootPairs :
    Fintype.card (RootPairs G) =
      ∑ u ∈ active G, ∑ x ∈ layer G u 4, aCount G u x * (aCount G u x - 1) := by
  simp only [RootPairs, Fintype.card_sigma, Fintype.card_coe, offDiag_card, ← Nat.mul_sub_one, aCount]
  let f := fun u x => (nbr G (layer G u 3) x).card * ((nbr G (layer G u 3) x).card - 1)
  calc
    _ = ∑ u : active G, ∑ x ∈ layer G u.1 4, f u.1 x :=
      sum_congr rfl (fun u _ => (sum_subtype (layer G u.1 4) (fun _ => Iff.rfl) (f u.1)).symm)
    _ = _ := (sum_subtype (active G) (fun _ => Iff.rfl) (fun u => ∑ x ∈ layer G u 4, f u x)).symm

private abbrev Cycle8 :=
  {c : ZMod 8 → V // Function.Injective c ∧ ∀ i, G.Adj (c i) (c (i+1))}

private noncomputable instance cycleFintype : Fintype (Cycle8 G) := Fintype.ofFinite _

private def cycleIndex (t : ZMod 8 × Bool) (i : ZMod 8) : ZMod 8 :=
  t.1 + (if t.2 then -i else i)

private def cycleReindex (c : Cycle8 G) (t : ZMod 8 × Bool) : Cycle8 G := by
  refine ⟨fun i => c.1 (cycleIndex t i), ?_, ?_⟩
  · intro i j hij
    have he := c.2.1 hij
    obtain ⟨a, b⟩ := t
    cases b <;> simpa [cycleIndex] using he
  · intro i
    obtain ⟨a,b⟩ := t
    cases b
    · simpa [cycleIndex, add_assoc] using c.2.2 (a+i)
    · have h : a + -(i+1) + 1 = a + -i := by abel
      change G.Adj (c.1 (a + -i)) (c.1 (a + -(i+1)))
      rw [← h]
      exact (c.2.2 _).symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma cycleReindex_injective (c : Cycle8 G) :
    Function.Injective (cycleReindex G c) := by
  rintro ⟨a,b⟩ ⟨d,e⟩ h
  have he (i : ZMod 8) : cycleIndex (a,b) i = cycleIndex (d,e) i :=
    c.2.1 (congrArg (fun z : Cycle8 G => z.1 i) h)
  have ha : a = d := by simpa [cycleIndex] using he 0
  subst d
  have hb := add_left_cancel (he 1)
  cases b <;> cases e <;> simp only [Bool.false_eq_true, ite_false,
    ite_true] at hb ⊢
  all_goals exact (by decide : (1 : ZMod 8) ≠ -1) (by first | exact hb | exact hb.symm) |>.elim

-- The eight choices of initial vertex and two directions give each orbit size 16.
private def cycleOrbit (c : Cycle8 G) : Finset (Cycle8 G) :=
  open Classical in univ.image (cycleReindex G c)

omit [Fintype V] [DecidableRel G.Adj] in
private lemma cycleOrbit_card (c : Cycle8 G) : (cycleOrbit G c).card = 16 := by
  classical
  rw [cycleOrbit, card_image_of_injective _ (cycleReindex_injective G c),
    card_univ, Fintype.card_prod, ZMod.card]
  decide

omit [Fintype V] [DecidableRel G.Adj] in
private lemma cycleOrbit_reindex (c : Cycle8 G) (t : ZMod 8 × Bool) :
    cycleOrbit G (cycleReindex G c t) = cycleOrbit G c := by
  classical
  have compose (p q : ZMod 8 × Bool) :
      cycleReindex G (cycleReindex G c p) q =
        cycleReindex G c (cycleIndex p q.1, Bool.xor p.2 q.2) := by
    apply Subtype.ext
    funext i
    change c.1 (cycleIndex p (cycleIndex q i)) =
      c.1 (cycleIndex (cycleIndex p q.1, Bool.xor p.2 q.2) i)
    obtain ⟨a,b⟩ := p
    obtain ⟨d,e⟩ := q
    cases b <;> cases e <;> simp [cycleIndex, Bool.xor] <;> abel_nf
  apply Finset.Subset.antisymm
  · intro d hd
    obtain ⟨q,_,rfl⟩ := mem_image.mp hd
    rw [compose]
    exact mem_image_of_mem _ (mem_univ _)
  · intro d hd
    obtain ⟨q,_,rfl⟩ := mem_image.mp hd
    let r : ZMod 8 × Bool := (if t.2 then t.1 - q.1 else q.1 - t.1, Bool.xor t.2 q.2)
    have hr : (cycleIndex t r.1, Bool.xor t.2 r.2) = q := by
      obtain ⟨a,b⟩ := t
      obtain ⟨d,e⟩ := q
      cases b <;> cases e <;> simp [r, cycleIndex, Bool.xor]
    exact mem_image.mpr ⟨r, mem_univ _, by rw [compose, hr]⟩

omit [Fintype V] [DecidableRel G.Adj] in
private lemma cycle_mem_own_orbit (c : Cycle8 G) : c ∈ cycleOrbit G c := by
  classical
  refine mem_image.mpr ⟨(0,false), mem_univ _, ?_⟩
  apply Subtype.ext
  funext i
  change c.1 (cycleIndex (0,false) i) = c.1 i
  simp [cycleIndex]

private def eightCycles : Finset (Finset (Cycle8 G)) := by
  classical
  exact (univ : Finset (Cycle8 G)).image (cycleOrbit G)

omit [DecidableRel G.Adj] in
private lemma card_cycles_eq : Fintype.card (Cycle8 G) = 16 * (eightCycles G).card := by
  classical
  let T := eightCycles G
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Cycle8 G))) (t := T)
    (f := cycleOrbit G) (fun x _ => mem_image_of_mem _ (mem_univ x))
  have hh (S : Finset (Cycle8 G)) (hS : S ∈ T) :
      ((univ : Finset (Cycle8 G)).filter (fun c => cycleOrbit G c = S)).card = 16 := by
    obtain ⟨c,_,rfl⟩ := mem_image.mp hS
    rw [← cycleOrbit_card G c]
    congr 1
    ext d
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hd
      rw [← hd]
      exact cycle_mem_own_orbit G d
    · intro hd
      obtain ⟨q,_,rfl⟩ := mem_image.mp hd
      exact cycleOrbit_reindex G c q
  rw [card_univ, sum_congr rfl hh] at h
  simp at h
  exact h.trans (Nat.mul_comm _ _)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma cycle_ne (c : Cycle8 G) {i j : ZMod 8} (h : i ≠ j) : c.1 i ≠ c.1 j :=
  c.2.1.ne h

private lemma cycle_layers (tree : ShortLayers G) (c : Cycle8 G) :
    c.1 1 ∈ layer G (c.1 0) 1 ∧ c.1 2 ∈ layer G (c.1 0) 2 ∧
    c.1 3 ∈ layer G (c.1 0) 3 ∧ c.1 4 ∈ layer G (c.1 0) 4 ∧
    c.1 5 ∈ layer G (c.1 0) 3 ∧ c.1 6 ∈ layer G (c.1 0) 2 ∧
    c.1 7 ∈ layer G (c.1 0) 1 := by
  have ⟨h1,h2,h3⟩ := three_steps G tree (c.2.2 0) (c.2.2 1) (c.2.2 2)
    (cycle_ne G c (by decide : (0 : ZMod 8) ≠ 2)) (cycle_ne G c (by decide : (1 : ZMod 8) ≠ 3))
  have ⟨h7,h6,h5⟩ := three_steps G tree (c.2.2 7).symm (c.2.2 6).symm (c.2.2 5).symm
    (cycle_ne G c (by decide : (0 : ZMod 8) ≠ 6)) (cycle_ne G c (by decide : (7 : ZMod 8) ≠ 5))
  change c.1 5 ∈ layer G (c.1 0) 3 at h5
  have h4 := step_layers G tree (by decide) h2 h3 (c.2.2 2) (c.2.2 3)
    (cycle_ne G c (by decide : (2 : ZMod 8) ≠ 4))
  refine ⟨h1,h2,h3,h4.resolve_left ?_,h5,h6,h7⟩
  intro h
  have hm := (mem_orientedEdges G).mpr ⟨h5,h,(c.2.2 4).symm⟩
  rw [thirdEdges_eq G tree h3 h (c.2.2 3), mem_insert, mem_singleton] at hm
  exact hm.elim
    (fun h => cycle_ne G c (by decide : (5 : ZMod 8) ≠ 3) (congrArg Prod.fst h))
    (fun h => cycle_ne G c (by decide : (5 : ZMod 8) ≠ 4) (congrArg Prod.fst h))

private def cycleToPair (tree : ShortLayers G) (c : Cycle8 G) : RootPairs G := by
  obtain ⟨_,_,h3,h4,h5,_,_⟩ := cycle_layers G tree c
  exact ⟨⟨c.1 0, adj_active G (c.2.2 0)⟩, ⟨c.1 4, h4⟩,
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
  have h2 : c.1 2 = d.1 2 := parent_ident G (tree.unique _ 2 (by decide) _ hc3) hc2 hd2
    (c.2.2 2).symm (h3 ▸ (d.2.2 2).symm)
  have h1 : c.1 1 = d.1 1 := parent_ident G (tree.unique _ 1 (by decide) _ hc2) hc1 hd1
    (c.2.2 1).symm (h2 ▸ (d.2.2 1).symm)
  have h6 : c.1 6 = d.1 6 := parent_ident G (tree.unique _ 2 (by decide) _ hc5) hc6 hd6
    (c.2.2 5) (h5 ▸ d.2.2 5)
  have h7 : c.1 7 = d.1 7 := parent_ident G (tree.unique _ 1 (by decide) _ hc6) hc7 hd7
    (c.2.2 6) (h6 ▸ d.2.2 6)
  apply Subtype.ext
  funext i
  fin_cases i <;> assumption

private lemma cycleToPair_surjective (tree : ShortLayers G) :
    Function.Surjective (cycleToPair G tree) := by
  rintro ⟨⟨u,_⟩,⟨x,hx4⟩,⟨⟨c,d⟩,hp⟩⟩
  obtain ⟨hc,hd,hcd⟩ := mem_offDiag.mp hp
  obtain ⟨hc,hxc⟩ := (mem_nbr G).mp hc
  obtain ⟨hd,hxd⟩ := (mem_nbr G).mp hd
  obtain ⟨a,b,ha,hb,hua,hab,hbc⟩ := three_chain G hc
  obtain ⟨f,e,hf,he,huf,hfe,hed⟩ := three_chain G hd
  have haf : a ≠ f := by
    intro h
    subst f
    obtain ⟨_,hc₂,hx₃⟩ := three_steps G tree
      hab hbc hxc.symm (layer_ne G (by decide) ha hc) (layer_ne G (by decide) hb hx4)
    obtain ⟨_,hd₂,_⟩ := three_steps G tree
      hfe hed hxd.symm (layer_ne G (by decide) ha hd) (layer_ne G (by decide) he hx4)
    exact hcd (parent_ident G (tree.unique a 2 (by decide) x hx₃) hc₂ hd₂ hxc hxd)
  have hbe : b ≠ e := by
    intro h
    rw [← h] at hfe
    exact haf (parent_ident G (tree.unique u 1 (by decide) b hb) ha hf hab.symm hfe.symm)
  let q : ZMod 8 → V := ![u,a,b,c,x,d,e,f]
  let depth : ZMod 8 → ℕ := ![0,1,2,3,4,3,2,1]
  have hlevel (i : ZMod 8) : q i ∈ layer G u (depth i) := by
    have h0 : u ∈ layer G u 0 := (mem_layer G).mpr edist_self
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
    have h₃ := hxc.symm
    have h₅ := hed.symm
    have h₆ := hfe.symm
    have h₇ := huf.symm
    fin_cases i <;> assumption
  refine ⟨⟨q,hinj,hadj⟩, ?_⟩
  rfl

private lemma card_rootPairs_eq_cycles (tree : ShortLayers G) :
    Fintype.card (RootPairs G) = 16 * (eightCycles G).card := by
  rw [← Fintype.card_congr (Equiv.ofBijective (cycleToPair G tree)
    ⟨cycleToPair_injective G tree,cycleToPair_surjective G tree⟩)]
  exact card_cycles_eq G

private def orderedPairTotal (u : V) : ℕ :=
  ∑ x ∈ layer G u 4, aCount G u x * (aCount G u x - 1)

private def chooseTotal (u : V) : ℕ := ∑ x ∈ layer G u 4, (aCount G u x).choose 2

omit [DecidableEq V] in
private lemma sum_orderedPair_eq_choose (hd : ∀ x, G.degree x ≤ 5) :
    (∑ u ∈ active G, orderedPairTotal G u) = 2 * (∑ u ∈ active G, chooseTotal G u) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  rw [orderedPairTotal, chooseTotal, mul_sum]
  apply sum_congr rfl
  intro x _
  have hle : aCount G u x ≤ 5 := by
    have hsub := card_le_card (nbr_subset G (S := layer G u 3) (x := x))
    rw [card_neighborFinset_eq_degree] at hsub
    exact hsub.trans (hd x)
  interval_cases aCount G u x <;> decide

private lemma sum_choose_eq_eightCycles (tree : ShortLayers G) (hd : ∀ x, G.degree x ≤ 5) :
    (∑ u ∈ active G, chooseTotal G u) = 8 * (eightCycles G).card := by
  have h := card_rootPairs_eq_cycles G tree
  rw [card_rootPairs G] at h
  change (∑ u ∈ active G, orderedPairTotal G u) = _ at h
  rw [sum_orderedPair_eq_choose G hd] at h
  omega

private def sevenVertices : Finset V := by
  classical
  exact (active G).filter fun u => ∃ c : Cycle7 G, c.1 0 = u

private lemma sum_within_eq (tree : ShortLayers G) :
    ∑ u ∈ active G, within G u 3 = 2 * (sevenVertices G).card := by
  have h (u : V) : within G u 3 = if 0 < within G u 3 then 2 else 0 := by
    by_cases hu : 0 < within G u 3
    · simp [within_three_eq_two G tree hu]
    · rw [ite_eq_right hu]
      omega
  rw [sum_congr rfl (fun u _ => h u), ← sum_filter]
  have hseven : (active G).filter (fun u => 0 < within G u 3) = sevenVertices G := by
    classical
    ext u
    simp only [sevenVertices, mem_filter, within_pos_iff_cycle7 G tree]
  rw [hseven]
  simp [Nat.mul_comm]

-- Identity (C), with the number of vertices counted once each.
private lemma identity_C (tree : ShortLayers G) (hf : ¬ HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 5) (hm : G.edgeFinset.card = 570) :
    (∑ u ∈ active G, defectTotal G u) + 8 * (sevenVertices G).card = 7 * (active G).card := by
  have h := sum_identity_A G tree hf reg hm
  rw [sum_within_eq G tree] at h
  omega

private lemma pair_product (tree : ShortLayers G) (hf : ¬ HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 5) {u : V} (hu : u ∈ active G) :
    orderedPairTotal G u + degreeProduct G u = 4 * parentTotal G u := by
  rw [orderedPairTotal, degreeProduct, parentTotal, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro x hx
  have hab := outer_ab G tree reg hf hu hx
  have hle : aCount G u x ≤ 5 := by omega
  interval_cases aCount G u x <;> omega

private lemma ordered_pair_sum (tree : ShortLayers G) (hf : ¬ HasFarEdges G 4)
    (reg : ∀ x ∈ active G, G.degree x = 5) (hm : G.edgeFinset.card = 570) :
    (∑ u ∈ active G, orderedPairTotal G u) + 16 * (sevenVertices G).card = 126540 := by
  have hlocal (u : V) (hu : u ∈ active G) :
      orderedPairTotal G u + 4 * within G u 3 = 548 + defectTotal G u := by
    obtain ⟨hn,hp,_⟩ := fourth_layer_stats G tree reg hf hm hu
    have hd := defect_product G tree hf reg hu
    rw [hn] at hd
    have hp' := pair_product G tree hf reg hu
    omega
  have hsum : (∑ u ∈ active G, (orderedPairTotal G u + 4 * within G u 3)) =
      ∑ u ∈ active G, (548 + defectTotal G u) := sum_congr rfl hlocal
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_within_eq G tree] at hsum
  simp only [sum_const, nsmul_eq_mul] at hsum
  have hc := identity_C G tree hf reg hm
  have hN := card_active_five G reg
  rw [hm] at hN
  have h228 : (active G).card = 228 := by omega
  rw [h228] at hsum hc
  norm_num at hsum hc
  omega

private lemma edge_bound_five (hd : ∀ x, G.degree x ≤ 5)
    (hf : ¬ HasFarEdges G 4) : G.edgeFinset.card ≤ 565 := by
  by_contra! hm
  obtain ⟨hm,reg⟩ := large_regular_five G hd hf (by omega : 566 ≤ G.edgeFinset.card)
  have tree := shortLayers_five G hd reg hf hm
  have hsum := ordered_pair_sum G tree hf reg hm
  rw [sum_orderedPair_eq_choose G hd] at hsum
  have hmod : (∑ u ∈ active G, chooseTotal G u) % 8 = 6 := by omega
  rw [sum_choose_eq_eightCycles G tree hd] at hmod
  omega

/-- Erdős problem 934 at distance four and maximum degree five. -/
theorem h_four_five_le : h 4 5 ≤ 566 := by
  classical
  unfold h
  apply Nat.sInf_le
  intro n G hd hm
  by_contra hf
  have hdeg (v : Fin n) : G.degree v ≤ 5 := by
    simpa only [SimpleGraph.ncard_neighborSet] using hd v
  rw [← coe_edgeFinset, Set.ncard_coe_finset] at hm
  have hb := edge_bound_five G hdeg hf
  omega

#print axioms h_four_five_le

end
end Erdos934
