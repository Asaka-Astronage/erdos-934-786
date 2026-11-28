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
private lemma swap_sum (S T : Finset V) (f : V → V → ℚ) :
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

private lemma outer_direction_cover {u x y : V} {t : ℕ}
    (hf : ¬ HasFarEdges G t) (hx : x ∈ outer G u t) (hy : y ∈ outer G u t)
    (hxy : G.Adj x y) :
    let D := fun z => if z ∈ layer G u t then directions G u t z else ∅
    G.neighborFinset u ⊆ D x ∪ D y := by
  classical
  let D := fun z => if z ∈ layer G u t then directions G u t z else ∅
  have find {v z : V} (huv : G.Adj u v) (hz : z ∈ outer G u t)
      (hnear : G.edist v z < (t : ℕ∞)) : v ∈ D z := by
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
    simpa [D, hl] using hd
  change G.neighborFinset u ⊆ D x ∪ D y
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
  let D := fun z => if z ∈ layer G u t then directions G u t z else ∅
  have hD z : (D z).card ≤ if z ∈ layer G u t then paths G u t z else 0 := by
    dsimp only [D]
    split <;> simp_all [directions_card G ht]
  have hsub : G.neighborFinset u ⊆ D x ∪ D y := outer_direction_cover G hf hx hy hxy
  rw [← card_neighborFinset_eq_degree]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (hD _) (hD _)))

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

private lemma C_le_W (u : V) (i : ℕ) : C G u (i+1) ≤ W G u (i+1) := by
  unfold C W
  simp only [Nat.add_sub_cancel]
  apply sum_le_sum
  intro x _
  exact_mod_cast (show (nbr G (layer G u i) x).card ≤ paths G u (i+1) x from
    calc
      _ = ∑ _y ∈ nbr G (layer G u i) x, 1 := by simp
      _ ≤ _ := sum_le_sum fun y hy => paths_pos G ((mem_nbr G).mp hy).1)

private lemma W_next (u : V) (i : ℕ) :
    W G u (i+1) =
      ∑ x ∈ layer G u i, (paths G u i x : ℚ) * (nbr G (layer G u (i+1)) x).card := by
  unfold W
  simp only [paths, Nat.cast_sum]
  rw [swap_sum G]
  simp [mul_comm]

-- Same-layer incidences and degree deficits consume the forward extension budget.
private def parentLoss (u : V) (i : ℕ) : ℚ :=
  ∑ x ∈ layer G u (i+1), (paths G u (i+1) x : ℚ) *
    ((nbr G (layer G u i) x).card - 1)

private lemma W_loss_parents (u : V) (i d : ℕ) :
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
  have hpath : (1 : ℚ) ≤ paths G u (i+1) x := by exact_mod_cast paths_pos G hx
  have hd : (R.card : ℚ) + T.card + S.card ≤ G.degree x := by
    exact_mod_cast (show R.card + T.card + S.card ≤ G.degree x by omega)
  have hn : (0 : ℚ) ≤ T.card := by positivity
  change (paths G u (i+1) x : ℚ) * R.card + T.card +
    (paths G u (i+1) x : ℚ) * (d - G.degree x) +
    (paths G u (i+1) x : ℚ) * ((S.card : ℚ) - 1) ≤ _
  nlinarith [mul_nonneg (sub_nonneg.mpr hpath) hn,
    mul_le_mul_of_nonneg_left hd (zero_le_one.trans hpath)]

private lemma parentLoss_nonneg (u : V) (i : ℕ) : 0 ≤ parentLoss G u i := by
  apply sum_nonneg
  intro x hx
  have hp : (1 : ℚ) ≤ (nbr G (layer G u i) x).card := by
    exact_mod_cast (parent G hx).card_pos
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hp)

private lemma W_loss (u : V) (i d : ℕ) :
    W G u (i+2) + 2 * H G u (i+1) + D G u (i+1) d ≤ ((d : ℚ)-1) * W G u (i+1) := by
  linarith [W_loss_parents G u i d, parentLoss_nonneg G u i]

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
    simpa using swap_sum G L U (fun _ _ => 1)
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

-- The loss budget in the first two layers, including repeated parents.
private lemma three_budget {d : ℕ} (hd₃ : 3 ≤ d) (hodd : Odd d)
    {u : V} (hu : G.degree u = d) (hd : ∀ x, G.degree x ≤ d)
    (hf : ¬ HasFarEdges G 3) :
    let K := 1 + oddWeight d
    let A := 1 + ((d : ℚ) - 1) * K
    (G.edgeFinset.card : ℚ) + (2*A-1) * H G u 1 + A * D G u 1 d +
      (2*K-1) * H G u 2 + K * parentLoss G u 1 ≤ oddBound 3 d := by
  let K := 1 + oddWeight d
  let A := 1 + ((d : ℚ) - 1) * K
  have hb := oddWeight_ge hd₃
  have hk : 0 ≤ K := by dsimp [K]; linarith
  have hdq : (3 : ℚ) ≤ d := by exact_mod_cast hd₃
  have ha : 0 ≤ A := by
    dsimp [A]
    nlinarith [mul_nonneg (show 0 ≤ (d : ℚ)-1 by linarith) hk]
  have h3 : C G u 3 + E G u 3 ≤ K * W G u 3 :=
    outer_budget G (by omega) (by linarith) (fun v _ => odd_product hodd v) hu hd hf
  have h2 := mul_le_mul_of_nonneg_left (W_loss_parents G u 1 d) hk
  have h1 := mul_le_mul_of_nonneg_left (W_loss G u 0 d) ha
  have hc1 := C_le_W G u 0
  have hc2 := C_le_W G u 1
  have hD := mul_nonneg hk (D_nonneg G u 2 d hd)
  have hm := edge_card G u
  rw [E_step G u 1, E_step G u 2] at hm
  rw [W_one G u, hu] at h1 hc1
  have hB := coefficient_odd 3 d
  change (1 + ((d : ℚ)-1) * A) * d = _ at hB
  change _ + (2*A-1) * H G u 1 + A * D G u 1 d +
    (2*K-1) * H G u 2 + K * parentLoss G u 1 ≤ _
  rw [← hB]
  have hA : A * W G u 2 = W G u 2 + K * (((d : ℚ)-1) * W G u 2) := by
    dsimp [A]
    ring
  simp only [Nat.zero_add] at h1 hc1
  linarith

private lemma ccjk_three (d : ℕ) :
    ccjkBound 3 d = (d : ℚ) + d*((d : ℚ)-1) + (3/2 : ℚ)*d*((d : ℚ)-1)^2 := by
  norm_num [ccjkBound, sum_range_succ]

private lemma odd_three_loss (d : ℕ) :
    oddBound 3 d = ccjkBound 3 d - d + 2 - 2 / ((d : ℚ)^2+1) := by
  unfold oddBound
  field_simp
  ring

private lemma ccjk_three_gap {d : ℕ} (hd : 5 ≤ d) :
    ccjkBound 3 (d-1) + 2*d ≤ ccjkBound 3 d := by
  have h : (5 : ℚ) ≤ d := by exact_mod_cast hd
  simp only [ccjk_three, Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  nlinarith [mul_nonneg (show 0 ≤ (d : ℚ)-5 by linarith)
    (show 0 ≤ (9/2 : ℚ)*((d : ℚ)-1)+33/2 by linarith)]

private lemma ccjk_three_odd (r : ℕ) :
    ccjkBound 3 (2*r+1) = (((2*r+1)*(1+2*r+6*r^2) : ℕ) : ℚ) := by
  rw [ccjk_three]
  push_cast
  ring

private lemma large_regular {r : ℕ} (hr : 2 ≤ r) {d : ℕ} (hd_eq : d = 2*r+1)
    (hd : ∀ x, G.degree x ≤ d) (hf : ¬ HasFarEdges G 3)
    (hm : d*(2*r+6*r^2-1) < G.edgeFinset.card) :
    (∀ x, 0 < G.degree x → G.degree x = d) ∧ G.edgeFinset.card = d*(2*r+6*r^2) := by
  have hd₅ : 5 ≤ d := by omega
  have hodd : Odd d := ⟨r, by omega⟩
  have hdq : (5 : ℚ) ≤ d := by exact_mod_cast hd₅
  have hrq : (2 : ℚ) ≤ r := by exact_mod_cast hr
  let n := 2*r+6*r^2
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hB : ccjkBound 3 d = (d : ℚ) * ((n : ℚ)+1) := by
    rw [hd_eq, ccjk_three_odd]
    dsimp [n]
    push_cast
    ring
  have hlo : (d : ℚ) * ((n : ℚ)-1) + 1 ≤ G.edgeFinset.card := by
    have hh : d*(n-1)+1 ≤ G.edgeFinset.card := hm
    have hh' : ((d*(n-1)+1 : ℕ) : ℚ) ≤ G.edgeFinset.card := by exact_mod_cast hh
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one] using hh'
  have hfull : ∃ u, G.degree u = d := by
    by_contra! h
    have hc := graph_ccjk G (t := 3) (d := d-1) (by omega) (by omega)
      (fun x => by have := hd x; have := h x; omega) hf
    linarith [ccjk_three_gap hd₅]
  obtain ⟨u,hu⟩ := hfull
  have hclosed : ∀ x y, G.degree x = d → G.Adj x y → G.degree y = d := by
    intro x y hx hxy
    by_contra hy
    let K := 1 + oddWeight d
    let A := 1 + ((d : ℚ)-1)*K
    have hK : (7/5 : ℚ) ≤ K := by dsimp [K]; linarith [oddWeight_ge (show 3 ≤ d by omega)]
    have hA : (d : ℚ)+1 < A := by
      dsimp [A]
      nlinarith [mul_nonneg (show 0 ≤ K-7/5 by linarith) (show 0 ≤ (d : ℚ)-1 by linarith)]
    have hD := D_one_ge G hxy (lt_of_le_of_ne (hd y) hy) hd
    have h := (max_root_bound G (by omega) (show 0 ≤ oddWeight d by dsimp [K] at hK; linarith)
      (fun v _ => odd_product hodd v) hx hd 2 hf).2 1 rfl
    change (G.edgeFinset.card : ℚ) + A * D G x 1 d ≤ _ at h
    have hh := coefficient_odd 3 d
    change coefficient ((d : ℚ)-1) (1+oddWeight d) 2 * d = _ at hh
    rw [hh, odd_three_loss, hB] at h
    have hm' := mul_le_mul_of_nonneg_left hD (show 0 ≤ A by linarith)
    have hp : 0 ≤ 2 / ((d : ℚ)^2+1) := by positivity
    linarith
  have hreg := full_support G (by omega) hu hf hclosed
  refine ⟨hreg, ?_⟩
  obtain ⟨k,hk⟩ := regular_dvd G hodd hreg
  have h := (max_root_bound G (by omega)
    (show 0 ≤ oddWeight d by linarith [oddWeight_ge (show 3 ≤ d by omega)])
    (fun v _ => odd_product hodd v) hu hd 2 hf).1
  have hh := coefficient_odd 3 d
  change coefficient ((d : ℚ)-1) (1+oddWeight d) 2 * d = _ at hh
  rw [hh, odd_three_loss, hB, hk, Nat.cast_mul] at h
  have hp : 0 ≤ 2 / ((d : ℚ)^2+1) := by positivity
  have hk_le : k ≤ n := by
    have hh' : (d : ℚ) * k < (d : ℚ) * ((n : ℚ)+1) := by linarith
    have hk' := lt_of_mul_lt_mul_left hh' (show 0 ≤ (d : ℚ) by positivity)
    exact Nat.le_of_lt_succ (by exact_mod_cast hk')
  have hk_ge : n ≤ k := by
    rw [hk] at hm
    have hlt : n - 1 < k := Nat.lt_of_mul_lt_mul_left hm
    omega
  rw [hk, le_antisymm hk_le hk_ge]

private def cross (S T : Finset V) : ℕ :=
  ∑ x ∈ S, (nbr G T x).card

omit [Fintype V] [DecidableEq V] in
private lemma cross_swap (S T : Finset V) : cross G S T = cross G T S := by
  unfold cross
  simp only [card_eq_sum_ones, nbr, sum_filter]
  rw [sum_comm]
  simp only [G.adj_comm]

omit [Fintype V] [DecidableEq V] in
private lemma cross_const {S T : Finset V} {k : ℕ}
    (h : ∀ x ∈ S, (nbr G T x).card = k) : cross G S T = S.card*k := by
  rw [cross, sum_congr rfl h]
  simp

omit [Fintype V] in
private lemma cross_internal_two {S : Finset V} {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y) : 2 ≤ cross G S S := by
  have hx' : 1 ≤ (nbr G S x).card := card_pos.mpr ⟨y, (mem_nbr G).mpr ⟨hy,hxy⟩⟩
  have hy' : 1 ≤ (nbr G S y).card := card_pos.mpr ⟨x, (mem_nbr G).mpr ⟨hx,hxy.symm⟩⟩
  have h := sum_le_sum_of_subset_of_nonneg
    (show {x,y} ⊆ S from insert_subset hx (singleton_subset_iff.mpr hy))
    (f := fun z => (nbr G S z).card) (fun _ _ _ => Nat.zero_le _)
  simp [hxy.ne] at h
  change _ ≤ cross G S S at h
  omega

omit [DecidableEq V] in
private lemma H_cross (u : V) (i : ℕ) :
    2 * H G u i = (cross G (layer G u i) (layer G u i) : ℚ) := by
  unfold H cross
  push_cast
  ring

omit [DecidableEq V] in
private lemma degree_pos_of_adj {x y : V} (hxy : G.Adj x y) : 0 < G.degree x := by
  rw [← card_neighborFinset_eq_degree]
  exact card_pos.mpr ⟨y, by simpa using hxy⟩

private lemma paths_two (u x : V) :
    paths G u 2 x = (nbr G (layer G u 1) x).card := by
  unfold paths
  rw [sum_congr rfl (fun y hy => paths_one G ((mem_nbr G).mp hy).1)]
  simp

private abbrev NoTriangle := ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj a c → ¬ G.Adj b c

private abbrev CommonUnique :=
  ∀ ⦃a b x y : V⦄, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma layer_two_of_common {a b x : V} (hne : a ≠ b) (hn : ¬ G.Adj a b)
    (hax : G.Adj a x) (hbx : G.Adj b x) : b ∈ layer G a 2 := by
  have h := G.edist_triangle (u := a) (v := x) (w := b)
  rw [edist_eq_one_iff_adj.mpr hax, edist_eq_one_iff_adj.mpr hbx.symm] at h
  have htop : G.edist a b ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) h
  lift G.edist a b to ℕ using htop with n he
  norm_num at h
  have hn₂ : n ≤ 2 := by exact_mod_cast h
  have hn₀ : n ≠ 0 := by
    intro hn
    apply hne
    exact edist_eq_zero_iff.mp (show G.edist a b = 0 by simpa [hn] using he.symm)
  have hn₁ : n ≠ 1 := by
    intro hn'
    apply hn
    exact edist_eq_one_iff_adj.mp (by simpa [hn'] using he.symm)
  exact (mem_layer G).mpr (by rw [← he, show n = 2 by omega])

omit [DecidableEq V] in
private lemma three_loss_small {d r : ℕ} (hd_eq : d = 2*r+1)
    (hm : G.edgeFinset.card = d*(2*r+6*r^2)) :
    oddBound 3 d - G.edgeFinset.card < 2 := by
  have hB : ccjkBound 3 d = (G.edgeFinset.card : ℚ) + d := by
    rw [hm, hd_eq, ccjk_three_odd]
    push_cast
    ring
  rw [odd_three_loss, hB]
  have hpos : 0 < (2 : ℚ)/((d : ℚ)^2+1) := by positivity
  linarith

private lemma large_girth {r d : ℕ} (hr : 2 ≤ r) (hd_eq : d = 2*r+1)
    (hd : ∀ x, G.degree x ≤ d) (hf : ¬ HasFarEdges G 3)
    (hreg : ∀ x, 0 < G.degree x → G.degree x = d)
    (hm : G.edgeFinset.card = d*(2*r+6*r^2)) :
    NoTriangle G ∧ CommonUnique G := by
  have hd₅ : 5 ≤ d := by omega
  have hdq : (5 : ℚ) ≤ d := by exact_mod_cast hd₅
  have hodd : Odd d := ⟨r, by omega⟩
  let K := 1 + oddWeight d
  let A := 1 + ((d : ℚ) - 1)*K
  have hK : (7/5 : ℚ) ≤ K := by dsimp [K]; linarith [oddWeight_ge (show 3 ≤ d by omega)]
  have hA : (3 : ℚ) ≤ A := by
    dsimp [A]
    nlinarith [mul_nonneg (show 0 ≤ (d : ℚ)-1 by linarith) (show 0 ≤ K-7/5 by linarith)]
  have hb {u : V} (hu : G.degree u = d) :
      (2*A-1) * H G u 1 + K * parentLoss G u 1 < 2 := by
    have hh := three_budget G (by omega) hodd hu hd hf
    change _ + (2*A-1) * H G u 1 + A * D G u 1 d +
      (2*K-1) * H G u 2 + K * parentLoss G u 1 ≤ _ at hh
    have hD := mul_nonneg (show 0 ≤ A by linarith) (D_nonneg G u 1 d hd)
    have hH := mul_nonneg (show 0 ≤ 2*K-1 by linarith)
      (show 0 ≤ H G u 2 by unfold H; positivity)
    linarith [three_loss_small G hd_eq hm]
  have htri : NoTriangle G := by
    intro a b c hab hac hbc
    have hb1 : b ∈ layer G a 1 := (mem_layer G).mpr (edist_eq_one_iff_adj.mpr hab)
    have hc1 : c ∈ layer G a 1 := (mem_layer G).mpr (edist_eq_one_iff_adj.mpr hac)
    have hH : 1 ≤ H G a 1 := by
      have hc : (2 : ℚ) ≤ cross G (layer G a 1) (layer G a 1) := by
        exact_mod_cast cross_internal_two G hb1 hc1 hbc
      linarith [H_cross G a 1]
    have hh := hb (hreg a (degree_pos_of_adj G hab))
    have hP := mul_nonneg (show 0 ≤ K by linarith) (parentLoss_nonneg G a 1)
    nlinarith [mul_nonneg (show 0 ≤ 2*A-1 by linarith) (sub_nonneg.mpr hH)]
  refine ⟨htri, ?_⟩
  intro a b x y hab hax hbx hay hby
  by_contra hxy
  have hb2 := layer_two_of_common G hab (fun h => htri hax h hbx.symm) hax hbx
  have hmem {z : V} (haz : G.Adj a z) (hbz : G.Adj b z) : z ∈ nbr G (layer G a 1) b :=
    (mem_nbr G).mpr ⟨(mem_layer G).mpr (edist_eq_one_iff_adj.mpr haz), hbz⟩
  have hc : (2 : ℚ) ≤ (nbr G (layer G a 1) b).card := by
    exact_mod_cast one_lt_card.mpr ⟨x, hmem hax hbx, y, hmem hay hby, hxy⟩
  have hP : 2 ≤ parentLoss G a 1 := by
    unfold parentLoss
    apply le_trans _ (single_le_sum (fun z hz => ?_) hb2)
    · rw [paths_two]
      nlinarith [mul_nonneg (show 0 ≤ (nbr G (layer G a 1) b).card - (2 : ℚ) by linarith)
        (show 0 ≤ (nbr G (layer G a 1) b).card + (1 : ℚ) by positivity)]
    · have h : (1 : ℚ) ≤ (nbr G (layer G a 1) z).card := by exact_mod_cast (parent G hz).card_pos
      exact mul_nonneg (by positivity) (sub_nonneg.mpr h)
  have hh := hb (hreg a (degree_pos_of_adj G hax))
  have hH := mul_nonneg (show 0 ≤ 2*A-1 by linarith)
    (show 0 ≤ H G a 1 by unfold H; positivity)
  nlinarith [mul_nonneg (show 0 ≤ K by linarith) (sub_nonneg.mpr hP)]

omit [DecidableEq V] in
private lemma layer_two_parent_one (hcu : CommonUnique G)
    {u x : V} (hx : x ∈ layer G u 2) :
    (nbr G (layer G u 1) x).card = 1 := by
  apply le_antisymm _ (parent G hx).card_pos
  apply card_le_one.mpr
  intro a ha b hb
  have hne : u ≠ x := by
    intro he
    subst x
    have h := (mem_layer G).mp hx
    simp at h
  exact hcu hne (by simpa [layer_one] using ((mem_nbr G).mp ha).1) ((mem_nbr G).mp ha).2
    (by simpa [layer_one] using ((mem_nbr G).mp hb).1) ((mem_nbr G).mp hb).2

private lemma close_layer_one_parent (u x : V) (hx : x ∈ layer G u 1) :
    nbr G (layer G u 0) x = {u} := by
  have h : G.Adj x u := (edist_eq_one_iff_adj.mp ((mem_layer G).mp hx)).symm
  simp [layer_zero, nbr, h]

omit [DecidableEq V] in
private lemma layer_one_independent (ht : NoTriangle G)
    {u x : V} (hx : x ∈ layer G u 1) : nbr G (layer G u 1) x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hux : G.Adj u x := edist_eq_one_iff_adj.mp ((mem_layer G).mp hx)
  have huy : G.Adj u y := edist_eq_one_iff_adj.mp ((mem_layer G).mp ((mem_nbr G).mp hy).1)
  exact ht hux huy ((mem_nbr G).mp hy).2

omit [DecidableEq V] in
private lemma nbr_outer_eq {u x : V} {i : ℕ} (hx : x ∈ outer G u (i+1)) :
    nbr G (outer G u i) x = G.neighborFinset x := by
  ext y
  simp only [mem_nbr, mem_neighborFinset, and_iff_right_iff_imp]
  intro hxy
  apply (mem_outer G).mpr
  by_contra! hlt
  have hh := dist_step G (u := u) hxy.symm
  lift G.edist u y to ℕ using hlt.ne_top with j hj
  have hle : ((i+1 : ℕ) : ℕ∞) ≤ (j : ℕ∞) + 1 := ((mem_outer G).mp hx).trans hh
  norm_cast at hlt hle
  omega

omit [Fintype V] in
private lemma nbr_card_union {S T : Finset V} (h : Disjoint S T) (x : V) :
    (nbr G (S ∪ T) x).card = (nbr G S x).card + (nbr G T x).card := by
  rw [show nbr G (S ∪ T) x = nbr G S x ∪ nbr G T x from filter_union _ _ _,
    card_union_of_disjoint (show Disjoint (nbr G S x) (nbr G T x) from
      h.mono (filter_subset _ _) (filter_subset _ _))]

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma layer_subset_outer (u : V) (i : ℕ) : layer G u i ⊆ outer G u i :=
  fun _ hx => (mem_outer G).mpr (ge_of_eq ((mem_layer G).mp hx))

private lemma layer_degree_add {u x : V} {i : ℕ} (hx : x ∈ layer G u (i+1)) :
    (nbr G (layer G u i) x).card + (nbr G (layer G u (i+1)) x).card +
      (nbr G (layer G u (i+2)) x).card = G.degree x := by
  have h := congrArg Finset.card (nbr_outer_eq G (layer_subset_outer G u (i+1) hx))
  rw [card_neighborFinset_eq_degree, outer_split G u i,
    nbr_card_union G (layer_outer_disjoint G u i), outer_split G u (i+1),
    nbr_card_union G (layer_outer_disjoint G u (i+1))] at h
  have hn : nbr G (outer G u (i+2)) x = nbr G (layer G u (i+2)) x := by
    ext y
    simp only [mem_nbr]
    exact ⟨fun ⟨hy,hxy⟩ => ⟨next_layer G hx hy hxy,hxy⟩,
      fun ⟨hy,hxy⟩ => ⟨layer_subset_outer G u (i+2) hy,hxy⟩⟩
  rw [hn] at h
  omega

private def farSet (u : V) : Finset V := (outer G u 3).filter (0 < G.degree ·)

omit [DecidableEq V] in
private lemma far_has_outer {u x : V} (hx : x ∈ farSet G u) : x ∈ outer G u 3 :=
  (mem_filter.mp hx).1

omit [DecidableEq V] in
private lemma nbr_far_eq (u x : V) : nbr G (farSet G u) x = nbr G (outer G u 3) x := by
  ext y
  simp only [farSet, mem_nbr, mem_filter]
  exact ⟨fun ⟨⟨hy,_⟩,hxy⟩ => ⟨hy,hxy⟩, fun ⟨hy,hxy⟩ => ⟨⟨hy,degree_pos_of_adj G hxy.symm⟩,hxy⟩⟩

private lemma outer_degree_add {u x : V} (hx : x ∈ farSet G u) :
    (nbr G (layer G u 2) x).card + (nbr G (farSet G u) x).card = G.degree x := by
  rw [nbr_far_eq, ← nbr_card_union G (layer_outer_disjoint G u 2), ← outer_split G u 2,
    nbr_outer_eq G (far_has_outer G hx), card_neighborFinset_eq_degree]

private def rootDirs (u x : V) : Finset V :=
  (nbr G (layer G u 2) x).biUnion (nbr G (layer G u 1))

private lemma mem_rootDirs {u x v : V} :
    v ∈ rootDirs G u x ↔ v ∈ layer G u 1 ∧ ∃ y ∈ layer G u 2, G.Adj v y ∧ G.Adj x y := by
  simp only [rootDirs, mem_biUnion, mem_nbr]
  constructor
  · rintro ⟨y, ⟨hy,hxy⟩, hv, hyv⟩
    exact ⟨hv, y, hy, hyv.symm, hxy⟩
  · rintro ⟨hv, y, hy, hvy, hxy⟩
    exact ⟨y, ⟨hy,hxy⟩, hv, hvy.symm⟩

private lemma rootDirs_card (hcu : CommonUnique G) {u x : V} (hx : x ∈ outer G u 3) :
    (rootDirs G u x).card = (nbr G (layer G u 2) x).card := by
  unfold rootDirs
  rw [card_biUnion]
  · rw [card_eq_sum_ones]
    exact sum_congr rfl (fun y hy => layer_two_parent_one G hcu ((mem_nbr G).mp hy).1)
  · intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have hvx : v ≠ x := by
      intro h
      subst v
      have hh := (mem_outer G).mp hx
      rw [(mem_layer G).mp ((mem_nbr G).mp hv).1] at hh
      norm_num at hh
    exact hab (hcu hvx ((mem_nbr G).mp hv).2.symm ((mem_nbr G).mp ha).2
      ((mem_nbr G).mp hw).2.symm ((mem_nbr G).mp hb).2)

private lemma directions_two_eq (u x : V) :
    directions G u 2 x = nbr G (layer G u 1) x := by
  ext v
  simp [directions]

private lemma rootDirs_cover (hf : ¬ HasFarEdges G 3) {u x y : V}
    (hx : x ∈ outer G u 3) (hy : y ∈ outer G u 3) (hxy : G.Adj x y) :
    rootDirs G u x ∪ rootDirs G u y = layer G u 1 := by
  have he {z : V} (hz : z ∈ outer G u 3) :
      (if z ∈ layer G u 3 then directions G u 3 z else ∅) = rootDirs G u z := by
    by_cases hl : z ∈ layer G u 3
    · rw [ite_eq_left hl, rootDirs]
      change (nbr G (layer G u 2) z).biUnion (directions G u 2) = _
      congr 1
      funext w
      exact directions_two_eq G u w
    · have hh : nbr G (layer G u 2) z = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        exact hl (next_layer G ((mem_nbr G).mp hw).1 hz ((mem_nbr G).mp hw).2.symm)
      simp [hl, rootDirs, hh]
  have hc := outer_direction_cover G hf hx hy hxy
  change G.neighborFinset u ⊆
    (if x ∈ layer G u 3 then directions G u 3 x else ∅) ∪
    (if y ∈ layer G u 3 then directions G u 3 y else ∅) at hc
  rw [he hx, he hy, ← layer_one G u] at hc
  apply Subset.antisymm _ hc
  exact union_subset (fun _ hv => ((mem_rootDirs G).mp hv).1)
    (fun _ hv => ((mem_rootDirs G).mp hv).1)

omit [DecidableEq V] in
private lemma cross_outer_far (u : V) (S : Finset V) :
    cross G (outer G u 3) S = cross G (farSet G u) S := by
  rw [cross_swap G (outer G u 3), cross_swap G (farSet G u)]
  unfold cross
  simp_rw [nbr_far_eq]

omit [DecidableEq V] in
private lemma layer_two_positive {u x : V} (hx : x ∈ layer G u 2) : 0 < G.degree x := by
  obtain ⟨y,hy⟩ := parent G hx
  exact degree_pos_of_adj G ((mem_nbr G).mp hy).2

private lemma first_children {d : ℕ} (ht : NoTriangle G)
    (hreg : ∀ x, 0 < G.degree x → G.degree x = d)
    {u v : V} (hv : v ∈ layer G u 1) :
    (nbr G (layer G u 2) v).card + 1 = d := by
  have hd := layer_degree_add G (i := 0) hv
  rw [close_layer_one_parent G u v hv, layer_one_independent G ht hv,
    card_singleton, card_empty, hreg _ (degree_pos_of_adj G
      (edist_eq_one_iff_adj.mp ((mem_layer G).mp hv)).symm)] at hd
  change 1 + 0 + (nbr G (layer G u 2) v).card = d at hd
  omega

-- Counts of second-layer incidences and of the active vertices and incidences beyond it.
private lemma root_counts {d r : ℕ} (hd_eq : d = 2*r+1)
    (ht : NoTriangle G) (hcu : CommonUnique G)
    (hreg : ∀ x, 0 < G.degree x → G.degree x = d)
    (hm : G.edgeFinset.card = d*(2*r+6*r^2))
    {u : V} (hu : G.degree u = d) :
    let B := layer G u 2
    let U := farSet G u
    U.card + 2 = 8*r^2 ∧
      cross G U B + cross G B B = d*(2*r)^2 ∧
      cross G U U + 2*d = d*(2*r)^2 + cross G B B := by
  let B := layer G u 2
  let U := farSet G u
  have hL1 : (layer G u 1).card = d := by rw [layer_one, card_neighborFinset_eq_degree, hu]
  have hC1 : C G u 1 = d := by
    unfold C
    change (∑ x ∈ layer G u 1, ((nbr G (layer G u 0) x).card : ℚ)) = _
    rw [sum_congr rfl (fun x hx => by rw [close_layer_one_parent G u x hx, card_singleton])]
    simp [hL1]
  have hC2 : C G u 2 = (d : ℚ) * (2*r) := by
    have hc : cross G (layer G u 1) B = d*(2*r) := by
      have hh (v : V) (hv : v ∈ layer G u 1) : (nbr G B v).card = 2*r := by
        change (nbr G (layer G u 2) v).card = 2*r
        have := first_children G ht hreg hv
        omega
      rw [cross_const G hh, hL1]
    rw [cross_swap G] at hc
    have hh : C G u 2 = (cross G B (layer G u 1) : ℚ) := by
      unfold C cross
      push_cast
      rfl
    rw [hh,hc]
    push_cast
    ring
  have hH1 : H G u 1 = 0 := by
    unfold H
    rw [sum_congr rfl (fun x hx => by rw [layer_one_independent G ht hx, card_empty])]
    simp
  have hP : cross G U B + cross G B B = d*(2*r)^2 := by
    have hB : B.card = d*(2*r) := by
      have h₁ := cross_const G (S := B) (fun w hw => layer_two_parent_one G hcu (u := u) hw)
      have h₂ : C G u 2 = (cross G B (layer G u 1) : ℚ) := by
        unfold C cross
        push_cast
        rfl
      rw [h₁, mul_one, hC2] at h₂
      exact_mod_cast h₂.symm
    rw [cross_swap G U B, cross, cross, ← sum_add_distrib]
    calc
      _ = ∑ _x ∈ B, (2*r) := by
        apply sum_congr rfl
        intro x hx
        have h := layer_degree_add G (i := 1) hx
        rw [layer_two_parent_one G hcu hx, hreg x (layer_two_positive G hx)] at h
        have he : nbr G U x = nbr G (layer G u 3) x := by
          rw [nbr_far_eq]
          ext y
          simp only [mem_nbr]
          exact ⟨fun ⟨hy,hxy⟩ => ⟨next_layer G hx hy hxy,hxy⟩,
            fun ⟨hy,hxy⟩ => ⟨layer_subset_outer G u 3 hy,hxy⟩⟩
        rw [he]
        change 1 + (nbr G B x).card + (nbr G (layer G u 3) x).card = d at h
        omega
      _ = _ := by simp [hB]; ring
  have hS : cross G U B + cross G U U = d * U.card := by
    unfold cross
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ U, d := sum_congr rfl fun x hx =>
        (outer_degree_add G hx).trans (hreg x (mem_filter.mp hx).2)
      _ = _ := by simp [mul_comm]
  have hC3 : C G u 3 = (cross G U B : ℚ) := by
    rw [← cross_layer G u 2, ← cross_outer_far G u B]
    unfold cross
    push_cast
    rfl
  have hE : 2 * E G u 3 = (cross G U U : ℚ) := by
    unfold E
    rw [show (∑ x ∈ outer G u 3, ((nbr G (outer G u 3) x).card : ℚ)) =
        (cross G (outer G u 3) (outer G u 3) : ℚ) by unfold cross; push_cast; rfl]
    rw [show 2 * ((cross G (outer G u 3) (outer G u 3) : ℚ) / 2) =
      (cross G (outer G u 3) (outer G u 3) : ℚ) by ring]
    rw [cross_outer_far G]
    have hh : cross G (farSet G u) (outer G u 3) = cross G U U :=
      sum_congr rfl fun x _ => congrArg Finset.card (nbr_far_eq G u x).symm
    rw [hh]
  have he := edge_card G u
  rw [E_step G u 1, E_step G u 2, hC1, hC2, hH1, hC3] at he
  have hI := H_cross G u 2
  change 2 * H G u 2 = (cross G B B : ℚ) at hI
  have hE' : 2 * G.edgeFinset.card = 2*d + 2*d*(2*r) + cross G B B +
      2*cross G U B + cross G U U := by
    have hh : (2 : ℚ) * G.edgeFinset.card = 2*d + 2*d*(2*r) + cross G B B +
        2*cross G U B + cross G U U := by linarith
    exact_mod_cast hh
  rw [hm] at hE'
  have hpoly : 2*(d*(2*r+6*r^2)) =
      2*d*(2*r) + d*(2*r)^2 + d*(8*r^2) := by ring
  have hN : d*(U.card+2) = d*(8*r^2) := by
    rw [Nat.mul_add, show d*2 = 2*d by ring]
    omega
  have hN' : U.card+2 = 8*r^2 := Nat.eq_of_mul_eq_mul_left (by omega) hN
  have hF : cross G U U + 2*d = d*(2*r)^2 + cross G B B := by
    have hh : d*U.card + 2*d = 2*(d*(2*r)^2) := by
      rw [← show d*(U.card+2) = d*U.card+2*d by ring, hN]
      ring
    omega
  exact ⟨hN',hP,hF⟩

private lemma product_gap (a r : ℕ) :
    (0 : ℚ) ≤ ((a : ℚ)-r)*((a : ℚ)-r-1) := by
  by_cases h : a ≤ r
  · have hh : (a : ℚ) ≤ r := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hh : (r : ℚ)+1 ≤ a := by exact_mod_cast Nat.lt_of_not_ge h
    exact mul_nonneg (by linarith) (by linarith)

private lemma product_gap_eq {a r : ℕ} (h : ((a : ℚ)-r)*((a : ℚ)-r-1) = 0) :
    a = r ∨ a = r+1 := by
  rcases mul_eq_zero.mp h with h | h
  · left
    exact_mod_cast (show (a : ℚ) = (r : ℚ) by linarith)
  · right
    exact_mod_cast (show (a : ℚ) = (r : ℚ)+1 by linarith)

private lemma root_tight {d r : ℕ} (hd_eq : d = 2*r+1)
    (hf : ¬ HasFarEdges G 3) (hcu : CommonUnique G)
    (hreg : ∀ x, 0 < G.degree x → G.degree x = d)
    {u : V} (hu : G.degree u = d)
    (hN : (farSet G u).card + 2 = 8*r^2)
    (hF : cross G (farSet G u) (farSet G u) + 2*d =
      d*(2*r)^2 + cross G (layer G u 2) (layer G u 2)) :
    let B := layer G u 2
    let U := farSet G u
    cross G B B ≤ 2 ∧
      (cross G B B = 2 →
        (∀ x ∈ U, (rootDirs G u x).card = r ∨ (rootDirs G u x).card = r+1) ∧
        ∀ x ∈ U, ∀ y ∈ nbr G U x, Disjoint (rootDirs G u x) (rootDirs G u y)) := by
  let B := layer G u 2
  let U := farSet G u
  let a (x : V) := (rootDirs G u x).card
  let b (x : V) := (nbr G U x).card
  have hdq : (d : ℚ) = 2*(r : ℚ)+1 := by exact_mod_cast hd_eq
  have hde : (0 : ℚ) < d := by rw [hdq]; positivity
  have hA : (layer G u 1).card = d := by rw [layer_one,card_neighborFinset_eq_degree,hu]
  have hsum (x : V) (hx : x ∈ U) : a x + b x = d := by
    dsimp [a,b]
    rw [rootDirs_card G hcu (far_has_outer G hx), outer_degree_add G hx]
    exact hreg _ (mem_filter.mp hx).2
  have hedge (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ nbr G U x) : d ≤ a x + a y := by
    obtain ⟨hy',hxy⟩ := (mem_nbr G).mp hy
    have he := rootDirs_cover G hf (far_has_outer G hx) (far_has_outer G hy') hxy
    rw [← hA, ← he]
    exact card_union_le _ _
  let gap (x : V) : ℚ := (r : ℚ)*((r : ℚ)+1) - (a x : ℚ)*b x
  let loss (x y : V) : ℚ := (a x : ℚ)+a y-d
  have hg (x : V) (hx : x ∈ U) : gap x = ((a x : ℚ)-r)*((a x : ℚ)-r-1) := by
    have hc : (a x : ℚ)+b x = d := by exact_mod_cast hsum x hx
    dsimp [gap]
    rw [show (b x : ℚ) = 2*(r : ℚ)+1-a x by linarith]
    ring
  have hg' (x : V) (hx : x ∈ U) : 0 ≤ gap x := by rw [hg x hx]; exact product_gap (a x) r
  have hl (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ nbr G U x) : 0 ≤ loss x y := by
    have hh : (d : ℚ) ≤ (a x : ℚ)+a y := by exact_mod_cast hedge x hx y hy
    dsimp [loss]
    linarith
  have hbalance :
      2 * (∑ x ∈ U, gap x) + (∑ x ∈ U, ∑ y ∈ nbr G U x, loss x y) =
        2 * (U.card : ℚ)*r*((r : ℚ)+1) - (d : ℚ)*cross G U U := by
    have hswap := swap_sum G U U (fun _ y => (a y : ℚ))
    change (∑ x ∈ U, ∑ y ∈ nbr G U x, (a y : ℚ)) = _ at hswap
    have hcross : (∑ x ∈ U, ((nbr G U x).card : ℚ) * d) = (d : ℚ)*cross G U U := by
      simp only [cross, Nat.cast_sum, mul_comm (d : ℚ), sum_mul]
    simp only [gap, loss, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
    rw [hswap]
    simp only [sum_const, nsmul_eq_mul]
    rw [hcross]
    dsimp [b]
    simp only [mul_comm (a _ : ℚ)]
    ring
  have heq : 2 * (U.card : ℚ)*r*((r : ℚ)+1) - (d : ℚ)*cross G U U =
      (d : ℚ)*(2-cross G B B) := by
    have hN' : (U.card : ℚ) + 2 = 8*(r : ℚ)^2 := by exact_mod_cast hN
    have hF' : (cross G U U : ℚ) + 2*d = (d : ℚ)*(2*(r : ℚ))^2 + cross G B B := by
      exact_mod_cast hF
    rw [show (U.card : ℚ) = 8*(r : ℚ)^2-2 by linarith,
      show (cross G U U : ℚ) = (d : ℚ)*(2*(r : ℚ))^2 + cross G B B - 2*d by linarith,
      hdq]
    ring
  have hgs : 0 ≤ ∑ x ∈ U, gap x := sum_nonneg hg'
  have hls : 0 ≤ ∑ x ∈ U, ∑ y ∈ nbr G U x, loss x y :=
    sum_nonneg fun x hx => sum_nonneg (hl x hx)
  have hJ : cross G B B ≤ 2 := by
    have hh : 0 ≤ (d : ℚ)*(2-cross G B B) := by linarith
    have hh' : (cross G B B : ℚ) ≤ 2 := sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hde).mp hh)
    exact_mod_cast hh'
  refine ⟨hJ, fun hJ' => ⟨?_, ?_⟩⟩
  · intro x hx
    have hh : (cross G B B : ℚ) = 2 := by exact_mod_cast hJ'
    rw [hh, sub_self, mul_zero] at heq
    have hx' := single_le_sum hg' hx
    have hg0 : gap x = 0 := by linarith [hg' x hx]
    rw [hg x hx] at hg0
    exact product_gap_eq hg0
  · intro x hx y hy
    have hh : (cross G B B : ℚ) = 2 := by exact_mod_cast hJ'
    rw [hh, sub_self, mul_zero] at heq
    have hs := single_le_sum
      (fun z hz => sum_nonneg (hl z hz)) hx
    have hsy := single_le_sum (hl x hx) hy
    have hl0 : loss x y = 0 := by linarith [hl x hx y hy]
    have hcards : a x + a y = d := by
      have hh' : (a x : ℚ)+a y = d := by dsimp [loss] at hl0; linarith
      exact_mod_cast hh'
    apply card_union_eq_card_add_card.mp
    rw [rootDirs_cover G hf (far_has_outer G hx) (far_has_outer G ((mem_nbr G).mp hy).1)
      ((mem_nbr G).mp hy).2, hA]
    exact hcards.symm

omit [Fintype V] [DecidableEq V] in
private lemma nbr_eq_of_closed {U T : Finset V} {x : V} (hT : T ⊆ U)
    (hx : nbr G U x ⊆ T) : nbr G T x = nbr G U x := by
  ext y
  simp only [mem_nbr]
  exact ⟨fun ⟨hy,hxy⟩ => ⟨hT hy,hxy⟩, fun ⟨hy,hxy⟩ =>
    ⟨hx ((mem_nbr G).mpr ⟨hy,hxy⟩),hxy⟩⟩

omit [Fintype V] [DecidableEq V] in
private lemma cross_closed {U S T : Finset V} {k : ℕ} (hT : T ⊆ U)
    (hdeg : ∀ x ∈ S, (nbr G U x).card = k)
    (hST : ∀ x ∈ S, nbr G U x ⊆ T) : cross G S T = S.card*k :=
  cross_const G fun x hx => (congrArg Finset.card (nbr_eq_of_closed G hT (hST x hx))).trans
    (hdeg x hx)

private lemma rootDirs_complement (hf : ¬ HasFarEdges G 3)
    {u x y : V} (hx : x ∈ farSet G u) (hy : y ∈ nbr G (farSet G u) x)
    (hdis : Disjoint (rootDirs G u x) (rootDirs G u y)) :
    rootDirs G u y = layer G u 1 \ rootDirs G u x := by
  have hc := rootDirs_cover G hf (far_has_outer G hx) (far_has_outer G ((mem_nbr G).mp hy).1)
    ((mem_nbr G).mp hy).2
  ext v
  rw [mem_sdiff, ← hc, mem_union]
  have hd (hv : v ∈ rootDirs G u x) : v ∉ rootDirs G u y :=
    fun hw => Finset.disjoint_left.mp hdis hv hw
  tauto

private lemma outer_direction_degree {d : ℕ} (hcu : CommonUnique G)
    (hreg : ∀ x, 0 < G.degree x → G.degree x = d)
    {u x : V} (hx : x ∈ farSet G u) :
    (rootDirs G u x).card + (nbr G (farSet G u) x).card = d := by
  rw [rootDirs_card G hcu (far_has_outer G hx), outer_degree_add G hx]
  exact hreg _ (mem_filter.mp hx).2

private lemma rootDirs_no_internal {d : ℕ} (ht : NoTriangle G)
    (hreg : ∀ x, 0 < G.degree x → G.degree x = d)
    (hno : ∀ u, G.degree u = d → ∀ x ∈ layer G u 2, ∀ y ∈ layer G u 2, ¬ G.Adj x y)
    {u x y : V} (hx : x ∈ farSet G u) (hy : y ∈ nbr G (farSet G u) x) :
    Disjoint (rootDirs G u x) (rootDirs G u y) := by
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨hv₁, a, _, hva, hxa⟩ := (mem_rootDirs G).mp hv
  obtain ⟨_, b, _, hvb, hyb⟩ := (mem_rootDirs G).mp hv'
  have hl {z w : V} (hz : z ∈ farSet G u) (hvw : G.Adj v w) (hzw : G.Adj z w) :
      z ∈ layer G v 2 := by
    apply layer_two_of_common G _ (fun h => ht hvw h hzw.symm) hvw hzw
    intro he
    subst z
    have hh := (mem_outer G).mp (far_has_outer G hz)
    rw [(mem_layer G).mp hv₁] at hh
    norm_num at hh
  exact hno v (hreg _ (degree_pos_of_adj G hva)) x (hl hx hva hxa)
    y (hl ((mem_nbr G).mp hy).1 hvb hyb) ((mem_nbr G).mp hy).2

private lemma zero_internal_impossible {d r : ℕ} (hd_eq : d = 2*r+1)
    (hf : ¬ HasFarEdges G 3) (ht : NoTriangle G) (hcu : CommonUnique G)
    (hreg : ∀ x, 0 < G.degree x → G.degree x = d)
    (hno : ∀ u, G.degree u = d → ∀ x ∈ layer G u 2, ∀ y ∈ layer G u 2, ¬ G.Adj x y)
    {u : V} (hu : G.degree u = d)
    (hF : cross G (farSet G u) (farSet G u) + 2*d =
      d*(2*r)^2 + cross G (layer G u 2) (layer G u 2)) : False := by
  classical
  let U := farSet G u
  let a (x : V) := (rootDirs G u x).card
  let O := U.filter (fun x => ¬ Even (a x))
  let P := U.filter (fun x => Even (a x))
  have hsum (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ nbr G U x) :
      a x+a y = d := by
    have hc := card_union_of_disjoint (rootDirs_no_internal G ht hreg hno hx hy)
    rw [rootDirs_cover G hf (far_has_outer G hx) (far_has_outer G ((mem_nbr G).mp hy).1)
      ((mem_nbr G).mp hy).2, layer_one, card_neighborFinset_eq_degree, hu] at hc
    exact hc.symm
  have hop (x : V) (hx : x ∈ O) : nbr G U x ⊆ P := by
    intro y hy
    refine mem_filter.mpr ⟨((mem_nbr G).mp hy).1, ?_⟩
    have ho := Nat.not_even_iff_odd.mp (mem_filter.mp hx).2
    obtain ⟨k,hk⟩ := ho
    have hs := hsum x (mem_filter.mp hx).1 y hy
    exact ⟨r-k, by omega⟩
  have hpo (x : V) (hx : x ∈ P) : nbr G U x ⊆ O := by
    intro y hy
    refine mem_filter.mpr ⟨((mem_nbr G).mp hy).1, ?_⟩
    obtain ⟨k,hk⟩ := (mem_filter.mp hx).2
    have hs := hsum x (mem_filter.mp hx).1 y hy
    rintro ⟨l,hl⟩
    omega
  have hdeg : 2 ∣ cross G O P := by
    apply dvd_sum
    intro x hx
    rw [nbr_eq_of_closed G (filter_subset _ _) (hop x hx)]
    have hd := outer_direction_degree G hcu hreg (mem_filter.mp hx).1
    change a x + (nbr G U x).card = d at hd
    obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp (mem_filter.mp hx).2
    exact ⟨r-k, by omega⟩
  have hup : U = O ∪ P := by
    ext x
    simp only [O,P,mem_union,mem_filter]
    tauto
  have hdis : Disjoint O P :=
    Finset.disjoint_left.mpr fun _ hx hy => (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have he : cross G U U = 2*cross G O P := by
    have h₁ : cross G O U = cross G O P := by
      unfold cross
      exact sum_congr rfl fun x hx => congrArg Finset.card
        (nbr_eq_of_closed G (filter_subset _ _) (hop x hx)).symm
    have h₂ : cross G P U = cross G P O := by
      unfold cross
      exact sum_congr rfl fun x hx => congrArg Finset.card
        (nbr_eq_of_closed G (filter_subset _ _) (hpo x hx)).symm
    have h₃ : cross G U U = cross G O U + cross G P U := by
      unfold cross
      exact (congrArg (fun S => ∑ x ∈ S, (nbr G U x).card) hup).trans (sum_union hdis)
    rw [h₃,h₁,h₂,cross_swap G P O]
    omega
  have hJ : cross G (layer G u 2) (layer G u 2) = 0 := by
    unfold cross
    apply sum_eq_zero
    intro x hx
    rw [card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun y hy =>
      hno u hu x hx y ((mem_nbr G).mp hy).1 ((mem_nbr G).mp hy).2
  change cross G U U + 2*d = d*(2*r)^2 + _ at hF
  rw [he, hJ, add_zero] at hF
  obtain ⟨k,hk⟩ := hdeg
  rw [hk, show d*(2*r)^2 = 4*(d*r^2) by ring] at hF
  omega

private lemma tight_direction_count {d r : ℕ} (hd_eq : d = 2*r+1)
    (ht : NoTriangle G) (hcu : CommonUnique G)
    (hreg : ∀ x, 0 < G.degree x → G.degree x = d)
    {u v : V} (hv : v ∈ layer G u 1)
    (hJ : cross G (layer G u 2) (layer G u 2) = 2) :
    let W := (farSet G u).filter (fun x => v ∈ rootDirs G u x)
    W.card ≤ 4*r^2 ∧ 4*r^2 ≤ W.card+1 := by
  let B := layer G u 2
  let U := farSet G u
  let T := nbr G B v
  let W := U.filter (fun x => v ∈ rootDirs G u x)
  let f (w : V) := (nbr G B w).card
  have hT : T.card = 2*r := by
    change (nbr G (layer G u 2) v).card = _
    have := first_children G ht hreg hv
    omega
  have hsub : T ⊆ B := filter_subset _ _
  change (∑ w ∈ B, f w) = 2 at hJ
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
  obtain ⟨w,hw,z,hz,hwz⟩ := hedge
  have hout : ∃ q ∈ B, q ∉ T ∧ 1 ≤ f q := by
    by_cases hwt : w ∈ T
    · refine ⟨z,hz,?_,card_pos.mpr ⟨w,(mem_nbr G).mpr ⟨hw,hwz.symm⟩⟩⟩
      intro hzt
      exact ht ((mem_nbr G).mp hwt).2 ((mem_nbr G).mp hzt).2 hwz
    · exact ⟨w,hw,hwt,card_pos.mpr ⟨z,(mem_nbr G).mpr ⟨hz,hwz⟩⟩⟩
  obtain ⟨q,hq,hnq,hfq⟩ := hout
  have hs : (∑ w ∈ T, f w) ≤ 1 := by
    have hh := sum_le_sum_of_subset_of_nonneg
      (show T ⊆ B.erase q from fun x hx => mem_erase.mpr
        ⟨fun he => hnq (he ▸ hx), hsub hx⟩) (f := f) (fun _ _ _ => Nat.zero_le _)
    have he := sum_erase_add B f hq
    omega
  have hP : cross G T U + (∑ w ∈ T, f w) = 4*r^2 := by
    simp only [cross, ← sum_add_distrib]
    calc
      _ = ∑ _x ∈ T, (2*r) := by
        apply sum_congr rfl
        intro x hx
        have hxB : x ∈ layer G u 2 := hsub hx
        have he := layer_degree_add G (i := 1) hxB
        rw [layer_two_parent_one G hcu hxB, hreg x (layer_two_positive G hxB)] at he
        have hn : nbr G U x = nbr G (layer G u 3) x := by
          rw [nbr_far_eq]
          ext y
          simp only [mem_nbr]
          exact ⟨fun ⟨hy,hxy⟩ => ⟨next_layer G hxB hy hxy,hxy⟩,
            fun ⟨hy,hxy⟩ => ⟨layer_subset_outer G u 3 hy,hxy⟩⟩
        rw [hn]
        change 1 + f x + (nbr G (layer G u 3) x).card = d at he
        omega
      _ = _ := by simp [hT]; ring
  have hW : W.card = cross G U T := by
    rw [card_eq_sum_ones, sum_filter]
    apply sum_congr rfl
    intro x hx
    have hvx : v ≠ x := by
      intro he
      subst x
      have hh := (mem_outer G).mp (far_has_outer G hx)
      rw [(mem_layer G).mp hv] at hh
      norm_num at hh
    have hmem : v ∈ rootDirs G u x ↔ (nbr G T x).Nonempty := by
      constructor
      · rintro h
        obtain ⟨_,y,hy,hvy,hxy⟩ := (mem_rootDirs G).mp h
        exact ⟨y,(mem_nbr G).mpr ⟨(mem_nbr G).mpr ⟨hy,hvy⟩,hxy⟩⟩
      · rintro ⟨y,hy⟩
        obtain ⟨hy',hxy⟩ := (mem_nbr G).mp hy
        obtain ⟨hyB,hvy⟩ := (mem_nbr G).mp hy'
        exact (mem_rootDirs G).mpr ⟨hv,y,hyB,hvy,hxy⟩
    by_cases hv' : v ∈ rootDirs G u x
    · obtain ⟨y,hy⟩ := hmem.mp hv'
      rw [ite_eq_left hv', eq_comm, card_eq_one]
      refine ⟨y,eq_singleton_iff_unique_mem.mpr ⟨hy,?_⟩⟩
      intro z hz'
      exact hcu hvx ((mem_nbr G).mp ((mem_nbr G).mp hz').1).2 ((mem_nbr G).mp hz').2
        ((mem_nbr G).mp ((mem_nbr G).mp hy).1).2 ((mem_nbr G).mp hy).2
    · rw [ite_eq_right hv',eq_comm,card_eq_zero]
      exact eq_empty_iff_forall_notMem.mpr fun y hy => hv' (hmem.mpr ⟨y,hy⟩)
  rw [cross_swap G U T] at hW
  change W.card ≤ 4*r^2 ∧ 4*r^2 ≤ W.card+1
  omega

-- Distinct neighbors of x cannot lead to the same vertex other than x in two steps.
omit [Fintype V] in
private lemma two_step_class_bound (hcu : CommonUnique G) {U S : Finset V} {x : V} {r : ℕ}
    (hr : 1 ≤ r) (hx : x ∈ S) (hd : (nbr G U x).card = r+1)
    (hdeg : ∀ y ∈ nbr G U x, (nbr G U y).card = r)
    (hclosed : ∀ y ∈ nbr G U x, nbr G U y ⊆ S) (hxU : x ∈ U) :
    r^2 ≤ S.card := by
  let N := nbr G U x
  let M (y : V) := (nbr G U y).erase x
  have hpair : (N : Set V).PairwiseDisjoint M := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    obtain ⟨hzx,hza⟩ := mem_erase.mp hza
    have hxb := ((mem_nbr G).mp hb).2
    have hxa := ((mem_nbr G).mp ha).2
    have hza' := ((mem_nbr G).mp hza).2
    have hzb' := ((mem_nbr G).mp (mem_erase.mp hzb).2).2
    exact hzx (hcu hab hza' hzb' hxa.symm hxb.symm)
  have hsum : (N.biUnion M).card = (r+1)*(r-1) := by
    rw [card_biUnion hpair]
    have hm (y : V) (hy : y ∈ N) : (M y).card = r-1 := by
      unfold M
      rw [card_erase_of_mem ((mem_nbr G).mpr ⟨hxU,((mem_nbr G).mp hy).2.symm⟩), hdeg y hy]
    rw [sum_congr rfl hm]
    simp [N,hd]
  have hxs : x ∉ N.biUnion M := by
    intro h
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp h
    exact (mem_erase.mp hy).1 rfl
  have hsub : insert x (N.biUnion M) ⊆ S := by
    apply insert_subset hx
    intro z hz
    obtain ⟨y,hy,hzy⟩ := mem_biUnion.mp hz
    exact hclosed y hy (mem_erase.mp hzy).2
  have hc := card_le_card hsub
  rw [card_insert_of_notMem hxs, hsum] at hc
  have hp : (r+1)*(r-1)+1 = r^2 := by
    have h := congrArg ((r+1)*·) (Nat.sub_add_cancel hr)
    rw [Nat.mul_add, mul_one] at h
    have hh : (r+1)*r = r^2+r := by ring
    omega
  simpa only [hp] using hc

private lemma one_internal_impossible {d r : ℕ} (hr : 2 ≤ r) (hd_eq : d = 2*r+1)
    (hf : ¬ HasFarEdges G 3) (ht : NoTriangle G) (hcu : CommonUnique G)
    (hreg : ∀ x, 0 < G.degree x → G.degree x = d)
    {u : V} (hu : G.degree u = d) (hN : (farSet G u).card+2 = 8*r^2)
    (hJ : cross G (layer G u 2) (layer G u 2) = 2)
    (htype : ∀ x ∈ farSet G u, (rootDirs G u x).card = r ∨ (rootDirs G u x).card = r+1)
    (hdis : ∀ x ∈ farSet G u, ∀ y ∈ nbr G (farSet G u) x,
      Disjoint (rootDirs G u x) (rootDirs G u y)) : False := by
  let A := layer G u 1
  let U := farSet G u
  let D := rootDirs G u
  let X := U.filter (fun x => (D x).card = r)
  let Y := U.filter (fun x => (D x).card = r+1)
  have hA : A.card = d := by rw [show A = layer G u 1 from rfl, layer_one, card_neighborFinset_eq_degree, hu]
  have hX : X ⊆ U := filter_subset _ _
  have hY : Y ⊆ U := filter_subset _ _
  have hdx (x : V) (hx : x ∈ X) : (nbr G U x).card = r+1 := by
    have hh := outer_direction_degree G hcu hreg (hX hx)
    change (D x).card + (nbr G U x).card = d at hh
    have he : (D x).card = r := (mem_filter.mp hx).2
    omega
  have hdy (y : V) (hy : y ∈ Y) : (nbr G U y).card = r := by
    have hh := outer_direction_degree G hcu hreg (hY hy)
    change (D y).card + (nbr G U y).card = d at hh
    have he : (D y).card = r+1 := (mem_filter.mp hy).2
    omega
  have hsubset (x : V) : D x ⊆ A := fun _ hv => ((mem_rootDirs G).mp hv).1
  have hcomp (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ nbr G U x) :
      D y = A \ D x := rootDirs_complement G hf hx hy (hdis x hx y hy)
  have hsum (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ nbr G U x) :
      (D x).card + (D y).card = d := by
    have hh := card_union_of_disjoint (hdis x hx y hy)
    rw [rootDirs_cover G hf (far_has_outer G hx)
      (far_has_outer G ((mem_nbr G).mp hy).1) ((mem_nbr G).mp hy).2] at hh
    exact hh.symm.trans hA
  have hstepX (x : V) (hx : x ∈ X) : nbr G U x ⊆ Y := by
    intro y hy
    have hh := hsum x (hX hx) y hy
    have he : (D x).card = r := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨((mem_nbr G).mp hy).1,by omega⟩
  have hstepY (y : V) (hy : y ∈ Y) : nbr G U y ⊆ X := by
    intro x hx
    have hh := hsum y (hY hy) x hx
    have he : (D y).card = r+1 := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨((mem_nbr G).mp hx).1,by omega⟩
  have hbalance {S T : Finset V} (hS : S ⊆ X) (hT : T ⊆ Y)
      (hST : ∀ x ∈ S, nbr G U x ⊆ T)
      (hTS : ∀ y ∈ T, nbr G U y ⊆ S) : S.card*(r+1) = T.card*r := by
    rw [← cross_closed G (hT.trans hY) (fun x hx => hdx x (hS hx)) hST,
      cross_swap G S T, cross_closed G (hS.trans hX) (fun y hy => hdy y (hT hy)) hTS]
  have hYcard : Y.card+2 = 4*r^2+2*r := by
    have he : X ∪ Y = U := by
      apply Subset.antisymm (union_subset hX hY)
      intro x hx
      exact (htype x hx).elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
        (fun h => mem_union_right _ (mem_filter.mpr ⟨hx,h⟩))
    have hXY : Disjoint X Y := Finset.disjoint_left.mpr fun z hz hz' => by
      have h₁ : (D z).card = r := (mem_filter.mp hz).2
      have h₂ : (D z).card = r+1 := (mem_filter.mp hz').2
      omega
    have hcards := card_union_of_disjoint hXY
    rw [he] at hcards
    have hn : X.card+Y.card+2 = 8*r^2 := by rw [← hcards]; exact hN
    have hb := hbalance (Subset.rfl : X ⊆ X) (Subset.rfl : Y ⊆ Y) hstepX hstepY
    apply Nat.eq_of_mul_eq_mul_left (show 0 < d by omega)
    calc
      d*(Y.card+2) = (r+1)*(X.card+Y.card+2)+2*r := by
        rw [hd_eq]
        nlinarith only [hb]
      _ = d*(4*r^2+2*r) := by rw [hn,hd_eq]; ring
  have hlarge (x : V) (hx : x ∈ X) : r^2 ≤ (X.filter (fun z => D z = D x)).card := by
    let S := X.filter (fun z => D z = D x)
    have hxs : x ∈ S := mem_filter.mpr ⟨hx,rfl⟩
    have hn (y : V) (hy : y ∈ nbr G U x) : y ∈ Y := hstepX x hx hy
    apply two_step_class_bound G hcu (by omega) hxs (hdx x hx)
      (fun y hy => hdy y (hn y hy)) _ (hX hx)
    intro y hy z hz
    refine mem_filter.mpr ⟨hstepY y (hn y hy) hz, ?_⟩
    rw [hcomp y (hY (hn y hy)) z hz,hcomp x (hX hx) y hy]
    ext v
    simp only [mem_sdiff]
    have hv := @hsubset x v
    tauto
  have hsmall (v : V) (hv : v ∈ A) :
      let S := X.filter (fun x => v ∈ D x)
      0 < S.card ∧ S.card < 2*r^2 := by
    let S := X.filter (fun x => v ∈ D x)
    let T := Y.filter (fun y => v ∉ D y)
    let R := Y.filter (fun y => v ∈ D y)
    let W := U.filter (fun x => v ∈ D x)
    have hS : S ⊆ X := filter_subset _ _
    have hT : T ⊆ Y := filter_subset _ _
    have hST (x : V) (hx : x ∈ S) : nbr G U x ⊆ T := by
      intro y hy
      refine mem_filter.mpr ⟨hstepX x (hS hx) hy, ?_⟩
      rw [hcomp x (hX (hS hx)) y hy,mem_sdiff]
      exact fun h => h.2 (mem_filter.mp hx).2
    have hTS (y : V) (hy : y ∈ T) : nbr G U y ⊆ S := by
      intro x hx
      refine mem_filter.mpr ⟨hstepY y (hT hy) hx, ?_⟩
      rw [hcomp y (hY (hT hy)) x hx,mem_sdiff]
      exact ⟨hv,(mem_filter.mp hy).2⟩
    have hb := hbalance hS hT hST hTS
    have hRT : R.card+T.card = Y.card := by
      simpa only [card_eq_sum_ones] using
        (sum_filter_add_sum_filter_not Y (fun y => v ∈ D y) (fun _ => (1 : ℕ)))
    have hW : S.card+R.card = W.card := by
      have he : S ∪ R = W := by
        ext z
        simp only [S,R,W,X,Y,mem_union,mem_filter]
        exact ⟨by tauto, fun ⟨hz,hv'⟩ => (htype z hz).elim
          (fun h => Or.inl ⟨⟨hz,h⟩,hv'⟩) (fun h => Or.inr ⟨⟨hz,h⟩,hv'⟩)⟩
      have hsr : Disjoint S R := Finset.disjoint_left.mpr fun z hz hz' => by
        have h₁ : (D z).card = r := (mem_filter.mp (hS hz)).2
        have h₂ : (D z).card = r+1 := (mem_filter.mp (mem_filter.mp hz').1).2
        omega
      rw [← card_union_of_disjoint hsr,he]
    have hbalance' : S.card + r*W.card = r*Y.card := by
      rw [← hW, ← hRT]
      nlinarith only [hb]
    obtain ⟨hl,hh⟩ := tight_direction_count G hd_eq ht hcu hreg hv hJ
    change W.card ≤ 4*r^2 at hl
    change 4*r^2 ≤ W.card+1 at hh
    have hpos : 0 < r := by omega
    have hm₁ : r*W.card < r*Y.card := Nat.mul_lt_mul_of_pos_left (by omega) hpos
    have hm₂ : r*Y.card ≤ r*(W.card+(2*r-1)) := Nat.mul_le_mul_left r (by omega)
    rw [Nat.mul_add] at hm₂
    have hm₃ : r*(2*r-1) < 2*r^2 := by
      rw [show 2*r^2 = r*(2*r) by ring]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
    change 0 < S.card ∧ S.card < 2*r^2
    omega
  let F := X.image D
  have hF : F.biUnion id = A := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨S,hS,hvS⟩ := mem_biUnion.mp hv
      obtain ⟨x,_,rfl⟩ := mem_image.mp hS
      exact hsubset x hvS
    · intro v hv
      obtain ⟨x,hx⟩ := card_pos.mp (hsmall v hv).1
      obtain ⟨hx',hv'⟩ := mem_filter.mp hx
      exact mem_biUnion.mpr ⟨D x,mem_image.mpr ⟨x,hx',rfl⟩,hv'⟩
  have hpair : (F : Set (Finset V)).PairwiseDisjoint id := by
    intro S hS T hT hne
    apply Finset.disjoint_left.mpr
    intro v hvS hvT
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hT
    let P := X.filter (fun z => D z = D x)
    let Q := X.filter (fun z => D z = D y)
    have hp : r^2 ≤ P.card := hlarge x hx
    have hq : r^2 ≤ Q.card := hlarge y hy
    have hpq : Disjoint P Q := Finset.disjoint_left.mpr fun z hz hz' =>
      hne ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hz').2)
    have hsub : P ∪ Q ⊆ X.filter (fun x => v ∈ D x) := by
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · obtain ⟨hz',he⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hz',he.symm ▸ hvS⟩
      · obtain ⟨hz',he⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hz',he.symm ▸ hvT⟩
    have hle := (card_le_card hsub).trans_lt (hsmall v (hsubset x hvS)).2
    rw [card_union_of_disjoint hpq] at hle
    omega
  have hcard : A.card = F.card*r := by
    rw [← hF, card_biUnion hpair]
    calc
      _ = ∑ _S ∈ F, r := by
        apply sum_congr rfl
        intro S hS
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
        exact (mem_filter.mp hx).2
      _ = _ := by simp
  have hdvd : r ∣ 2*r+1 := ⟨F.card, by rw [← hd_eq, ← hA, hcard]; ac_rfl⟩
  have htwo : r ∣ 2*r := ⟨2, by ac_rfl⟩
  have hone := Nat.dvd_sub hdvd htwo
  have he : r ∣ 1 := by simpa using hone
  have := Nat.dvd_one.mp he
  omega

private lemma graph_odd_two_degrees {r d : ℕ} (hr : 2 ≤ r) (hd_eq : d = 2*r+1)
    (hd : ∀ x, G.degree x ≤ d) (hf : ¬ HasFarEdges G 3) :
    G.edgeFinset.card ≤ d*(2*r+6*r^2-1) := by
  by_contra! hm
  obtain ⟨hreg,he⟩ := large_regular G hr hd_eq hd hf hm
  obtain ⟨ht,hcu⟩ := large_girth G hr hd_eq hd hf hreg he
  have hcounts {u : V} (hu : G.degree u = d) := root_counts G hd_eq ht hcu hreg he hu
  have htight {u : V} (hu : G.degree u = d) :=
    root_tight G hd_eq hf hcu hreg hu (hcounts hu).1 (hcounts hu).2.2
  by_cases hp : ∃ u, G.degree u = d ∧ cross G (layer G u 2) (layer G u 2) = 2
  · obtain ⟨u,hu,hJ⟩ := hp
    obtain ⟨htype,hdis⟩ := (htight hu).2 hJ
    exact one_internal_impossible G hr hd_eq hf ht hcu hreg hu (hcounts hu).1 hJ htype hdis
  · have hno (u : V) (hu : G.degree u = d) (x : V) (hx : x ∈ layer G u 2)
        (y : V) (hy : y ∈ layer G u 2) (hxy : G.Adj x y) : False :=
      hp ⟨u,hu,le_antisymm (htight hu).1 (cross_internal_two G hx hy hxy)⟩
    obtain ⟨e,he'⟩ := card_pos.mp (show 0 < G.edgeFinset.card by omega)
    induction e using Sym2.ind with
    | h u v =>
      have huv : G.Adj u v := by simpa using he'
      have hu := hreg u (degree_pos_of_adj G huv)
      exact zero_internal_impossible G hd_eq hf ht hcu hreg hno hu (hcounts hu).2.2

private lemma odd_three_threshold_arithmetic {d r : ℕ} (hr : 2 ≤ r) (hd_eq : d = 2*r+1) :
    1 + d*(2*r+6*r^2-1) = 1 + (d + d*(d-1) + 3*d*(d-1)^2/2) - 2*d := by
  have hq : d-1 = 2*r := by omega
  have hn : 1 ≤ 2*r+6*r^2 := by omega
  have hb : 3*d*(d-1)^2/2 = 6*d*r^2 := by
    rw [hq, show 3*d*(2*r)^2 = (6*d*r^2)*2 by ring]
    exact Nat.mul_div_cancel _ (by decide)
  have hmul := congrArg (d*·) (Nat.sub_add_cancel hn)
  rw [Nat.mul_add,mul_one] at hmul
  have hp : d*(2*r+6*r^2) = d*(2*r)+6*d*r^2 := by ring
  rw [hb,hq]
  omega

/-- At distance three, odd degree at least five permits subtracting two full degrees. -/
theorem h_three_le_odd_two_degrees (d : ℕ) (hodd : Odd d) (hd : 5 ≤ d) :
    h 3 d ≤ 1 + (d + d*(d-1) + 3*d*(d-1)^2/2) - 2*d := by
  obtain ⟨r,hr⟩ := hodd
  have hr₂ : 2 ≤ r := by omega
  rw [← odd_three_threshold_arithmetic hr₂ hr]
  classical
  unfold h
  apply Nat.sInf_le
  intro n G hdeg he
  by_contra hf
  have hdeg' v : G.degree v ≤ d := by
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    exact hdeg v
  have hb := graph_odd_two_degrees G hr₂ hr hdeg' hf
  rw [← coe_edgeFinset, Set.ncard_coe_finset] at he
  omega

#print axioms h_three_le_odd_two_degrees

end
end Erdos934
