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

private lemma outer_edge_cover {u x y : V} {t : ℕ} (ht : 1 ≤ t)
    (hf : ¬ HasFarEdges G t) (hx : x ∈ outer G u t) (hy : y ∈ outer G u t)
    (hxy : G.Adj x y) :
    G.degree u ≤
      (if x ∈ layer G u t then paths G u t x else 0) +
      (if y ∈ layer G u t then paths G u t y else 0) := by
  classical
  let D := fun z => if z ∈ layer G u t then directions G u t z else ∅
  have hD z : (D z).card ≤ if z ∈ layer G u t then paths G u t z else 0 := by
    dsimp only [D]
    split <;> simp_all [directions_card G ht]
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
  have hsub : G.neighborFinset u ⊆ D x ∪ D y := by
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
private lemma W_loss (u : V) (i d : ℕ) :
    W G u (i+2) + 2 * H G u (i+1) + D G u (i+1) d ≤ ((d : ℚ)-1) * W G u (i+1) := by
  rw [show i+2 = (i+1)+1 by omega, W_next]
  unfold H D W
  rw [show ∀ z : ℚ, 2 * (z / 2) = z by intro; ring, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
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
  have hp := (parent G hx).card_pos
  have hpath : (1 : ℚ) ≤ paths G u (i+1) x := by exact_mod_cast paths_pos G hx
  have hd : (R.card : ℚ) + T.card + 1 ≤ G.degree x := by
    exact_mod_cast (show R.card + T.card + 1 ≤ G.degree x by change 0 < S.card at hp; omega)
  have hn : (0 : ℚ) ≤ T.card := by positivity
  change (paths G u (i+1) x : ℚ) * R.card + T.card +
    (paths G u (i+1) x : ℚ) * (d - G.degree x) ≤ _
  nlinarith [mul_nonneg (sub_nonneg.mpr hpath) hn,
    mul_le_mul_of_nonneg_left hd (zero_le_one.trans hpath)]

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

#print axioms h_three_le_odd
#print axioms h_le_odd
#print axioms h_le_ccjk

end
end Erdos934
