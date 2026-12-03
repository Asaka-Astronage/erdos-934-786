import H127Shape
open Finset SimpleGraph
open scoped BigOperators
open private H35c.active_mem H35c.adj_active H35c.count_active H35c.firstLayer H35c.nbr H35c.mem_nbr
  H35c.weighted_swap H35c.directions H35c.directions_cover H35c.cross_swap H35c.cross H35c.outer_degree
  H35c.degree_product H35c.deficit H35c.secondLayer from H35_131c
namespace H127
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev parents (u x : V) := (nb G (B G u) x).card
noncomputable abbrev inside (u x : V) := (nb G (U G u) x).card
noncomputable abbrev directionCount (u x : V) := (dirs G u x).card

noncomputable def loss (u x : V) := 6 - (2*(5-G.degree x) + directionCount G u x * inside G u x)
noncomputable def ordinary (u x : V) : Bool :=
  decide (G.degree x=5 ∧ parents G u x=2 ∧ directionCount G u x=2)

lemma directions_le {u : V} (R : CleanRoot G u) (x : V) :
    directionCount G u x ≤ parents G u x := by
  calc
    _ ≤ ∑ z ∈ nb G (B G u) x, (nb G (A G u) z).card := card_biUnion_le
    _ = _ := by
      rw [sum_congr rfl (fun z hz => R.parent z ((H35c.mem_nbr G).mp hz).1)]
      simp [parents]

lemma loss_eq (hd : ∀ v, G.degree v ≤ 5) (hmin : ∀ v ∈ live G, 4 ≤ G.degree v)
    {u : V} (R : CleanRoot G u) {x : V} (hx : x ∈ U G u) :
    loss G u x + (2*(5-G.degree x) + directionCount G u x * inside G u x) = 6 := by
  apply Nat.sub_add_cancel
  have hle := Nat.mul_le_mul_right (inside G u x) (directions_le G R x)
  have hp := H35c.degree_product (by have := hmin x (mem_filter.mp hx).1; omega : 3 ≤ G.degree x)
    (hd x) (H35c.outer_degree G hx)
  change parents G u x * inside G u x + _ ≤ 6 at hp
  omega

lemma directionCoverage (hf : Admissible G) {u : V} (R : CleanRoot G u) :
    4 * arcs G (U G u) (U G u) ≤
      2 * ∑ x ∈ U G u, directionCount G u x * inside G u x := by
  have h (x : V) (hx : x ∈ U G u) (y : V) (hy : y ∈ nb G (U G u) x) :
      4 ≤ directionCount G u x + directionCount G u y := by
    obtain ⟨hy,hxy⟩ := (H35c.mem_nbr G).mp hy
    have he := H35c.directions_cover G hf hx hy hxy
    have hb := card_union_le (dirs G u x) (dirs G u y)
    change (H35c.directions G u x ∪ H35c.directions G u y).card ≤ _ at hb
    rw [he] at hb
    exact (show (H35c.firstLayer G u).card = 4 from R.deg) ▸ hb
  have hsum := sum_le_sum (fun x hx => sum_le_sum (h x hx))
  simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,H35c.weighted_swap] at hsum
  change (∑ x ∈ U G u, inside G u x * 4) ≤ (∑ x ∈ U G u, inside G u x * directionCount G u x) +
    ∑ x ∈ U G u, inside G u x * directionCount G u x at hsum
  rw [← sum_mul,← two_mul] at hsum
  simpa only [arcs,H35c.cross,inside,Nat.mul_comm] using hsum

lemma lossBudget (hf : Admissible G) (hd : ∀ v, G.degree v ≤ 5)
    (hmin : ∀ v ∈ live G, 4 ≤ G.degree v) {u : V} (R : CleanRoot G u) :
    (∑ x ∈ U G u, loss G u x) + 4*(U G u).card ≤ 2*arcs G (U G u) (B G u) := by
  have h := sum_congr (s₁:=U G u) rfl (fun x hx => loss_eq G hd hmin R hx)
  simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.nsmul_eq_mul] at h
  change (∑ x ∈ U G u, loss G u x) + (2*deficitOn G (U G u) +
    ∑ x ∈ U G u, directionCount G u x * inside G u x) = (U G u).card*6 at h
  have := directionCoverage G hf R
  have := internalDegreeSums G hd u
  omega

lemma exceptionCharge (hd : ∀ v, G.degree v ≤ 5) (hmin : ∀ v ∈ live G, 4 ≤ G.degree v)
    {u : V} (R : CleanRoot G u) {x : V} (hx : x ∈ U G u) :
    (if ordinary G u x then 0 else 1) + 2 ≤ parents G u x + loss G u x + (5-G.degree x) := by
  have hl := loss_eq G hd hmin R hx
  have hp := directions_le G R x
  have hb := H35c.outer_degree G hx
  change parents G u x + inside G u x = G.degree x at hb
  have h4 := hmin x (mem_filter.mp hx).1
  have h5 := hd x
  unfold ordinary
  generalize hg : G.degree x = d at *
  generalize ha : parents G u x = a at *
  generalize ht : directionCount G u x = t at *
  generalize hi : inside G u x = i at *
  have ha5 : a ≤ 5 := by omega
  have ht5 : t ≤ 5 := by omega
  interval_cases a <;> interval_cases t <;> simp_all <;> (try split) <;> omega

lemma ordinaryBound (hf : Admissible G) (hd : ∀ v, G.degree v ≤ 5)
    (hmin : ∀ v ∈ live G, 4 ≤ G.degree v) {u : V} (R : CleanRoot G u) :
    ((U G u).filter (fun x => ordinary G u x)).card + 3*arcs G (U G u) (B G u) +
      deficitOn G (U G u) ≥ 7*(U G u).card := by
  have he := sum_le_sum (fun x hx => exceptionCharge G hd hmin R hx)
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at he
  have hn : (∑ x ∈ U G u, if ordinary G u x then 0 else 1) +
      ((U G u).filter (fun x => ordinary G u x)).card = (U G u).card := by
    rw [card_eq_sum_ones (s := (U G u).filter _),sum_filter,← sum_add_distrib,card_eq_sum_ones (s := U G u)]
    exact sum_congr rfl fun x _ => by split <;> simp_all
  change (∑ x ∈ U G u, if ordinary G u x then 0 else 1) + (U G u).card*2 ≤
    arcs G (U G u) (B G u) + (∑ x ∈ U G u, loss G u x) + deficitOn G (U G u) at he
  have := lossBudget G hf hd hmin R
  omega

end H127
#print axioms H127.ordinaryBound
