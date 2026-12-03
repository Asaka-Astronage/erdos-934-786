import H127BGraph
open Finset SimpleGraph
open scoped BigOperators
open private H35c.weighted_swap H35c.nbr_sum_swap H35c.nbr H35c.mem_nbr H35c.second_degree H35c.second_parent
  H35c.directions_cover H35c.directions H35c.degree_product H35c.cross H35c.outer_degree H35c.active_mem
  H35c.count_active H35c.second_card_le_cross H35c.adj_active from H35_131c
namespace H127
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev extraPaths (u x : V) := ∑ z ∈ nb G (B G u) x, ((common G u z).card-1)
noncomputable abbrev overlap (u x y : V) := (dirs G u x ∩ dirs G u y).card
noncomputable def arcOverlap (u : V) := ∑ x ∈ U G u, ∑ y ∈ nb G (U G u) x, overlap G u x y
noncomputable def pathLoss (u x : V) := 6+4*extraPaths G u x - directionCount G u x * inside G u x

lemma path_count (u x : V) : (∑ z ∈ nb G (B G u) x, (common G u z).card) = parents G u x + extraPaths G u x := by
  unfold parents extraPaths
  rw [card_eq_sum_ones,← sum_add_distrib]
  exact sum_congr rfl fun z hz => by
    have he : 1≤(common G u z).card := H35c.second_parent G ((H35c.mem_nbr G).mp hz).1
    omega

lemma extra_total (hd : ∀ v, G.degree v≤5) (u : V) :
    (∑ x∈U G u,extraPaths G u x) ≤ 3*repeatsAt G u := by
  unfold extraPaths
  rw [H35c.weighted_swap,← repeatSum,mul_sum]
  apply sum_le_sum
  intro z hz
  have h := (H35c.second_degree G (u:=u) (x:=z)).trans (hd z)
  have hp := H35c.second_parent G hz
  change (common G u z).card + (nb G (U G u) z).card ≤ 5 at h
  by_cases e : (common G u z).card≤1
  · simp [Nat.sub_eq_zero_of_le e]
  · exact Nat.mul_le_mul_right _ (by omega : (nb G (U G u) z).card ≤ 3)

lemma overlap_identity (hf : Admissible G) (u : V) :
    (A G u).card * arcs G (U G u) (U G u) + arcOverlap G u =
      2* ∑ x∈U G u,inside G u x * directionCount G u x := by
  have he (x : V) (hx : x∈U G u) (y : V) (hy : y∈nb G (U G u) x) :
      (A G u).card + overlap G u x y=directionCount G u x+directionCount G u y := by
    obtain ⟨hy,hxy⟩ := (H35c.mem_nbr G).mp hy
    have h := card_union_add_card_inter (dirs G u x) (dirs G u y)
    rw [H35c.directions_cover G hf hx hy hxy] at h; exact h
  have h0 := sum_congr (s₁:=U G u) rfl (fun x hx => sum_congr rfl (fun y hy => he x hx y hy))
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,H35c.weighted_swap] at h0
  simpa only [←sum_mul,←two_mul,arcOverlap,arcs,H35c.cross,Nat.mul_comm (A G u).card] using h0

lemma path_loss_eq (hd : ∀ v, G.degree v≤5) {u x : V} (hx : x∈U G u) (h5 : G.degree x=5) :
    pathLoss G u x + directionCount G u x * inside G u x = 6+4*extraPaths G u x := by
  apply Nat.sub_add_cancel
  have hdir : directionCount G u x ≤ parents G u x + extraPaths G u x := (path_count G u x) ▸ card_biUnion_le
  have hdeg := H35c.outer_degree G hx
  change parents G u x + inside G u x=G.degree x at hdeg
  have hprod := H35c.degree_product (by omega : 3≤G.degree x) (hd x) hdeg
  have hm := Nat.mul_le_mul_right (inside G u x) hdir
  rw [Nat.add_mul] at hm
  by_cases h : parents G u x=0
  · have he : nb G (B G u) x=∅ := card_eq_zero.mp h
    simp [extraPaths,he] at hm ⊢
    omega
  · have hq := Nat.mul_le_mul_left (extraPaths G u x) (by omega : inside G u x≤4)
    omega

/-- Oriented edge counts keep the formula valid before any ordering or division by two. -/
lemma path_budget (hf : Admissible G) (hd : ∀ v, G.degree v≤5) (u : V)
    (h5 : ∀ x∈U G u, G.degree x=5) :
    2*(∑ x∈U G u,pathLoss G u x) + arcOverlap G u + (A G u).card * arcs G (U G u) (U G u)
      ≤ 12*(U G u).card + 24*repeatsAt G u := by
  have hs := sum_congr (s₁:=U G u) rfl (fun x hx => path_loss_eq G hd hx (h5 x hx))
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← mul_sum] at hs
  have ho := overlap_identity G hf u
  have hcomm : (∑ x∈U G u,inside G u x * directionCount G u x) = ∑ x∈U G u,directionCount G u x * inside G u x :=
    sum_congr rfl fun _ _ => Nat.mul_comm ..
  rw [hcomm] at ho
  have := extra_total G hd u
  omega

lemma neighbors_indep {u : V} (hz : arcs G (A G u) (A G u)=0) {x y : V}
    (hx : x∈A G u) (hy : y∈A G u) : ¬ G.Adj x y := by
  intro he
  have h1 := single_le_sum (s:=A G u) (f:=fun z => (nb G (A G u) z).card) (fun _ _ => Nat.zero_le _) hx
  have hp : 0<(nb G (A G u) x).card := card_pos.mpr ⟨y,(H35c.mem_nbr G).mpr ⟨hy,he⟩⟩
  change _≤arcs G _ _ at h1; omega

/-- Local bounds at the sole low vertex, its neighbors, and other vertices of a 51-point candidate. -/
lemma budgets51 (hf : Admissible G) (hd : ∀ x, G.degree x≤5) (hm : G.edgeFinset.card=127)
    (hn : (live G).card=51) {u : V} (h4 : G.degree u=4) :
    (arcs G (A G u) (A G u)=0 ∧ 5*repeatsAt G u+2*arcs G (B G u) (B G u)≤8) ∧
    (∀ v∈live G, v≠u → G.degree v=5 ∧ 20*repeatsAt G v+5*arcs G (B G v) (B G v)≤76 ∧
      (G.Adj v u → arcs G (A G v) (A G v)=0 ∧ 20*repeatsAt G v+5*arcs G (B G v) (B G v)≤43)) := by
  have hmin := minDegree127 G hf hd hm.ge
  have hsum := handshake G hd
  have h := fourBudget G hf hd hm.ge h4
  dsimp only at h
  have hsl := firstSlots G hd u
  have hA : (A G u).card=4 := h4
  constructor
  · unfold repeatsAt; omega
  intro v hv hne
  have huL : u∈live G := (H35c.active_mem G).mpr (by omega)
  have hh := twinSum (f:=fun z => 5-G.degree z) hv huL hne
  change _ ≤ deficitOn G (live G) at hh
  have h5 : G.degree v=5 := by have := hd v; omega
  have h' := fiveBudget G hf hd hm.ge h5
  dsimp only at h'
  have hdu := deficitAU G v
  have hsv := firstSlots G hd v
  have hA' : (A G v).card=5 := h5
  refine ⟨h5,by unfold repeatsAt; omega,?_⟩
  intro he
  have hD := single_le_sum (f:=fun x => 5-G.degree x) (fun _ _ => Nat.zero_le _) ((mem_A G).mpr he)
  change _ ≤ deficitOn G (A G v) at hD
  rcases internalZeroOrTwo G (A G v) with hzero|ht
  · exact ⟨hzero,by unfold repeatsAt; omega⟩
  · omega

lemma budgets130 (hf : Admissible G) (hd : ∀ x, G.degree x≤5) (hm : G.edgeFinset.card=130)
    (hn : (live G).card=52) {x : V} (hx : x∈live G) :
    G.degree x=5 ∧ arcs G (A G x) (A G x)=0 ∧ 20*repeatsAt G x+5*arcs G (B G x) (B G x)≤62 := by
  have hsum := handshake G hd
  have hh := single_le_sum (f:=fun z => 5-G.degree z) (fun _ _ => Nat.zero_le _) hx
  change _ ≤ deficitOn G (live G) at hh
  have h5 : G.degree x=5 := by have := hd x; omega
  have h := fiveBudget G hf hd (by omega) h5
  dsimp only at h
  have hdu := deficitAU G x
  have hs := firstSlots G hd x
  have ha : (A G x).card=5 := h5
  rcases internalZeroOrTwo G (A G x) with hzero|ht
  · exact ⟨h5,hzero,by unfold repeatsAt; omega⟩
  · omega
end H127
#print axioms H127.path_budget
