import H127Loss
open Finset SimpleGraph
open scoped BigOperators
open private H35c.active H35c.active_mem H35c.adj_active H35c.firstLayer H35c.secondLayer
  H35c.mem_nbr H35c.nbr H35c.cross H35c.deficit H35c.deficit_mono H35c.second_parent
  H35c.second_card_le_cross H35c.outer H35c.count_active from H35_131c
namespace H127
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev repeatsAt (u : V) := arcs G (B G u) (A G u) - (B G u).card
abbrev common (u x : V) := nb G (A G u) x

lemma mem_A {x y : V} : y ∈ A G x ↔ G.Adj x y := by simp [A,H35c.firstLayer]
lemma mem_B {x y : V} : y ∈ B G x ↔ x ≠ y ∧ ¬G.Adj x y ∧ (common G x y).Nonempty := by
  constructor
  · intro h
    obtain ⟨_,hn,ha,z,hz,hzy⟩ := mem_filter.mp h
    exact ⟨hn.symm,ha,z,(H35c.mem_nbr G).mpr ⟨(mem_A G).mpr hz,hzy.symm⟩⟩
  · rintro ⟨hn,ha,z,hz⟩
    obtain ⟨hz,hyz⟩ := (H35c.mem_nbr G).mp hz
    exact mem_filter.mpr ⟨H35c.adj_active G hyz,hn.symm,ha,z,(mem_A G).mp hz,hyz.symm⟩

lemma first_live (u : V) : A G u ⊆ live G := fun _ h => H35c.adj_active G ((mem_A G).mp h).symm
lemma outer_live (u : V) : U G u ⊆ live G := filter_subset _ _
lemma second_live (u : V) : B G u ⊆ live G := filter_subset _ _

lemma twinSum {S : Finset V} (f : V → Nat) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    f x + f y ≤ ∑ z ∈ S, f z := by
  have h := sum_le_sum_of_subset (f:=f) (insert_subset hx (singleton_subset_iff.mpr hy) : {x,y} ⊆ S)
  simpa [hne] using h

lemma noCommonLow (hf : Admissible G) (hd : ∀ v, G.degree v ≤ 5) (hm : 128 ≤ G.edgeFinset.card)
    (hn : (live G).card = 52) {u v : V} (hu : G.degree u = 4) (hv : G.degree v = 4)
    (hne : u≠v) {w : V} (hw : G.Adj u w) (hw' : G.Adj v w) : False := by
  have R := clean52 G hf hd (by omega) hn hu
  have hw5 := (R.children w ((mem_A G).mpr hw)).2.1
  have h := fiveBudget G hf hd (by omega) hw5
  dsimp only at h
  have hs := firstSlots G hd w
  have hA : (A G w).card = 5 := hw5
  have hD := twinSum (f:=fun z => 5-G.degree z) ((mem_A G).mpr hw.symm) ((mem_A G).mpr hw'.symm) hne
  change 5-G.degree u+(5-G.degree v) ≤ deficitOn G (A G w) at hD
  have ha := deficitAU G w
  have ht := handshake G hd
  omega

lemma lowSecondZero (hf : Admissible G) (hd : ∀ v, G.degree v ≤ 5) (hm : 128 ≤ G.edgeFinset.card)
    (hn : (live G).card = 52) {u : V} (hu : G.degree u=4) : deficitOn G (B G u)=0 := by
  apply sum_eq_zero
  intro v hv
  have hd4 := minDegree127 G hf hd (by omega) v (second_live G u hv)
  have hd5 := hd v
  by_contra! h
  obtain ⟨hne,_,w,hw⟩ := (mem_B G).mp hv
  obtain ⟨hw,hvw⟩ := (H35c.mem_nbr G).mp hw
  exact noCommonLow G hf hd hm hn hu (by omega) hne ((mem_A G).mp hw) hvw

lemma noTriangles129 (hf : Admissible G) (hd : ∀ v, G.degree v ≤ 5)
    (hm : 129 ≤ G.edgeFinset.card) (hn : (live G).card=52) {u x y : V}
    (hux : G.Adj u x) (huy : G.Adj u y) (hxy : G.Adj x y) : False := by
  have hA := (mem_A G).mpr hux
  have hA' := (mem_A G).mpr huy
  have he : 2 ≤ arcs G (A G u) (A G u) := by
    have hp : 0 < (nb G (A G u) x).card := card_pos.mpr ⟨y,(H35c.mem_nbr G).mpr ⟨hA',hxy⟩⟩
    have hq : 0 < (nb G (A G u) y).card := card_pos.mpr ⟨x,(H35c.mem_nbr G).mpr ⟨hA,hxy.symm⟩⟩
    exact (by omega : 2 ≤ (nb G (A G u) x).card + (nb G (A G u) y).card).trans
      (twinSum (fun z => (nb G (A G u) z).card) hA hA' hxy.ne)
  have hmin := minDegree127 G hf hd (by omega) u (H35c.adj_active G hux)
  have hm5 := hd u
  have hs := firstSlots G hd u
  have ht := handshake G hd
  have hdu := deficitAU G u
  by_cases h4 : G.degree u=4
  · have h := fourBudget G hf hd (by omega) h4
    have ha : (A G u).card = 4 := h4
    dsimp only at h
    omega
  · have ha : (A G u).card = 5 := (by change G.degree u=5; omega)
    have h := fiveBudget G hf hd (by omega) (by change G.degree u=5; omega)
    dsimp only at h
    omega

lemma repeatSum (u : V) :
    (∑ x ∈ B G u, ((common G u x).card-1)) = repeatsAt G u := by
  have hh : (∑ x ∈ B G u, ((common G u x).card-1)) + (B G u).card = arcs G (B G u) (A G u) := by
    conv_lhs => rhs; rw [card_eq_sum_ones]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x hx => Nat.sub_add_cancel (H35c.second_parent G hx)
  unfold repeatsAt
  omega

lemma repeatCap52 (hf : Admissible G) (hd : ∀ v, G.degree v ≤ 5)
    (hm : 127 ≤ G.edgeFinset.card) (hn : (live G).card=52) {x : V} (hx : x ∈ live G) :
    repeatsAt G x ≤ 3 ∧ (G.degree x=4 → repeatsAt G x=0) ∧
    (∀ u, G.degree u=4 → G.Adj x u → repeatsAt G x ≤ 1) ∧
    (129 ≤ G.edgeFinset.card → ∀ u, G.degree u=4 → u ∈ B G x → repeatsAt G x ≤ 2) := by
  have hmin := minDegree127 G hf hd hm x hx
  have hmax := hd x
  have ht := handshake G hd
  have hdu := deficitAU G x
  have hS := firstSlots G hd x
  by_cases hh : G.degree x=4
  · have h := fourBudget G hf hd hm hh
    dsimp only at h
    have hz : repeatsAt G x=0 := by unfold repeatsAt; omega
    simp [hz]
  · have hh5 : G.degree x=5 := by omega
    have hA : (A G x).card = 5 := hh5
    have h := fiveBudget G hf hd hm hh5
    dsimp only at h
    unfold repeatsAt
    refine ⟨by omega,fun hh' => (hh hh').elim,?_,?_⟩
    · intro u hu hxu
      have h1 := single_le_sum (f:=fun z => 5-G.degree z) (fun _ _ => Nat.zero_le _) ((mem_A G).mpr hxu)
      change 5-G.degree u ≤ deficitOn G (A G x) at h1
      omega
    · intro hm' u hu hub
      have h1 := single_le_sum (f:=fun z => 5-G.degree z) (fun _ _ => Nat.zero_le _) hub
      change 5-G.degree u ≤ deficitOn G (B G x) at h1
      omega

end H127
#print axioms H127.noCommonLow
