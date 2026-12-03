import H127Layers

open Finset SimpleGraph
open scoped BigOperators
open private H35c.active H35c.active_mem H35c.adj_active H35c.count_active
  H35c.second_card_le_cross H35c.second_count H35c.firstLayer H35c.outer
  H35c.deficit H35c.deficit_mono H35c.exists_degree_four H35c.second_parent
  H35c.first_of_full_cross H35c.mem_nbr H35c.nbr H35c.cross H35c.secondLayer
  from H35_131c
namespace H127
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def low := (live G).filter (fun x => G.degree x = 4)

lemma lowCount (hd : ∀ v, G.degree v ≤ 5) (hm : ∀ v ∈ live G, 4 ≤ G.degree v)
    (S : Finset V) (hS : S ⊆ live G) :
    deficitOn G S = (S.filter (fun x => G.degree x = 4)).card := by
  unfold deficitOn H35c.deficit
  rw [card_eq_sum_ones, sum_filter]
  exact sum_congr rfl fun x hx => by have := hd x; have := hm x (hS hx); split <;> omega

lemma sizeOfLow (hf : Admissible G) (hd : ∀ v, G.degree v ≤ 5) (hm : 127 ≤ G.edgeFinset.card)
    {u : V} (hu : G.degree u = 4) :
    51 ≤ (live G).card ∧ (live G).card ≤ 52 ∨ G.edgeFinset.card = 132 := by
  have hmin := minDegree127 G hf hd hm
  have hs := handshake G hd
  by_cases hn : 53 ≤ (live G).card
  · right
    have R := H35c.four_structure G hf hd hmin hu hn
    have hc := H35c.count_active G ((H35c.active_mem G).mpr (by omega : 0 < G.degree u))
    rw [show (H35c.firstLayer G u).card = 4 from hu,R.secondCard,R.outerCard] at hc
    have hD : deficitOn G (live G) = 1 := H35c.only_root_deficit G hf R hd hmin
    change (live G).card = _ at hc
    omega
  · left; omega

/-- Counts on the nonisolated vertices; valid in the presence of arbitrarily many isolated vertices. -/
theorem sizeCases (hf : Admissible G) (hd : ∀ v, G.degree v ≤ 5)
    (hm : 127 ≤ G.edgeFinset.card) (hm' : G.edgeFinset.card ≤ 130) :
    ((G.edgeFinset.card = 127 ∧ (live G).card = 51 ∧ (low G).card = 1) ∨
      ((live G).card = 52 ∧ (low G).card = 260-2*G.edgeFinset.card)) := by
  have hmin := minDegree127 G hf hd hm
  have hs := handshake G hd
  have he : deficitOn G (live G) = (low G).card := lowCount G hd hmin _ (Subset.rfl)
  by_cases h : ∃ u, G.degree u = 4
  · obtain ⟨u,hu⟩ := h
    have hn := sizeOfLow G hf hd hm hu
    omega
  · have h0 : low G = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      h ⟨x,(mem_filter.mp hx).2⟩
    have hl : (low G).card = 0 := card_eq_zero.mpr h0
    omega

lemma rootBudget (hf : Admissible G) (hd : ∀ v, G.degree v ≤ 5) (hm : 127 ≤ G.edgeFinset.card)
    {u : V} {k : Nat} (hk : G.degree u = k) :
    k * (5*(U G u).card) + k*(arcs G (B G u) (A G u) + arcs G (B G u) (B G u) +
        deficitOn G (B G u)) + 4*deficitOn G (U G u) + 18*(B G u).card +
        2*(∑ x ∈ U G u, H35c.shortfall G u x) ≤
      12*(U G u).card + 18*arcs G (B G u) (A G u) + k*(5*(B G u).card) +
        k*deficitOn G (U G u) :=
  H35c.refined_budget G hf hk hd fun v hv => by have := minDegree127 G hf hd hm v hv; omega

lemma fourBudget (hf : Admissible G) (hd : ∀ v, G.degree v ≤ 5) (hm : 127 ≤ G.edgeFinset.card)
    {u : V} (hu : G.degree u = 4) :
    let C := arcs G (B G u) (A G u)
    4*(live G).card + 12*(16-C) + 5*(C-(B G u).card) + 2*arcs G (B G u) (B G u) +
      2*deficitOn G (B G u) + (∑ x ∈ U G u, H35c.shortfall G u x) ≤ 212 := by
  have hc := firstSlots G hd u
  have hA : (A G u).card = 4 := hu
  have hn := H35c.count_active G ((H35c.active_mem G).mpr (by omega : 0 < G.degree u))
  change (live G).card = 1+(A G u).card+(B G u).card+(U G u).card at hn
  have hb : (B G u).card ≤ arcs G (B G u) (A G u) := H35c.second_card_le_cross G u
  have hr := rootBudget G hf hd hm hu
  dsimp only
  omega

lemma fiveBudget (hf : Admissible G) (hd : ∀ v, G.degree v ≤ 5) (hm : 127 ≤ G.edgeFinset.card)
    {u : V} (hu : G.degree u = 5) :
    let C := arcs G (B G u) (A G u)
    13*(live G).card + 33*(20-C) + 20*(C-(B G u).card) + 5*arcs G (B G u) (B G u) +
      5*deficitOn G (B G u) + 2*(∑ x ∈ U G u, H35c.shortfall G u x)
        ≤ 738 + deficitOn G (U G u) := by
  have hc := firstSlots G hd u
  have hA : (A G u).card = 5 := hu
  have hn := H35c.count_active G ((H35c.active_mem G).mpr (by omega : 0 < G.degree u))
  change (live G).card = 1+(A G u).card+(B G u).card+(U G u).card at hn
  have hb : (B G u).card ≤ arcs G (B G u) (A G u) := H35c.second_card_le_cross G u
  have hr := rootBudget G hf hd hm hu
  dsimp only
  omega

structure CleanRoot (u : V) : Prop where
  deg : G.degree u = 4
  children : ∀ i ∈ A G u, (nb G (B G u) i).card = 4 ∧ G.degree i = 5 ∧
    G.neighborFinset i = insert u (nb G (B G u) i)
  secondCard : (B G u).card = 16
  parent : ∀ z ∈ B G u, (nb G (A G u) z).card = 1

lemma clean52 (hf : Admissible G) (hd : ∀ v, G.degree v ≤ 5) (hm : 127 ≤ G.edgeFinset.card)
    (hN : (live G).card = 52) {u : V} (hu : G.degree u = 4) : CleanRoot G u := by
  have h := fourBudget G hf hd hm hu
  dsimp only at h
  have hC := firstSlots G hd u
  have hA : (A G u).card = 4 := hu
  have hB : (B G u).card ≤ arcs G (B G u) (A G u) := H35c.second_card_le_cross G u
  have hc : arcs G (B G u) (A G u) = 16 := by omega
  have hb : (B G u).card = 16 := by omega
  refine ⟨hu,H35c.first_of_full_cross G hd (by change arcs G (B G u) (A G u) = (A G u).card * 4; omega),hb,?_⟩
  intro z hz
  exact (H35c.tight_at (S:=B G u) (f:=fun _ => 1) (g:=fun z => (nb G (A G u) z).card)
    (fun w hw => H35c.second_parent G hw) (by change _ = arcs G (B G u) (A G u); simp [hb,hc]) z hz).symm

end H127
#print axioms H127.sizeCases
#print axioms H127.clean52
