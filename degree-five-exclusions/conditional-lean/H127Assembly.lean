import H127BGraph

open Finset SimpleGraph H35Gadgets
open private Erdos934.far_of_at_least_136 from H35_131c

/-- Only two graph cases remain after applying the three audited CNF families. -/
theorem h_three_five_le_127_of_remaining
    (old : ∀ k : Fin 50, ¬ ∃ σ, Satisfies (H35SAT.cnf k) σ)
    (mid : ∀ k : Fin H127Twin.Size, ¬ ∃ σ, Satisfies (H127Twin.indexed k) σ)
    (low : ∀ k : Fin H127Twin.BSize, ¬ ∃ σ, Satisfies (H127Twin.bcnf k) σ)
    (a51 : ∀ (n : Nat) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      H127.Admissible G → (∀ v, G.degree v≤5) → G.edgeFinset.card=127 → (H127.live G).card=51 → False)
    (r52 : ∀ (n : Nat) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      H127.Admissible G → (∀ v, G.degree v≤5) → G.edgeFinset.card=130 → (H127.live G).card=52 → False) :
    Erdos934.h 3 5 ≤ 127 := by
  classical
  let P (m : Nat) := ∀ (n : Nat) (G : SimpleGraph (Fin n)), (∀ v, (G.neighborSet v).ncard≤5) →
    m≤G.edgeSet.ncard → Erdos934.HasFarEdges G 3
  have hleast : P (Erdos934.h 3 5) := Nat.sInf_mem (s:={m | P m}) ⟨136,Erdos934.far_of_at_least_136⟩
  apply Nat.sInf_le (s:={m | P m})
  intro n G hd hm
  by_cases hh : 131≤G.edgeSet.ncard
  · exact hleast n G hd ((h_three_five_le_131_of_unsat old).trans hh)
  by_contra hf
  have hd' (x : Fin n) : G.degree x≤5 := by simpa only [SimpleGraph.ncard_neighborSet] using hd x
  have he : G.edgeFinset.card=G.edgeSet.ncard := by rw [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard]
  rcases H127.sizeCases G hf hd' (by omega) (by omega) with h|h
  · exact a51 n G hf hd' h.1 h.2.1
  · by_cases h127 : G.edgeFinset.card=127
    · obtain ⟨k,hk⟩ := H127.to_twin_127B hf hd' h127 h.1
      exact low k hk
    by_cases h130 : G.edgeFinset.card=130
    · exact r52 n G hf hd' h130 h.1
    obtain ⟨k,hk⟩ := H127.to_twin_128_129 hf hd' (by omega) (by omega)
    exact mid k hk

#print axioms h_three_five_le_127_of_remaining
