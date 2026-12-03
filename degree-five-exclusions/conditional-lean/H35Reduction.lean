import H35Branches
import H35SquareCovered

/-! The human reduction for 135 edges. The only assumption in the final
theorem is the semantic unsatisfiability of the fifty concrete CNFs. -/
namespace H35
open H35SAT SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem graph_to_cnf (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀ v,G.degree v≤5)
    (hm : G.edgeFinset.card=135) : ∃ k : Fin 50, TypeK k := by
  rcases graph_to_cnf_or_square hf hd hm with ⟨k,_,hk⟩|⟨u,H,hb⟩
  · exact ⟨k,hk⟩
  · obtain ⟨r,hr⟩ := H35SquareMap.type_of_square H hb
    exact ⟨_,hr⟩
end
end H35

open H35SAT in
theorem h_three_five_le_135_of_unsat
    (hunsat : ∀ k : Fin 50, ¬ ∃ σ, Satisfies (cnf k) σ) : Erdos934.h 3 5 ≤ 135 := by
  classical
  apply le_trans (Erdos934.h_three_five_le_133_of_no_135 ?_) (by decide)
  intro n G hd hm
  by_contra hf
  have hd' (v : Fin n) : G.degree v≤5 := by simpa only [SimpleGraph.ncard_neighborSet] using hd v
  have hm' : G.edgeFinset.card=135 := by rwa [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard]
  obtain ⟨k,hk⟩ := H35.graph_to_cnf hf hd' hm'
  exact hunsat k hk

#print axioms H35.graph_to_cnf
#print axioms h_three_five_le_135_of_unsat
