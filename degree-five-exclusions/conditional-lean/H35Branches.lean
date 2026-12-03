import H35I3Branch
import H35FreeBranch
import H35SquareGeometry

namespace H35
open SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The I=3 and square-free branches yield assignments for rows 1–45. In the remaining
case this returns a particular square corner, with all hypotheses of §6.3. -/
theorem graph_to_cnf_or_square (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀ v,G.degree v≤5)
    (hm : G.edgeFinset.card=135) :
    (∃ k : Fin 50,k.val<45 ∧ H35SAT.TypeK k) ∨ (∃ u,H35SquareGraph.Hyp G u ∧ B G u=1) := by
  rcases root_branches G hf hd hm with ⟨u,hu,_,hi⟩ | ⟨hB,u,hu,hi,hmax⟩ | ⟨hmax,u,hu,hB,hi⟩
  · obtain ⟨r,hr⟩ := type_of_I_three hf hd hm hu hi
    exact Or.inl ⟨_,by change r.val<45; omega,hr⟩
  · obtain ⟨r,hr⟩ := type_of_square_free hf hd hm hB hu hi.symm hmax
    exact Or.inl ⟨_,by change 37+r.val<45; omega,hr⟩
  · exact Or.inr ⟨u,⟨hf,hd,hm,hu,hi,hmax⟩,hB⟩
end
end H35
#print axioms H35.graph_to_cnf_or_square
