import H35I3Model
import H35Demands

namespace H35
open SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

/-- A root with three second-layer edges produces a satisfying assignment
for one of the first 37 corrected DIMACS instances. -/
theorem type_of_I_three (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀ v,G.degree v≤5)
    (hm : G.edgeFinset.card=135) (hu : G.degree u=5) (hi : I G u=3) :
    ∃ r : Fin 37,H35SAT.TypeK (H35Recipe.i3Index r) :=
  H35I3Map.type_of_I_three_of_checks H35Label.cells_checked H35Label.demands_checked hf hd hm hu hi

end
end H35
#print axioms H35.type_of_I_three
