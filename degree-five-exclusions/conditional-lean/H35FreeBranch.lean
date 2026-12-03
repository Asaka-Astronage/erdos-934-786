import H35FreeModel
import H35Demands

namespace H35
open H35Chart H35Recipe H35Label SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

theorem type_of_square_free (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀ v,G.degree v≤5)
    (hm : G.edgeFinset.card=135) (hB : ∀ v,B G v=0) (hu : G.degree u=5)
    (hi : I G u=1 ∨ I G u=2) (hmax : ∀ v,I G v≤I G u) :
    ∃ r : Fin 8,H35SAT.TypeK (freeIndex r) := by
  obtain ⟨r,A,t,R⟩ := H35FreeMap.realizes hf hd hm hB hu hi hmax
  exact ⟨r,model_of_colors_of_checks G cells_checked demands_checked (R.localModel hf hd hm hu) hf hd hm (fun _ => hB)⟩
end
end H35
#print axioms H35.type_of_square_free
