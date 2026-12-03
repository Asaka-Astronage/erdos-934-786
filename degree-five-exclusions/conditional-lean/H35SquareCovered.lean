import H35SquareNormalize
import H35SquareModel
namespace H35SquareGraph.Root
open H35 H35Chart H35Enum H35Sq H35Label Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (R : Root G u)
/-- All graph statistics used by the square search, together with the
representative and the two permutations that send it to the chosen frame. -/
theorem square_covered (H : Hyp G u) (hn : normalized R.base=true) : R.HasOrbit := by
  have Hc := R.counts H
  obtain ⟨hr,hK,hD,hI⟩ := H35Sq.prepared Hc
  obtain ⟨r,w,hw,he,hword⟩ := square_coverage (R.base_mem H) hn (R.in_positive H) hr hK hD hI
  have dig := H35Sq.unpack_digits Hc r w hw (by simpa [List.map_map,Function.comp_def,transportWord] using hword)
  exact ⟨r,w,hw,dig.1,he,dig.2⟩
end
end H35SquareGraph.Root

namespace H35SquareMap
open H35 H35Recipe H35SquareGraph H35Label SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
theorem type_of_square (H : Hyp G u) (hb : B G u=1) : ∃ r : Fin 5,H35SAT.TypeK (squareIndex r) := by
  obtain ⟨R⟩ := choose_root H hb
  obtain ⟨S,hn⟩ := R.normalized_root H
  exact type_of_root_orbit H S (S.square_covered H hn)
end
end H35SquareMap
#print axioms H35SquareMap.type_of_square
