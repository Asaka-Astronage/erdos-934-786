import H127TripleModel
import H127EdgeFits
open Finset SimpleGraph
namespace H127Edge
open H127 H127Number H127Circuit H127SAT H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem triple_at (C : EdgeCase G true) {R : EdgeRoot G true}
    {p : Frame} (X : EdgeName R) (M : Matches X p) (head : Header p) : ∃ σ,Satisfies (tripleCNF p) σ := by
  obtain ⟨e,hn,hmax⟩ := X.number (X.population C M head)
  have P := matrix_fits X C M e hn hmax
  apply H127Circuit.model _ (assignment (matrix G e))
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · exact rows_sound P c h
  · exact triple_sound e P C c h
end H127Edge
#print axioms H127Edge.triple_at
