import H127BalanceModel
import H127BestChoice
open Finset SimpleGraph
namespace H127Edge
open H127 H127Number H127Circuit H127SAT H127Fine H127Twin H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem balance_at (C : EdgeCase G true) {R : EdgeRoot G true}
    (best : ∀ u v,G.Adj u v → (true=true ∨ G.degree u=4) → score G u v ≤ score G (R.pt false) (R.pt true))
    {p : Frame} (X : EdgeName R) (M : Matches X p) (head : Header p) : ∃ σ,Satisfies (balanceCNF p) σ := by
  obtain ⟨e,hn,hmax⟩ := X.number (X.population C M head)
  let m := matrix G e
  have P := matrix_fits X C M e hn hmax
  apply H127Circuit.model _ (assignment (matrix G e))
  intro c hc
  rcases List.mem_append.mp hc with hc|hc
  swap
  · exact balance_sound C X M e hn P true c hc
  rcases List.mem_append.mp hc with hc|hc
  · rcases List.mem_append.mp hc with h|h
    · exact rows_sound P c h
    apply best_rows_sound P _ _ c h
    · intro x y; rw [named_common]; exact (neighbor_bound _ _).trans (C.deg _)
    · intro x y _ ha
      have had := (matrix_true G e x y).mp ha
      have hs := best _ _ had (.inl rfl)
      rw [X.score_eq M] at hs
      change 100*rootCross G (vertex G e x) (vertex G e y)+rootMarked G (vertex G e x) (vertex G e y) ≤ _ at hs
      have hlen : p.special.length≤52 := by
        rw [M.special.length_eq,X.marked_eq]; exact (marked_le G _ _).trans_eq C.size
      rw [cross_transport e x y had,marks_transport]
      exact ⟨by omega,fun _ => by omega⟩
  · exact balance_sound C X M e hn P false c hc
end H127Edge
#print axioms H127Edge.balance_at
