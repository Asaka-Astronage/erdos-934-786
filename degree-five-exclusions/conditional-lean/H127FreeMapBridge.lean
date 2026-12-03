import H127FreeMapModel
import H127BestChoice
open Finset SimpleGraph
namespace H127Edge
open H127 H127Number H127Circuit H127SAT H127Fine H127Twin H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem freemap_at (f : Fin NFrames→Bool) (C : EdgeCase G true)
    (cover : ∀ i,H127Flex.Unsat (coverCNF i))
    (keep : ∀ (T : EdgeRoot G true) (k) (Y : EdgeName T),Matches Y (entry k) → f k=true) {R : EdgeRoot G true}
    (best : ∀ u v,G.Adj u v → (true=true ∨ G.degree u=4) → score G u v ≤ score G (R.pt false) (R.pt true))
    {p : Frame} (X : EdgeName R) (M : Matches X p) (head : Header p) : ∃ σ,Satisfies (H127FreeMap.cnf f p) σ := by
  obtain ⟨e,hn,hmax⟩ := X.number (X.population C M head)
  let m := matrix G e
  have P := matrix_fits X C M e hn hmax
  apply H127Circuit.model _ (assignment (matrix G e))
  intro c hc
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
  · by_cases hf : p.free=true
    · simp only [H127FreeMap.extra,hf,ite_true] at hc
      obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp hc
      have hz : p.edges.length=0 := by simpa [Frame.free,M.reg_eq] using hf
      apply H127FreeMap.row_sound e P C f cover keep _ _ u v
      · apply R.square rfl
        intro h
        have pos := (cross_pos G R.pt).mpr h
        have eq := M.core.length_eq.trans (X.core_size false)
        change p.edges.length=rootCross G (R.pt false) (R.pt true) at eq
        omega
      · intro u v huv
        have h := (best u v huv (.inl rfl)).trans_eq (X.score_eq M)
        simpa [hz] using h
    · simp [H127FreeMap.extra,hf] at hc
end H127Edge
#print axioms H127Edge.freemap_at
