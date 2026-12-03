import H127ColorEncoding
import H127BestChoice
open Finset SimpleGraph
namespace H127Edge
open H127 H127Number H127Circuit H127SAT H127Fine H127Twin H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {p : Frame} {reg : Bool} {R : EdgeRoot G reg}
def ColorMax (e : Ix p ≃ ↥(live G)) := ∀ x y,label p x=label p y →
  colorRank p (matrix G ((Equiv.swap x y).trans e))≤colorRank p (matrix G e)
theorem color_number (C : EdgeCase G reg) (X : EdgeName R) (M : Matches X p) (h : Header p) :
    ∃ e : Ix p ≃ ↥(live G),(∀ i,tint X (vertex G e i)=label p i) ∧ ColorMax (p:=p) e := by
  classical
  obtain ⟨e0,hn,_⟩ := X.number (X.population C M h)
  let S := univ.filter (fun e : Ix p ≃ ↥(live G) => ∀ i,tint X (vertex G e i)=label p i)
  obtain ⟨e,he,hm⟩ := exists_max_image S (fun e => colorRank p (matrix G e)) ⟨e0,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  have hn := (mem_filter.mp he).2
  refine ⟨e,hn,fun x y hxy => hm _ (mem_filter.mpr ⟨mem_univ _,?_⟩)⟩
  intro i
  change tint X (vertex G e (Equiv.swap x y i))=label p i
  rw [hn]
  by_cases hx : i=x
  · simp [hx,hxy]
  · by_cases hy : i=y
    · simp [hy,hxy]
    · simp [Equiv.swap_apply_def,hx,hy]

lemma color_sound (e : Ix p ≃ ↥(live G)) (P : Compatible p (matrix G e)) (max : ColorMax (p:=p) e) :
    ∀ c∈colored p,clauseTrue (Node.read (assignment (matrix G e))) c := by
  intro c hc
  simp only [colored,read_table_fn,List.mem_append] at hc
  rcases hc with (((((h|h)|h)|h)|h)|h)|h
  · exact degrees_sound_of P.degree _ (Compatible.eval_edge P) c h
  · exact Compatible.root_rows_sound P false c h
  · exact Compatible.root_rows_sound P true c h
  · exact triangle_sound_of P.triangle _ (Compatible.eval_edge P) c h
  · exact Compatible.limits_sound P c h
  · obtain ⟨x,_,hc⟩ := List.mem_flatMap.mp h
    obtain ⟨y,_,hc⟩ := List.mem_filterMap.mp hc
    split at hc
    next hh =>
      obtain rfl := Option.some.inj hc
      let sw := Equiv.swap x y
      have nt (i j : Ix p) : isNear (matrix G (sw.trans e)) i j=isNear (matrix G e) (sw i) (sw j) := by
        apply Bool.eq_iff_iff.mpr
        rw [named_near,named_near];rfl
      have mt (i j : Ix p) : matrix G (sw.trans e) i j=matrix G e (sw i) (sw j) := rfl
      have hi := max x y hh.2
      change colorRank p (matrix G (sw.trans e))≤_ at hi
      simp only [colorRank,ranked,nt,mt] at hi
      refine (row_iff ..).mpr ⟨_,List.mem_singleton_self _,lexBit_true _ _ ?_⟩
      simpa only [List.map_append,List.map_map,Function.comp_def,Compatible.eval_near P,Compatible.eval_edge P,sw] using hi
    next => contradiction
  · exact far_sound_of P.close _ (Compatible.eval_edge P) _ (Compatible.eval_near P) c h

theorem color_at (C : EdgeCase G true) {T : EdgeRoot G true}
    (best : ∀ u v,G.Adj u v → (true=true ∨ G.degree u=4) → score G u v ≤ score G (T.pt false) (T.pt true))
    (X : EdgeName T) (M : Matches X p) (head : Header p) : ∃ σ,Satisfies (colorCNF p) σ := by
  obtain ⟨e,hn,hmax⟩ := color_number C X M head
  have P := matrix_compatible X C M e hn
  apply H127Circuit.model _ (assignment (matrix G e))
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · exact color_sound e P hmax c h
  · apply Compatible.best_rows_sound P _ _ c h
    · intro x y; rw [named_common]; exact (neighbor_bound _ _).trans (C.deg _)
    · intro x y _ ha
      have had := (matrix_true G e x y).mp ha
      have hs := best _ _ had (.inl rfl)
      rw [X.score_eq M] at hs
      change 100*rootCross G (vertex G e x) (vertex G e y)+rootMarked G (vertex G e x) (vertex G e y)≤_ at hs
      have hlen : p.special.length≤52 := by
        rw [M.special.length_eq,X.marked_eq]; exact (marked_le G _ _).trans_eq C.size
      rw [cross_transport e x y had,marks_transport]
      exact ⟨by omega,fun _ => by omega⟩
end H127Edge
#print axioms H127Edge.color_at
