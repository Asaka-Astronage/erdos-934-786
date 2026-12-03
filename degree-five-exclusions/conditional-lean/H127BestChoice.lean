import H127BestBridge
import H127Assembly
import H127Index
open Finset SimpleGraph H35Gadgets
namespace H127Edge
open H127 H127SAT H127Fine H127Number
def selected (useBest : Fin NFrames → Bool) (k : Fin NFrames) :=
  if useBest k then optimized (entry k) else indexed k

theorem selected_at {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {reg : Bool} (C : EdgeCase G reg) (useBest : Fin NFrames → Bool) (k : Fin NFrames)
    (R : EdgeRoot G reg) (best : ∀ u v,G.Adj u v → (reg=true ∨ G.degree u=4) →
      score G u v ≤ score G (R.pt false) (R.pt true))
    (X : EdgeName R) (M : Matches X (entry k)) (e : Ix (entry k) ≃ ↥(live G))
    (hn : ∀ i,tint X (vertex G e i)=label (entry k) i)
    (hmax : ∀ x y,label (entry k) x=label (entry k) y →
      ranked (entry k) (fun i j => matrix G e (Equiv.swap x y i) (Equiv.swap x y j)) ≤ ranked (entry k) (matrix G e)) :
    ∃ σ,Satisfies (selected useBest k) σ := by
  have P := matrix_fits X C M e hn hmax
  unfold selected
  split
  next =>
    apply best_model P
    · intro x y; rw [named_common]
      exact (neighbor_bound _ _).trans (C.deg _)
    · intro x y eligible had
      have ha := (matrix_true G e x y).mp had
      have he : reg=true ∨ G.degree (vertex G e x)=4 := by
        rcases eligible with hr|hl
        · exact .inl (M.reg_eq ▸ hr)
        · by_cases hr : reg=true
          · exact .inl hr
          · have hp := (X.tint_root false _).mp ((hn x).trans hl)
            rw [hp,R.degree]
            right
            cases reg <;> simp_all
      have hs := best (vertex G e x) (vertex G e y) ha he
      rw [X.score_eq M] at hs
      change 100*rootCross G (vertex G e x) (vertex G e y)+rootMarked G (vertex G e x) (vertex G e y)≤_ at hs
      have hlen : (entry k).special.length≤52 := by
        rw [M.special.length_eq,X.marked_eq]
        have hb := marked_le G (R.pt false) (R.pt true)
        have hsize := C.size
        cases reg <;> simp_all <;> omega
      rw [cross_transport e x y ha,marks_transport]
      exact ⟨by omega,fun h => by omega⟩
  next => exact model P

theorem selected_edges {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {reg : Bool} (C : EdgeCase G reg) (useBest : Fin NFrames → Bool)
    (cover : ∀ i : Fin NQueries, ¬∃ σ,Satisfies (coverCNF i) σ)
    (header : ∀ i : Fin 20, ¬∃ σ,Satisfies (headerCNF i) σ) :
    ∃ k : Fin NFrames, ∃ σ,Satisfies (selected useBest k) σ := by
  obtain ⟨R,best⟩ := best_edge C
  obtain ⟨k,X,M⟩ := R.choose_frame C cover
  obtain ⟨e,hn,hmax⟩ := X.number (X.population C M (header_checked header k))
  exact ⟨k,selected_at C useBest k R best X M e hn hmax⟩
end H127Edge

namespace H35_127
def selectedCNF (useBest : Fin H127Edge.NFrames → Bool) : Fin K → Formula :=
  join H35SAT.cnf (join H127Twin.indexed (join H127Twin.bcnf
    (join (H127Edge.selected useBest) (join H127Edge.coverCNF H127Edge.headerCNF))))

theorem selected_bound (useBest : Fin H127Edge.NFrames → Bool)
    (h : ∀ k : Fin K, ¬ ∃ σ,Satisfies (selectedCNF useBest k) σ) : Erdos934.h 3 5 ≤ 127 := by
  obtain ⟨old,rest⟩ := split h
  obtain ⟨mid,rest⟩ := split rest
  obtain ⟨low,rest⟩ := split rest
  obtain ⟨edge,rest⟩ := split rest
  obtain ⟨cover,header⟩ := split rest
  apply h_three_five_le_127_of_remaining old mid low
  · intro n G _ hf hd hm hn
    obtain ⟨i,hi⟩ := H127Edge.selected_edges (G:=G) (reg:=false) ⟨hf,hd,hn,hm⟩ useBest cover header
    exact edge i hi
  · intro n G _ hf hd hm hn
    obtain ⟨i,hi⟩ := H127Edge.selected_edges (G:=G) (reg:=true) ⟨hf,hd,hn,hm⟩ useBest cover header
    exact edge i hi
end H35_127
#print axioms H35_127.selected_bound
