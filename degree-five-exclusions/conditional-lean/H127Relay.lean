import H127Reflect
open Finset SimpleGraph
namespace H127Relay
open H127 H127Edge H127Number H35Gadgets
abbrev Modes := Fin NFrames → Bool
abbrev Routes := Fin NFrames → Option (Fin NFrames × Motion)
def motion (a b : Nat) : Motion := fun s => ((permList (List.finRange 4))[if s then b else a]?).getD (Equiv.refl _)
def usable (i j : Fin NFrames) (g : Motion) : Prop := (entry i).regular=true ∧ Mirror (entry i) (entry j) g
instance (i j : Fin NFrames) (g : Motion) : Decidable (usable i j g) := by unfold usable; infer_instance
def dest (route : Routes) (k : Fin NFrames) : Fin NFrames := match route k with
  | none => k
  | some (j,g) => if usable k j g then j else k
def cnf (best : Modes) (route : Routes) (k : Fin NFrames) := selected best (dest route k)

theorem model {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {reg : Bool} (C : EdgeCase G reg) (best : Modes) (route : Routes) (k : Fin NFrames)
    (R : EdgeRoot G reg) (hbest : ∀ u v,G.Adj u v → (reg=true ∨ G.degree u=4) →
      score G u v ≤ score G (R.pt false) (R.pt true))
    (X : EdgeName R) (M : Matches X (entry k))
    (hdr : ∀ j,¬∃ σ,Satisfies (headerCNF j) σ) : ∃ σ,Satisfies (cnf best route k) σ := by
  have orig : ∃ σ,Satisfies (selected best k) σ := by
    obtain ⟨e,hn,hmax⟩ := X.number (X.population C M (header_checked hdr k))
    exact selected_at C best k R hbest X M e hn hmax
  cases hkey : route k with
  | none => simpa [cnf,dest,hkey] using orig
  | some pair =>
    obtain ⟨j,g⟩ := pair
    by_cases h : usable k j g
    · have hr := M.reg_eq.symm.trans h.1
      subst reg
      obtain ⟨Y,MY⟩ := mirror_name X M h.2
      obtain ⟨e,hn,hmax⟩ := Y.number (Y.population C MY (header_checked hdr j))
      have hb (u v : V) (ha : G.Adj u v) (he : true=true ∨ G.degree u=4) :
          score G u v ≤ score G (R.reflect.pt false) (R.reflect.pt true) := by
        change _ ≤ score G (R.pt true) (R.pt false)
        rw [score_comm (R.pt true) (R.pt false)]; exact hbest u v ha he
      simpa [cnf,dest,hkey,h] using selected_at C best j R.reflect hb Y MY e hn hmax
    · simpa [cnf,dest,hkey,h] using orig
end H127Relay
#print axioms H127Relay.model
