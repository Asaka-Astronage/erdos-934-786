import H127BestChoice
import H127QExtract
namespace H127Refined
open H127 H127A H127Edge H127Q H127Number H35Gadgets

def useFine (k : Fin NFrames) := (!(entry k).regular && decide (excess (entry k) false=0)) && k.val<2
def quotCNF (i : Fin catalogue.length) := formulaFor catalogue[i]

theorem fine_at {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {reg : Bool} (C : EdgeCase G reg) {R : EdgeRoot G reg} {p : Frame} (X : EdgeName R) (M : Matches X p)
    (hr : p.regular=false) (hz : excess p false=0) (head : Header p)
    (qs : ∀ i,¬∃ σ,Satisfies (quotCNF i) σ) (stats : ∀ i,¬∃ σ,Satisfies (H127AFine.headerCNF i) σ) :
    ∃ i,∃ σ,Satisfies (H127AFine.indexed i) σ := by
  have hreg := M.reg_eq.symm.trans hr
  subst reg
  have ctx := H127A.of_boundary R C ((M.excess_eq X false).symm.trans hz)
  obtain ⟨e,hn,_⟩ := X.number (X.population C M head)
  have hi : 2*innerN (m:=matrix G e) false=arcs G (B G (R.pt false)) (B G (R.pt false)) :=
    named_inner G e _ (select_unique _) _ (second_live G _) (in_second X e hn false)
  exact H127Q.fine_of_context ctx ctx.naming _ hi qs stats

end H127Refined
#print axioms H127Refined.fine_at
