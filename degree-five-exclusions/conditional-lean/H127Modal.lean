import H127SigBridge
import H127BalanceBridge
import H127TiedBridge
import H127TripleBridge
import H127SymModel
import H127ColorModel
import H127FreeMapBridge
import H127StateModel
import H127CompactModel
import H127RingModel
namespace H127Modal
open H127 H127Edge H127Number H127Relay H127Flex H35Gadgets
inductive Method where
  | raw | best | diameter | balance | spectrum | sym | tied | triple | color | freemap | state | compact | ring
  deriving Inhabited, DecidableEq, Repr
abbrev Policy := Fin NFrames → Method
def allowing (base : Fin NFrames→Bool) (method : Policy) (route : Routes) (k : Fin NFrames) :=
  base k || decide (method (dest route k)≠.raw)
abbrev permitted := allowing H127Signature.surviving
def terminal (method : Policy) (route : Routes) (i : Fin NFrames) : Formula :=
  if (entry i).regular then
    match method i with
    | .raw => indexed i
    | .best => optimized (entry i)
    | .diameter => diameterCNF (entry i)
    | .balance => balanceCNF (entry i)
    | .triple => tripleCNF (entry i)
    | .compact => H127Compact.cnf (allowing H127State.surviving method route) (entry i)
    | .ring => H127Ring.cnf (allowing H127Ring.surviving method route) (entry i)
    | .state => H127State.cnf (allowing H127State.surviving method route) (entry i)
    | .freemap => H127FreeMap.cnf (allowing H127FreeMap.surviving method route) (entry i)
    | .color => colorCNF (entry i)
    | .sym => H127Sym.symCNF (entry i)
    | .tied => tiedCNF (entry i)
    | .spectrum => H127Signature.spectrumCNF (permitted method route) (entry i)
  else indexed i
def family (method : Policy) (route : Routes) := cnfs (terminal method route) route

lemma align_tied {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (route : Routes) (k : Fin NFrames) (R : EdgeRoot G true) (opt : Tied R)
    (X : EdgeName R) (M : Matches X (entry k)) :
    ∃ (T : EdgeRoot G true) (Y : EdgeName T), Matches Y (entry (dest route k)) ∧ Tied T := by
  cases hk : route k with
  | none => exact ⟨R,X,by simpa [dest,hk] using M,opt⟩
  | some pair =>
    obtain ⟨j,g⟩ := pair
    by_cases hr : usable k j g
    · obtain ⟨Y,MY⟩ := mirror_name X M hr.2
      refine ⟨R.reflect,Y,by simpa [dest,hk,hr] using MY,?_,?_⟩
      · intro u v ha
        exact (opt.maxScore u v ha).trans_eq (score_comm ..)
      · intro u v ha hs
        change score G u v=score G (R.pt true) (R.pt false) at hs
        change _ ≤ repeatsAt G (R.pt true)+repeatsAt G (R.pt false)
        simpa only [Nat.add_comm (repeatsAt G (R.pt true))] using
          opt.maxRepeat u v ha (hs.trans (score_comm ..))
    · exact ⟨R,X,by simpa [dest,hk,hr] using M,opt⟩

theorem at_optimal {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (method : Policy) (route : Routes) (C : EdgeCase G true) (cover : ∀ j,Unsat (coverCNF j))
    (keep : ∀ (T : EdgeRoot G true) (k) (Y : EdgeName T),Matches Y (entry k) → method (dest route k)≠.raw)
    (j : Fin NFrames) {T : EdgeRoot G true} (optimal : Tied T) (Y : EdgeName T)
    (MY : Matches Y (entry j)) (head : Header (entry j)) : ∃ σ,Satisfies (terminal method route j) σ := by
  have best (u v : Fin n) (ha : G.Adj u v) (_ : true=true ∨ G.degree u=4) :
      score G u v ≤ score G (T.pt false) (T.pt true) := optimal.maxScore u v ha
  have accept (base : Fin NFrames→Bool) (T : EdgeRoot G true) (k) (Y : EdgeName T) (M : Matches Y (entry k)) :
      allowing base method route k=true := by simp [allowing,keep T k Y M]
  have hj : (entry j).regular=true := MY.reg_eq
  simp only [terminal,hj,ite_true]
  cases method j with
  | raw =>
    obtain ⟨e,hn,hmax⟩ := Y.number (Y.population C MY head)
    exact model (matrix_fits Y C MY e hn hmax)
  | best =>
    obtain ⟨e,hn,hmax⟩ := Y.number (Y.population C MY head)
    exact selected_at C (fun _ => true) j T best Y MY e hn hmax
  | diameter => exact diameter_at C best Y MY head
  | balance => exact balance_at C best Y MY head
  | triple => exact triple_at C Y MY head
  | color => exact color_at C best Y MY head
  | sym => exact H127Sym.sym_at C best Y MY head
  | tied => exact tied_at C optimal Y MY head
  | spectrum => exact spectrum_at _ C cover (accept _) best Y MY head
  | compact => exact H127Compact.compact_at _ C cover (accept _) optimal.maxScore Y MY head
  | ring => exact H127Ring.ring_at _ C cover (accept _) optimal.maxScore Y MY head
  | state => exact H127State.state_at _ C cover (accept _) optimal.maxScore Y MY head
  | freemap => exact freemap_at _ C cover (accept _) best Y MY head

theorem regular_false {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (method : Policy) (route : Routes) (C : EdgeCase G true)
    (cover : ∀ j,Unsat (coverCNF j)) (hdr : ∀ j,Unsat (headerCNF j))
    (done : ∀ (T : EdgeRoot G true) (k) (Y : EdgeName T),Matches Y (entry k) →
      Unsat (terminal method route (dest route k))) : False := by
  have keep (T : EdgeRoot G true) (k : Fin NFrames) (Y : EdgeName T) (MY : Matches Y (entry k)) :
      method (dest route k)≠.raw := by
    intro hz
    apply done T k Y MY
    have hm := raw_at route C k Y MY hdr
    simpa only [terminal,hz,ite_self] using hm
  obtain ⟨R,high⟩ := tied_edge C
  obtain ⟨k,X,M⟩ := R.choose_frame C cover
  obtain ⟨T,Y,MY,optimal⟩ := align_tied route k R high X M
  let j := dest route k
  exact done R k X M (at_optimal method route C cover keep j optimal Y MY (header_checked hdr j))

theorem bound (method : Policy) (route : Routes) (h : ∀ k,Unsat (family method route k)) : Erdos934.h 3 5≤127 := by
  apply H127Flex.bound (terminal method route) route _ _ h
  · intro n G _ C cover hdr done
    exact regular_false method route C cover hdr (fun _ k _ M => done k (regular_kept M))
  · intro n G _ C R k X M hdr _
    obtain ⟨_,_,MY,_⟩ := align route k R X M
    simpa only [terminal,MY.reg_eq,Bool.false_eq_true,ite_false] using raw_at route C k X M hdr

end H127Modal
#print axioms H127Modal.bound
