import H127Refined
import H127Relay
set_option maxRecDepth 16000
namespace H127Packed
open H127 H127Edge H127Relay H35Gadgets H35_127
def keys (route : Routes) := (((List.finRange NFrames).filter (fun i => !H127Refined.useFine i)).map (dest route)).eraseDups
def indexed (best : Modes) (route : Routes) (v : Fin (keys route).length) := selected best (keys route)[v]
def graphPart (best : Modes) (route : Routes) := join H35SAT.cnf (join H127Twin.indexed (join H127Twin.bcnf
    (join (indexed best route) (join H127Edge.coverCNF H127Edge.headerCNF))))
def cnfs (best : Modes) (route : Routes) := join (graphPart best route)
  (join H127AFine.indexed (join H127Refined.quotCNF H127AFine.headerCNF))
theorem bound (best : Modes) (route : Routes) (h : ∀ k,¬∃ σ,Satisfies (cnfs best route k) σ) : Erdos934.h 3 5≤127 := by
  obtain ⟨pre,rest⟩ := split h
  obtain ⟨fine,rest⟩ := split rest
  obtain ⟨qs,stats⟩ := split rest
  obtain ⟨old,x⟩ := split pre
  obtain ⟨mid,x⟩ := split x
  obtain ⟨low,x⟩ := split x
  obtain ⟨edge,x⟩ := split x
  obtain ⟨cover,headers⟩ := split x
  have impossible {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {reg : Bool} (C : EdgeCase G reg) : False := by
    obtain ⟨R,hbest⟩ := best_edge C
    obtain ⟨k,X,M⟩ := R.choose_frame C cover
    by_cases huse : H127Refined.useFine k=true
    · have basic := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp huse).1
      have kr : (entry k).regular=false := by simpa using basic.1
      have hz : excess (entry k) false=0 := of_decide_eq_true basic.2
      obtain ⟨j,hj⟩ := H127Refined.fine_at C X M kr hz (H127Edge.header_checked headers k) qs stats
      exact fine j hj
    · have hm : dest route k∈keys route := by
        unfold keys
        rw [List.mem_eraseDups]
        exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_finRange _,by simpa using Bool.eq_false_iff.mpr huse⟩,rfl⟩
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
      have := H127Relay.model C best route k R hbest X M headers
      apply edge ⟨i,hi⟩
      change ∃ σ,Satisfies (selected best (keys route)[i]) σ
      rw [he]; exact this
  apply h_three_five_le_127_of_remaining old mid low
  · intro n G _ hf hd hm hn; exact impossible (G:=G) (reg:=false) ⟨hf,hd,hn,hm⟩
  · intro n G _ hf hd hm hn; exact impossible (G:=G) (reg:=true) ⟨hf,hd,hn,hm⟩
end H127Packed
#print axioms H127Packed.bound
