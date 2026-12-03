import H127Packed
import H127D3Bridge

namespace H127Flex
open H127 H127Edge H127Number H127Relay H35Gadgets H35_127
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {reg : Bool}

/-- Transport the actual graph naming to the chosen orientation, preserving its edge score. -/
theorem align (route : Routes) (k : Fin NFrames) (R : EdgeRoot G reg)
    (X : EdgeName R) (M : Matches X (entry k)) :
    ∃ (T : EdgeRoot G reg) (Y : EdgeName T), Matches Y (entry (dest route k)) ∧
      score G (T.pt false) (T.pt true) = score G (R.pt false) (R.pt true) := by
  cases hk : route k with
  | none => exact ⟨R,X,by simpa [dest,hk] using M,rfl⟩
  | some pair =>
    obtain ⟨j,g⟩ := pair
    by_cases hr : usable k j g
    · have hh := M.reg_eq.symm.trans hr.1
      subst reg
      obtain ⟨Y,MY⟩ := mirror_name X M hr.2
      exact ⟨R.reflect,Y,by simpa [dest,hk,hr] using MY,score_comm ..⟩
    · exact ⟨R,X,by simpa [dest,hk,hr] using M,rfl⟩

def atFrame (f : Fin NFrames→Formula) (route : Routes) (j : Fin (H127Packed.keys route).length) :=
  f (H127Packed.keys route)[j]
def cnfs (f : Fin NFrames→Formula) (route : Routes) :=
  join (join H35SAT.cnf (join H127Twin.indexed (join H127Twin.bcnf
    (join (atFrame f route) (join coverCNF headerCNF)))))
    (join H127AFine.indexed (join H127Refined.quotCNF H127AFine.headerCNF))

abbrev Unsat (f : Formula) := ¬∃ σ,Satisfies f σ
abbrev Complete (f : Fin NFrames→Formula) (route : Routes) :=
  ∀ k, H127Refined.useFine k ≠ true → Unsat (f (dest route k))

theorem bound (f : Fin NFrames→Formula) (route : Routes)
    (regular : ∀ {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj], EdgeCase G true →
      (∀ j,Unsat (coverCNF j)) → (∀ j,Unsat (headerCNF j)) → Complete f route → False)
    (low : ∀ {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (C : EdgeCase G false)
      {R : EdgeRoot G false} (k : Fin NFrames) (X : EdgeName R), Matches X (entry k) →
      (∀ j,Unsat (headerCNF j)) → H127Refined.useFine k ≠ true → ∃ σ,Satisfies (f (dest route k)) σ)
    (h : ∀ k, Unsat (cnfs f route k)) : Erdos934.h 3 5≤127 := by
  obtain ⟨pre,rest⟩ := split h
  obtain ⟨fine,rest⟩ := split rest
  obtain ⟨qs,stats⟩ := split rest
  obtain ⟨old,x⟩ := split pre
  obtain ⟨mid,x⟩ := split x
  obtain ⟨b,x⟩ := split x
  obtain ⟨edge,x⟩ := split x
  obtain ⟨cover,headers⟩ := split x
  have allEdges : Complete f route := by
    intro k hk
    have hm : dest route k∈H127Packed.keys route := by
      unfold H127Packed.keys
      rw [List.mem_eraseDups]
      exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_finRange _,by simpa using Bool.eq_false_iff.mpr hk⟩,rfl⟩
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
    have h := edge ⟨i,hi⟩
    change Unsat (f (H127Packed.keys route)[i]) at h
    rwa [he] at h
  apply h_three_five_le_127_of_remaining old mid b
  · intro n G _ hf hd hm hn
    let C : EdgeCase G false := ⟨hf,hd,hn,hm⟩
    obtain ⟨R⟩ := choose_edge51 G hf hd hm hn
    obtain ⟨k,X,M⟩ := R.choose_frame C cover
    by_cases hu : H127Refined.useFine k=true
    · have basic := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hu).1
      obtain ⟨j,hj⟩ := H127Refined.fine_at C X M M.reg_eq (of_decide_eq_true basic.2)
        (header_checked headers k) qs stats
      exact fine j hj
    · exact allEdges k hu (low C k X M headers hu)
  · intro n G _ hf hd hm hn
    exact regular (G:=G) ⟨hf,hd,hn,hm⟩ cover headers allEdges

theorem regular_kept {R : EdgeRoot G true} {k : Fin NFrames} {X : EdgeName R} (M : Matches X (entry k)) :
    H127Refined.useFine k≠true := by simp [H127Refined.useFine,M.reg_eq]

/-- Any rooting, including a non-extremal edge of a square, satisfies the original chart. -/
theorem raw_at (route : Routes) (C : EdgeCase G reg) (k : Fin NFrames) {R : EdgeRoot G reg}
    (X : EdgeName R) (M : Matches X (entry k)) (hdr : ∀ j, Unsat (headerCNF j)) :
    ∃ σ,Satisfies (indexed (dest route k)) σ := by
  obtain ⟨T,Y,MY,_⟩ := align route k R X M
  obtain ⟨e,hn,hmax⟩ := Y.number (Y.population C MY (header_checked hdr _))
  exact model (matrix_fits Y C MY e hn hmax)

end H127Flex
#print axioms H127Flex.bound
#print axioms H127Flex.raw_at
