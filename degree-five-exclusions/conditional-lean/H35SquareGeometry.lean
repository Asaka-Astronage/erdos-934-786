import H35FreeOrient
import H35Realize
import H35Measure

namespace H35SquareGraph
open H35 H35Chart H35Enum Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

structure Root (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) extends Frame G u where
  opp : V
  square : SquareAt G u opp {toFrame.coord 0,toFrame.coord 1}

structure Hyp (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Prop where
  near : ¬Erdos934.HasFarEdges G 3
  max_degree : ∀ v,G.degree v≤5
  edges : G.edgeFinset.card=135
  reg : G.degree u=5
  pentagon : I G u=1
  maxI : ∀ v,I G v≤2

theorem choose_root (H : Hyp G u) (hb : B G u=1) : Nonempty (Root G u) := by
  obtain ⟨z,P,hs⟩ := (square_iff_B G H.near H.max_degree H.edges u).mpr (by omega)
  obtain ⟨x,y,hne,hp⟩ := card_eq_two.mp hs.2.1
  have hpx := hs.2.2 x (hp ▸ mem_insert_self ..)
  have hpy := hs.2.2 y (hp ▸ mem_insert_of_mem (mem_singleton_self _))
  let F : Frame G u := ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe]; exact H.reg.symm)⟩
  let i := F.equiv.symm ⟨x,by simpa [firstLayer] using hpx.1⟩
  let j := F.equiv.symm ⟨y,by simpa [firstLayer] using hpy.1⟩
  have hi : F.coord i=x := by simp [F,i,Frame.coord]
  have hj : F.coord j=y := by simp [F,j,Frame.coord]
  obtain ⟨p,h0,h1⟩ := H35FreeGraph.orient_two i j (fun he => hne (hi.symm.trans ((congrArg F.coord he).trans hj)))
  refine ⟨⟨H35FreeGraph.reframe F p,z,?_⟩⟩
  change SquareAt G u z {F.coord (p 0),F.coord (p 1)}
  rwa [h0,h1,hi,hj,← hp]

namespace Root
variable (R : Root G u)
def X := special G u R.opp
def outside := outer G u \ R.X
def abnormal := R.outside.filter (fun x => a G u x=4 ∨ (a G u x=3 ∧ 0<duplicates G u x))
def twos := R.X.filter (fun x => a G u x=2)
def threes := R.X.filter (fun x => a G u x=3)

theorem flags : R.toFrame.coord (0 : Fin 5)≠R.toFrame.coord 1 := fun he => (by decide : (0:Fin 5)≠1) (R.toFrame.coord_injective he)
theorem corners (v : Fin 5) (hv : v.val<2) : G.Adj u (R.coord v) ∧ G.Adj R.opp (R.coord v) := by
  apply R.square.2.2
  have : v=0 ∨ v=1 := by omega
  rcases this with rfl|rfl <;> simp

theorem inner_data (H : Hyp G u) : R.opp∈secondLayer G u ∧
    (nbr G (firstLayer G u) R.opp)={R.coord 0,R.coord 1} ∧
    (∀ w∈secondLayer G u,(nbr G (firstLayer G u) w).card=1+if w=R.opp then 1 else 0) := by
  have hz : R.opp ∈ secondLayer G u := by
    obtain ⟨h0,h0'⟩ := R.corners 0 (by decide)
    exact mem_filter.mpr ⟨adj_active G h0',R.square.1,no_triangle G H.near H.max_degree H.edges.ge h0.symm h0'.symm,
      _,h0,h0'.symm⟩
  have hp : ({R.coord 0,R.coord 1} : Finset V) ⊆ nbr G (firstLayer G u) R.opp := by
    intro q h; have hh := R.square.2.2 q h; exact (mem_nbr G).mpr ⟨by simpa [firstLayer] using hh.1,hh.2⟩
  have h2 : (nbr G (firstLayer G u) R.opp).card=2 := by
    have h := card_le_card hp; rw [card_pair R.flags] at h
    have hh := no_K23 G H.near H.max_degree H.edges R.square.1
    omega
  exact ⟨hz,(eq_of_subset_of_card_le hp (by rw [h2,card_pair R.flags])).symm,
    (double_parent_data G H.near H.max_degree H.edges H.reg hz h2.ge).2.1⟩

theorem opp_dir (H : Hyp G u) (v : Fin 5) : G.Adj (R.coord v) R.opp ↔ v.val<2 := by
  refine ⟨fun h => ?_,fun hv => (R.corners v hv).2.symm⟩
  have hh := (mem_nbr G).mpr ⟨R.toFrame.coord_mem v,h.symm⟩
  rw [(R.inner_data H).2.1,mem_insert,mem_singleton] at hh
  rcases hh with h|h <;> have := R.toFrame.coord_injective h <;> omega

def inner (H : Hyp G u) : Inner G u where
  toFrame := R.toFrame
  shared := {R.opp}
  second := singleton_subset_iff.mpr (R.inner_data H).1
  single := by intro w hw hne; simpa [show w≠R.opp from fun h => hne (mem_singleton.mpr h)] using (R.inner_data H).2.2 w hw
  clean := by
    intro z hz w hw he
    obtain rfl := mem_singleton.mp hz
    have h := clean_opposite_135 G H.near H.max_degree H.edges u R.opp (R.inner_data H).1 ⟨w,(mem_nbr G).mpr ⟨hw,he⟩⟩
    rw [(R.inner_data H).2.1,card_pair R.flags] at h; omega

theorem no_repeat (H : Hyp G u) (v : Fin 5) (hv : v.val<2) {x : V} (hx : x∈outer G u) : R.paths v x≤1 := by
  let w : Fin 5 := if v=0 then 1 else 0
  have hw : w.val<2 := by unfold w; split <;> decide
  have hne : R.coord w≠R.coord v := by
    intro he
    have hh := R.toFrame.coord_injective he
    unfold w at hh; split at hh <;> omega
  have hsq : SquareAt G (R.coord v) (R.coord w) {u,R.opp} := by
    refine ⟨hne,card_pair R.square.1.symm,?_⟩
    intro y hy; rcases mem_insert.mp hy with h|h
    · subst y; exact ⟨(R.corners v hv).1.symm,(R.corners w hw).1.symm⟩
    · obtain rfl := mem_singleton.mp h; exact ⟨(R.corners v hv).2.symm,(R.corners w hw).2.symm⟩
  by_contra! hn
  obtain ⟨P,hP⟩ := repeated_direction_square G (R.toFrame.coord_mem v) hx (by omega : 2≤R.paths v x)
  have he := (squares_vertex_disjoint G H.near H.max_degree H.edges hsq hP).1
  exact (outer_spec G hx).2.1 (he ▸ (R.corners w hw).1)

theorem special_dirs (H : Hyp G u) {x : V} (hx : x∈R.X) (v : Fin 5) (hv : v.val<2) : v∈R.dirset x := by
  apply (R.toFrame.via_pos v x).mp
  apply card_pos.mpr
  apply Exists.intro R.opp
  exact (mem_nbr G).mpr ⟨(mem_nbr G).mpr ⟨(R.inner_data H).1,(R.opp_dir H v).mpr hv⟩,((mem_nbr G).mp hx).2.symm⟩

theorem weight_eq (H : Hyp G u) {x : V} (hx : x∈outer G u) :
    weight G u x=a G u x+(if x∈R.X then 1 else 0) :=
  congrArg (_+·) ((square_budget G H.near H.max_degree H.edges R.square).q_count x hx)

theorem total_paths (H : Hyp G u) (v : Fin 5) :
    (∑ x∈outer G u,R.paths v x)+R.inc v=(if v.val<2 then 15 else 16) := by
  have hh := direction_paths_budget G H.near H.max_degree H.edges H.reg (R.toFrame.coord_mem v)
  rw [sum_congr (s₁:=nbr G (secondLayer G u) (R.coord v)) rfl (g:=fun w => if w=R.opp then 1 else 0) (fun w hw => by
    rw [(R.inner_data H).2.2 w ((mem_nbr G).mp hw).1]; omega)] at hh
  simp only [sum_ite_eq',mem_nbr,(R.inner_data H).1,true_and,R.opp_dir H] at hh
  change (∑ x∈outer G u,R.paths v x)+R.inc v+_=16 at hh
  split_ifs at * <;> omega

theorem child_paths (H : Hyp G u) {x : V} (hx : x∈outer G u) (v : Fin 5) :
    (nbr G ((R.inner H).child v) x).card + (if x∈R.X ∧ v.val<2 then 1 else 0)=R.paths v x := by
  let A := nbr G (nbr G (secondLayer G u) (R.coord v)) x
  have hh : nbr G ((R.inner H).child v) x=A.erase R.opp := by ext y; simp [A,inner,Inner.child,mem_nbr,and_assoc,and_left_comm]
  have he : R.opp∈A ↔ x∈R.X ∧ v.val<2 := by
    simp [A,X,special,mem_nbr,(R.inner_data H).1,R.opp_dir H,hx,G.adj_comm R.opp x,and_comm]
  rw [hh]
  change (A.erase R.opp).card+_=A.card
  by_cases h : R.opp∈A
  · rw [if_pos (he.mp h)]; exact card_erase_add_one h
  · rw [if_neg (he.not.mp h),erase_eq_of_notMem h,Nat.add_zero]

theorem child_card (H : Hyp G u) (v : Fin 5) :
    ((R.inner H).child v).card=if v.val<2 then 3 else 4 := by
  let A := nbr G (secondLayer G u) (R.coord v)
  have hc : A.card=4 := (first_saturated G H.near H.max_degree H.edges.ge H.reg _ (R.toFrame.coord_mem _)).1
  have he : R.opp∈A ↔ v.val<2 := by simp [A,mem_nbr,(R.inner_data H).1,R.opp_dir H]
  change (A\{R.opp}).card=_
  rw [sdiff_singleton_eq_erase]
  by_cases h : v.val<2
  · rw [if_pos h,card_erase_of_mem (he.mpr h),hc]
  · simp [h,erase_eq_of_notMem (he.not.mpr h),hc]

end Root
end
end H35SquareGraph
