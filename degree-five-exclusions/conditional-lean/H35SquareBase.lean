import H35Descriptors
import H35FreeCost

namespace H35SquareGraph
open H35 H35Chart H35Enum H35Sq Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

theorem multi_same (n : Nat) (xs : List Nat) : H35Sq.multi n xs=H35Free.multisets n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp only [H35Sq.multi,H35Free.multisets,ih]

namespace Root
variable (R : Root G u)

def specialList := H35FreeGraph.byCode R.X R.desc
def abCode := if h : R.abnormal.Nonempty then R.desc h.choose else 0
def base : H35Sq.Shape := ⟨R.specialList.map R.desc,R.abCode,[]⟩
def tag (x : V) :=
  if x∈R.X then 20+R.specialList.idxOf x else if x∈R.abnormal then 23 else R.ordTag x

theorem special_perm : R.specialList.Perm R.X.toList := H35FreeGraph.byCode_perm ..
theorem mem_specialList (x : V) : x∈R.specialList ↔ x∈R.X := R.special_perm.mem_iff.trans mem_toList
theorem three_specials (H : Hyp G u) : R.specialList.length=3 := by
  rw [R.special_perm.length_eq,length_toList]
  exact (square_budget G H.near H.max_degree H.edges R.square).special_card

theorem ab_cases (H : Hyp G u) :
    let N := R.outside.filter (fun x => a G u x=4)
    let D := R.outside.filter (fun x => a G u x=3 ∧ 0<duplicates G u x)
    R.abnormal.card=N.card+D.card ∧
    ((R.threes.card=0 ∧ N.card=0 ∧ D.card=0 ∧ twiceSlack G u=2*R.twos.card) ∨
     (R.threes.card=1 ∧ N.card=0 ∧ D.card=0 ∧ R.twos.card=2 ∧ twiceSlack G u=4) ∨
     (R.threes.card=0 ∧ N.card=0 ∧ D.card=1 ∧ 2≤R.twos.card ∧ twiceSlack G u=2*R.twos.card) ∨
     (R.threes.card=0 ∧ N.card=1 ∧ D.card=0 ∧ R.twos.card=3 ∧ twiceSlack G u=2)) := by
  dsimp only
  refine ⟨?_,(square_exception_cases G H.near H.max_degree H.edges R.square H.pentagon).1⟩
  rw [← card_union_of_disjoint (s:=R.outside.filter (fun x => a G u x=4))
    (t:=R.outside.filter (fun x => a G u x=3 ∧ 0<duplicates G u x))
    (disjoint_left.mpr (fun x hx hy => by have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega))]
  congr 1; ext x; simp only [abnormal,mem_filter,mem_union]; tauto

theorem ab_le_one (H : Hyp G u) : R.abnormal.card≤1 := by
  obtain ⟨hc,h⟩ := R.ab_cases H
  rcases h with h|h|h|h <;> omega

theorem ab_desc (H : Hyp G u) {x : V} (hx : x∈R.abnormal) : R.abCode=R.desc x := by
  have hn : R.abnormal.Nonempty := ⟨x,hx⟩
  have he : hn.choose=x := card_le_one.mp (R.ab_le_one H) _ hn.choose_spec _ hx
  simp [abCode,hn,he]

theorem x_outer : R.X ⊆ outer G u := filter_subset _ _
theorem ab_outer : R.abnormal ⊆ outer G u := (filter_subset _ _).trans sdiff_subset

theorem sp_count (H : Hyp G u) (n : Nat) :
    R.base.sp.countP (fun d => pa d==n)=(R.X.filter (fun x => a G u x=n)).card := by
  change (R.specialList.map R.desc).countP _=_
  rw [List.countP_map,R.special_perm.countP_congr (p':=fun x => a G u x==n) (fun x hx => by
    simp [Function.comp_def,(R.desc_info H (R.x_outer ((R.mem_specialList x).mp hx))).1]),countP_fin]
  simp

theorem base_mem (H : Hyp G u) : R.base∈bases := by
  have hl := R.three_specials H
  have hsp : R.base.sp∈multi 3 (sortNums specials) := by
    rw [multi_same,← show R.base.sp.length=3 by simpa [base] using hl]
    apply H35FreeGraph.multi_complete _ _ (H35FreeGraph.byCode_sorted ..) (by decide +kernel)
    intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    obtain hx := (R.mem_specialList x).mp hx
    have hh := R.classified H (R.x_outer hx)
    rw [if_pos hx] at hh
    exact (by decide +kernel : ∀ a∈specials,a∈sortNums specials) _ hh
  apply List.mem_flatMap.mpr
  refine ⟨R.base.sp,hsp,?_⟩
  let b : H35Sq.Shape := ⟨R.base.sp,0,[]⟩
  have h3 : H35Sq.threes b=R.threes.card := R.sp_count H 3
  have h2 : H35Sq.twos b=R.twos.card := R.sp_count H 2
  obtain ⟨hcard,hcases⟩ := R.ab_cases H
  have hbound : ¬(H35Sq.threes b>1 || 2*H35Sq.threes b>H35Sq.twos b)=true := by
    simp only [Bool.or_eq_true,decide_eq_true_eq,h2,h3]; rcases hcases with h|h|h|h <;> omega
  change R.base∈(if _ then [] else b :: _ ++ _)
  rw [if_neg hbound]
  by_cases hA : R.abnormal.Nonempty
  · let x := hA.choose
    have hx : x∈R.abnormal := hA.choose_spec
    have hh := mem_filter.mp hx
    obtain ⟨hu,hX⟩ := mem_sdiff.mp hh.1
    have hc := R.classified H hu
    have he : R.base={b with ab := R.desc x} := by show _=H35Sq.Shape.mk _ _ _; dsimp [base,b]; rw [R.ab_desc H hx]
    apply List.mem_cons_of_mem
    rcases hh.2 with h4|⟨ha,hd⟩
    · have hp : 0<(R.outside.filter (fun z => a G u z=4)).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hh.1,h4⟩⟩
      have hpar : H35Sq.threes b=0 ∧ H35Sq.twos b=3 := by rw [h2,h3]; rcases hcases with h|h|h|h <;> omega
      apply List.mem_append_right
      rw [if_pos hpar,he]
      exact List.mem_map.mpr ⟨_,by simpa [hX,h4] using hc,rfl⟩
    · have hp : 0<(R.outside.filter (fun z => a G u z=3 ∧ 0<duplicates G u z)).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hh.1,ha,hd⟩⟩
      have hpar : H35Sq.threes b=0 ∧ 2≤H35Sq.twos b := by rw [h2,h3]; rcases hcases with h|h|h|h <;> omega
      apply List.mem_append_left
      rw [if_pos hpar,he]
      exact List.mem_map.mpr ⟨_,by simpa [hX,ha,hd] using hc,rfl⟩
  · apply List.mem_cons.mpr; left
    simp [b,base,abCode,hA]

theorem tag_info (H : Hyp G u) {x : V} (hx : x∈outer G u) :
    R.tag x∈vertices R.base ∧ description R.base (R.tag x)=R.desc x ∧
    (H35Sq.special (R.tag x)=true ↔ x∈R.X) := by
  by_cases hX : x∈R.X
  · have hs := (R.mem_specialList x).mpr hX
    have hidx := List.idxOf_lt_length_of_mem hs
    have hh : R.specialList.idxOf x<3 := (R.three_specials H) ▸ hidx
    have htag : R.tag x=20+R.specialList.idxOf x := by simp [tag,hX]
    rw [htag]
    refine ⟨List.mem_range.mpr (by split <;> omega),?_,by simp [H35Sq.special,hX]; omega⟩
    simp [description,base,show 20+R.specialList.idxOf x≠23 by omega,getElem!_pos,hidx,List.getElem_idxOf]
  · by_cases hA : x∈R.abnormal
    · have had := (R.desc_info H hx).1
      have hap := (R.dup_bound H hx).2.1
      have hn : R.abCode≠0 := by rw [R.ab_desc H hA]; intro he; rw [he] at had; change 0=_ at had; omega
      have hd : R.desc x≠0 := (R.ab_desc H hA) ▸ hn
      simp [tag,hX,hA,vertices,base,hd,description,H35Sq.special,R.ab_desc H hA]
    · obtain ⟨ht,he,_⟩ := R.standard_ordinary H hx hX hA
      simp only [tag,hX,hA,ite_false]
      refine ⟨List.mem_range.mpr (by split <;> omega),by simp [description,ht,he],by simp [H35Sq.special,hX]; omega⟩

end Root
end
end H35SquareGraph
