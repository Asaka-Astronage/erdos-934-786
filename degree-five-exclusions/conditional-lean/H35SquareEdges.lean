import H35SquareTags
import H35SquareLaws
namespace H35SquareGraph.Root
open H35 H35Chart H35Enum H35Sq H35Label Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (R : Root G u)

theorem available (H : Hyp G u) {x y : V} (hx : x∈outer G u) (hy : y∈outer G u) (he : G.Adj x y) :
    admissible R.base (R.tag x) (R.tag y)=true ∧
    (orient x y∉positiveEdges G u → zeroOK R.base (R.tag x) (R.tag y)=true) ∧
    (zeroOK R.base (R.tag x) (R.tag y)=true → H35.weight G u x+H35.weight G u y=5 ∧
      forced R.base≠some (R.tag x) ∧ forced R.base≠some (R.tag y)) := by
  have law := List.all_eq_true.mp laws_checked _ (R.base_mem H)
  have h := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp law).1).2 _ (R.tag_info H hx).1) _ (R.tag_info H hy).1
  have hh : (dirs.all fun v => has (mask (description R.base (R.tag x))) v || has (mask (description R.base (R.tag y))) v)=true := by
    apply List.all_eq_true.mpr; intro v hv
    let j : Fin 5 := ⟨v,List.mem_range.mp hv⟩
    have hm : j∈R.dirset x ∪ R.dirset y := (R.toFrame.union_dirs H.near hx hy he) ▸ mem_univ _
    have hp (z : V) (hz : z∈outer G u) : j∈R.dirset z ↔ has (mask (description R.base (R.tag z))) v=true := by
      rw [(R.tag_info H hz).2.1,← (R.desc_info H hz).2.1]; simp [dirMask,j]
    exact Bool.or_eq_true_iff.mpr ((mem_union.mp hm).imp (hp _ hx).mp (hp _ hy).mp)
  have hn : (H35Sq.special (R.tag x) && H35Sq.special (R.tag y))=false := by
    apply Bool.eq_false_iff.mpr
    rintro h; obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    exact (square_budget G H.near H.max_degree H.edges R.square).independent _ ((R.tag_info H hx).2.2.mp h1) _ ((R.tag_info H hy).2.2.mp h2) he
  simp only [hh,hn,Bool.not_false,Bool.true_and,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,beq_iff_eq,bne_iff_ne,R.weight_at H hx,R.weight_at H hy] at h
  refine ⟨h.1.1,fun hno => h.1.2.resolve_left (fun hgt => hno (mem_filter.mpr ⟨orient_mem G hx hy he,by rw [orient_excess];omega⟩)),?_⟩
  intro hz
  have hr := h.2.resolve_left (by simp [hz])
  exact ⟨hr.1.1,hr.1.2,hr.2⟩

theorem diff_tags (H : Hyp G u) {x y : V} (hx : x∈outer G u) (hy : y∈outer G u) (he : G.Adj x y) :
    R.tag x≠R.tag y := by
  have h := (R.available H hx hy he).1
  exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

theorem in_alphabet (H : Hyp G u) {e : Nat} (he : e∈R.edgeList) : e∈alphabet R.base := by
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := List.mem_map.mp (R.edge_perm.mem_iff.mp he)
  obtain ⟨he,hcost⟩ := mem_filter.mp (mem_toList.mp hp)
  obtain ⟨hx,hy,ha,_⟩ := (mem_edgesIn G).mp he
  change 0<H35.weight G u x+H35.weight G u y-5 at hcost
  have build (x y : V) (hx : x∈outer G u) (hy : y∈outer G u) (ha : G.Adj x y)
      (lt : R.tag x<R.tag y) (hs : 5<H35.weight G u x+H35.weight G u y) : edgeCode (R.tag x) (R.tag y)∈alphabet R.base := by
    apply List.mem_flatMap.mpr
    refine ⟨_,(R.tag_info H hx).1,List.mem_filterMap.mpr ⟨_,(R.tag_info H hy).1,?_⟩⟩
    simp [lt,(R.available H hx hy ha).1,R.weight_at H hx,R.weight_at H hy,hs]
  have hn := R.diff_tags H hx hy ha
  rcases lt_or_gt_of_ne hn with ht|ht
  · exact build x y hx hy ha ht (by omega)
  · simpa [code,edgeCode,min_comm,max_comm] using build y x hy hx ha.symm ht (by omega)

theorem ab_four (H : Hyp G u) :
    pa R.base.ab=4 ↔ 0<(R.outside.filter (fun x => a G u x=4)).card := by
  constructor
  · intro hh
    by_cases h : R.abnormal.Nonempty
    · let x := h.choose
      have hx : x∈R.abnormal := h.choose_spec
      have hd := (R.desc_info H (R.ab_outer hx)).1
      change pa R.abCode=4 at hh; rw [R.ab_desc H hx,hd] at hh
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨(mem_filter.mp hx).1,hh⟩⟩
    · simpa [base,abCode,h,pa] using hh
  · intro h
    obtain ⟨x,hx⟩ := card_pos.mp h
    obtain ⟨hout,ha⟩ := mem_filter.mp hx
    have hab : x∈R.abnormal := mem_filter.mpr ⟨hout,Or.inl ha⟩
    change pa R.abCode=4
    rw [R.ab_desc H hab,(R.desc_info H (R.ab_outer hab)).1,ha]

theorem cost_eq (H : Hyp G u) : (R.edgeList.map (cost R.base)).sum=excess R.base := by
  have ht := R.twice_cost H
  obtain ⟨_,hh⟩ := R.ab_cases H
  have hd := R.ab_four H
  have h2 : H35Sq.twos R.base=R.twos.card := R.sp_count H 2
  by_cases h : pa R.base.ab=4
  · rw [excess,if_pos h]
    have := hd.mp h
    rcases hh with hh|hh|hh|hh <;> omega
  · rw [excess,if_neg h,h2]
    have := hd.not.mp h
    rcases hh with hh|hh|hh|hh <;> omega

end
end H35SquareGraph.Root
