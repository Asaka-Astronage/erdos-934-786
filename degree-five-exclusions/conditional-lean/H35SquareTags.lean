import H35SquareBase
import H35SquarePred
namespace H35SquareGraph
open H35 H35Chart H35Enum H35Sq H35Label Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
namespace Root
variable (R : Root G u)

def fiber (t : Nat) := (outer G u).filter (fun x => R.tag x=t)
def count (t : Nat) := (R.fiber t).card
def code (e : V×V) := edgeCode (R.tag e.1) (R.tag e.2)
def edgeList := ((positiveEdges G u).toList.map R.code).mergeSort
def cfg := {R.base with es:=R.edgeList}
def decode (e : Nat) := (e/24,e%24)
theorem bound (H : Hyp G u) {x : V} (hx : x∈outer G u) : R.tag x<24 := by
  have h := List.mem_range.mp (R.tag_info H hx).1; unfold vertices at *; split at h <;> omega

theorem paths_at (H : Hyp G u) {x : V} (hx : x∈outer G u) (v : Fin 5) :
    R.paths v x=pathVec (description R.base (R.tag x)) v.val := by
  rw [(R.tag_info H hx).2.1]; exact (R.desc_info H hx).2.2.2 v

theorem weight_at (H : Hyp G u) {x : V} (hx : x∈outer G u) :
    H35Sq.weight R.base (R.tag x)=H35.weight G u x := by
  rw [H35Sq.weight,(R.tag_info H hx).2.1,(R.desc_info H hx).1,R.weight_eq H hx]
  have hh := (R.tag_info H hx).2.2
  cases h : H35Sq.special (R.tag x) <;> simp_all

theorem a_at (H : Hyp G u) {x : V} (hx : x∈outer G u) :
    pa (description R.base (R.tag x))=a G u x := by rw [(R.tag_info H hx).2.1,(R.desc_info H hx).1]

theorem tag_sp (H : Hyp G u) {x : V} (hx : x∈outer G u) (t : Nat) (ht : t<3) :
    R.tag x=20+t ↔ x∈R.specialList ∧ R.specialList.idxOf x=t := by
  by_cases h : x∈R.X
  · simp [tag,h,R.mem_specialList]
  · have hh := (R.tag_info H hx).2.2
    have hn : R.tag x≠20+t := fun he => h (hh.mp (by rw [he]; simp [H35Sq.special]; omega))
    simp [hn,h,R.mem_specialList]
theorem tag_ab (H : Hyp G u) {x : V} (hx : x∈outer G u) : R.tag x=23 ↔ x∈R.abnormal := by
  by_cases h : x∈R.X
  · have hn : x∉R.abnormal := fun hh => (mem_sdiff.mp (mem_filter.mp hh).1).2 h
    have hi := List.idxOf_lt_length_of_mem ((R.mem_specialList x).mpr h)
    rw [R.three_specials H] at hi
    simp [tag,h,hn]; omega
  · by_cases h' : x∈R.abnormal
    · simp [tag,h,h']
    · have hh := (R.standard_ordinary H hx h h').1
      simp [tag,h,h']; omega

theorem sp_fiber (H : Hyp G u) (t : Nat) (ht : t<3) :
    R.fiber (20+t)={R.specialList[t]'(by rw [R.three_specials H];exact ht)} := by
  have hh : t<R.specialList.length := (R.three_specials H).symm ▸ ht
  have hn : R.specialList.Nodup := R.special_perm.nodup_iff.mpr R.X.nodup_toList
  ext x
  simp only [fiber,mem_singleton,mem_filter]
  constructor
  · rintro ⟨hx,he⟩
    obtain ⟨hs,hi⟩ := (R.tag_sp H hx t ht).mp he
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hs)]
    congr 1
  · rintro rfl
    have hm := List.getElem_mem hh
    have hu := R.x_outer ((R.mem_specialList _).mp hm)
    exact ⟨hu,(R.tag_sp H hu t ht).mpr ⟨hm,hn.idxOf_getElem ..⟩⟩

theorem ab_fiber (H : Hyp G u) : R.fiber 23=R.abnormal := by
  ext x; simp only [fiber,mem_filter]
  exact ⟨fun ⟨hu,hh⟩ => (R.tag_ab H hu).mp hh,fun hh => ⟨R.ab_outer hh,(R.tag_ab H (R.ab_outer hh)).mpr hh⟩⟩

theorem ab_count (H : Hyp G u) : R.count 23=(R.base.ab != 0).toNat := by
  rw [count,R.ab_fiber H]
  by_cases h : R.abnormal.Nonempty
  · have ha := (R.desc_info H (R.ab_outer h.choose_spec)).1
    have hp := (R.dup_bound H (R.ab_outer h.choose_spec)).2.1
    have hn : R.desc h.choose≠0 := by intro he; rw [he] at ha; change 0=_ at ha; omega
    have h1 := R.ab_le_one H; have h2 := card_pos.mpr h
    have hv : R.base.ab≠0 := (R.ab_desc H h.choose_spec).trans_ne hn
    rw [bne_iff_ne.mpr hv]; change R.abnormal.card=1; omega
  · simp [base,abCode,h,not_nonempty_iff_eq_empty.mp h]

theorem tag_unique (H : Hyp G u) {t : Nat} (ht : 20≤t) : (R.fiber t).card≤1 := by
  by_cases h : t<23
  · have he : t=20+(t-20) := by omega
    rw [he,R.sp_fiber H _ (by omega),card_singleton]
  · by_cases ht' : t=23
    · rw [ht',R.ab_fiber H]; exact R.ab_le_one H
    · have he : R.fiber t=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by
        obtain ⟨hu,he⟩ := mem_filter.mp hx; have := R.bound H hu; omega)
      simp [he]

theorem edge_perm : R.edgeList.Perm ((positiveEdges G u).toList.map R.code) := List.mergeSort_perm ..
theorem bag (H : Hyp G u) : ((positiveEdges G u).toList.map (tags R.tag)).Perm (R.edgeList.map decode) := by
  apply List.Perm.trans _ (R.edge_perm.map decode).symm
  apply List.Perm.of_eq
  rw [List.map_map]
  apply List.map_congr_left; intro e he
  obtain ⟨hx,hy,_,_⟩ := (mem_edgesIn G).mp (mem_filter.mp (mem_toList.mp he)).1
  have hl := R.bound H hx; have hr := R.bound H hy
  simp only [tags,decode,code,edgeCode,Function.comp_apply,Prod.mk.injEq]; omega

theorem twice_cost (H : Hyp G u) : 2*(R.edgeList.map (cost R.base)).sum=twiceSlack G u := by
  let U := outer G u
  let P := positiveEdges G u
  have hs := undirected_slack G u
  have he : (∑ e∈P,edgeExcess G u e)=∑ e∈edgesIn G U,edgeExcess G u e :=
    sum_subset (filter_subset _ _) (fun e he hn => by
      have hh : ¬0<edgeExcess G u e := fun hp => hn (mem_filter.mpr ⟨he,hp⟩); omega)
  change 2*(∑ e∈edgesIn G U,edgeExcess G u e)=_ at hs
  rw [← he] at hs
  rw [(R.edge_perm.map (cost R.base)).sum_eq,List.map_map]
  rw [← List.sum_toFinset _ P.nodup_toList]
  rw [← hs]
  apply congrArg (2*·)
  rw [Finset.toList_toFinset]
  apply sum_congr rfl; intro e he
  obtain ⟨hx,hy,_,_⟩ := (mem_edgesIn G).mp (mem_filter.mp he).1
  have hl := R.bound H hx; have hr := R.bound H hy
  have hmin : R.code e/24=min (R.tag e.1) (R.tag e.2) := by unfold code edgeCode; omega
  have hmax : R.code e%24=max (R.tag e.1) (R.tag e.2) := by unfold code edgeCode; omega
  simp only [Function.comp_apply,cost,hmin,hmax,edgeExcess]
  rcases le_total (R.tag e.1) (R.tag e.2) with h|h <;>
    simp [min_eq_left h,max_eq_right h,min_eq_right h,max_eq_left h,R.weight_at H hx,R.weight_at H hy,Nat.add_comm]

end Root
end
end H35SquareGraph
