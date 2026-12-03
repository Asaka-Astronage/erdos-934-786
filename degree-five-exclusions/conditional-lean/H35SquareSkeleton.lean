import H35SquareChoices
import H35SquareBase
namespace H35Sq
open H35Enum
theorem sortNums_eq (xs : List Nat) : sortNums xs=xs.insertionSort (·≤·) := by
  have hi : insertNum=List.orderedInsert (·≤·) := by
    funext a l; induction l with
    | nil => rfl
    | cons x xs ih => simp only [insertNum,List.orderedInsert_cons,ih]
  simp [sortNums,List.insertionSort,hi]
theorem sort_perm_eq {xs es : List Nat} (h : xs.Perm es) (hord : es.Pairwise (·≤·)) : sortNums xs=es := by
  rw [sortNums_eq]; exact ((List.perm_insertionSort _ _).trans h).eq_of_pairwise' (List.pairwise_insertionSort ..) hord

theorem positive_of_edges {b : Shape} (hb : b∈bases) {es : List Nat}
    (hs : es.Pairwise (·≤·)) (ha : ∀ e∈es,e∈alphabet b) (hOK : auxOK b es=true) :
    {b with es}∈positive b := by
  have hchecked := Bool.and_eq_true_iff.mp (List.all_eq_true.mp choices_checked _ hb)
  have entryOK (e : Nat) (he : e∈es) := List.all_eq_true.mp hchecked.2 _ (ha _ he)
  let links := es.filter (took b)
  let more := es.filter (fun e => !took b e)
  have hn (e : Nat) (he : e∈more) : e∈rr b ∧ cost b e=1 := by
    obtain ⟨he,hno⟩ := List.mem_filter.mp he
    have hv := entryOK e he
    simp only [Bool.not_eq_true'] at hno
    simp only [entry,hno,Bool.false_eq_true,ite_false,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hv
    exact hv
  have hp : (links++more).Perm es := List.filter_append_perm .. 
  have hu := (hp.map (cost b)).sum_eq
  rw [List.map_append,List.sum_append,List.map_congr_left (l:=more) (g:=fun _ => 1) (fun x hx => (hn x hx).2)] at hu
  simp only [List.map_const',List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_one] at hu
  obtain ⟨h12,hforce⟩ := Bool.and_eq_true_iff.mp hOK
  obtain ⟨hcost,hdeg⟩ := Bool.and_eq_true_iff.mp h12
  have hc := beq_iff_eq.mp hcost
  have hext : more∈multi (excess b-(links.map (cost b)).sum) (rr b) := by
    rw [H35SquareGraph.multi_same,show excess b-(links.map (cost b)).sum=more.length by omega]
    exact H35FreeGraph.multi_complete _ _ (hs.sublist List.filter_sublist) (of_decide_eq_true hchecked.1) (fun _ h => (hn _ h).1)
  have hlinks : ∃ l∈linkList b,l.Perm links := by
    cases hf : forced b with
    | none =>
      refine ⟨[],by simp [linkList,hf],?_⟩
      simp [links,took,hf]
    | some f =>
      let ys := (links.map (mate f)).mergeSort
      have hpY : ys.Perm (links.map (mate f)) := List.mergeSort_perm ..
      have getEntry (e : Nat) (he : e∈links) : mate f e∈nearTags b f ∧ edgeCode f (mate f e)=e := by
        obtain ⟨hm,hy⟩ := List.mem_filter.mp he
        have hv := entryOK _ hm
        simpa only [entry,hy,ite_true,hf,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] using hv
      have hsY : ys∈multi ys.length (nearTags b f) := by
        rw [H35SquareGraph.multi_same]
        apply H35FreeGraph.multi_complete _ _ (List.pairwise_mergeSort' ..)
        · exact List.Pairwise.sublist List.filter_sublist List.pairwise_lt_range
        · intro y hy; obtain ⟨e,he,rfl⟩ := List.mem_map.mp (hpY.mem_iff.mp hy); exact (getEntry _ he).1
      rw [hf] at hforce
      have h := Bool.and_eq_true_iff.mp hforce
      have hl : ys.length=degree es f := by
        rw [hpY.length_eq,List.length_map,degree,List.countP_eq_length_filter]
        have ht : took b=touch f := by funext e; simp [took,hf]
        change (es.filter (took b)).length=(es.filter (touch f)).length
        rw [ht]
      rw [hl,beq_iff_eq.mp h.1] at hsY
      have hcs : ys.countP special≤1 := by
        rw [hpY.countP_eq,List.countP_map,List.countP_filter]
        apply le_trans _ (of_decide_eq_true h.2)
        apply le_of_eq; apply List.countP_congr; intro e he
        simp only [took,hf,Option.any_some,touch,mate,Function.comp_apply]
        by_cases ha : e/24=f <;> by_cases hb : e%24=f <;> simp_all [beq_iff_eq,beq_eq_false_iff_ne]
      refine ⟨ys.map (edgeCode f),?_,?_⟩
      · simp only [linkList,hf,List.mem_map,List.mem_filter]
        exact ⟨ys,⟨hsY,decide_eq_true hcs⟩,rfl⟩
      · apply (hpY.map (edgeCode f)).trans
        rw [List.map_map]
        apply List.Perm.of_eq
        exact (List.map_congr_left (g:=id) (fun e he => (getEntry e he).2)).trans (List.map_id _)
  obtain ⟨ls,hls,hperm⟩ := hlinks
  have heq := (hperm.map (cost b)).sum_eq
  change _∈(linkList b).flatMap (fun es0 =>
    let used := (es0.map (cost b)).sum
    if used>excess b then [] else (multi (excess b-used) (rr b)).filterMap fun extra =>
      let all := sortNums (es0++extra)
      if [20,21,22].all (fun v => degree all v≤5-pa (description b v)) then some {b with es:=all} else none)
  apply List.mem_flatMap.mpr
  refine ⟨ls,hls,?_⟩
  rw [if_neg (by omega : ¬(ls.map (cost b)).sum>excess b),heq]
  apply List.mem_filterMap.mpr
  exact ⟨more,hext,by simp [sort_perm_eq ((hperm.append_right _).trans hp) hs,hdeg]⟩
end H35Sq
