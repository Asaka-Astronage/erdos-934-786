import H35DemandDefs
namespace H35Label
open H35SAT H35Recipe H35Gadgets
theorem matrix_by_class_of_check (cells_checked : ∀ k, cellsCheck k=true) (k : Fin 50) {a b : Nat} (ha : a<54) (hb : b<54) :
    adj (matrix (H35SAT.profile k)) a b = expectBit (rootRecipe k) a b := by
  have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (cells_checked k) a (mem_all.mpr ha)) b (mem_all.mpr hb))
  simp only [cache54_at _ ha,cache54_at _ hb] at h
  unfold expectBit
  split at h <;> rename_i he <;> rw [he] <;> exact h

theorem side_names_congr (s : Side) (f g : Nat → Nat) (h : ∀ n<54,f n=g n) : s.names f=s.names g := by
  cases s with
  | atName => rfl
  | colors cs =>
    unfold Side.names
    apply List.filter_congr
    intro n hn
    rw [h n (mem_all.mp hn)]

theorem demand_pairs_cache (d : Demand) (f : Nat → Nat) : d.pairs (lookup (table54 f))=d.pairs f :=
  congrArg₂ List.product (side_names_congr d.left _ f (fun _ hn => cache54_at _ hn))
    (side_names_congr d.right _ f (fun _ hn => cache54_at _ hn))

set_option maxHeartbeats 2000000 in
theorem demand_of_limit_of_check (demands_checked : ∀ k, demandsCheck k=true) (k : Fin 50) {l : List Edge × Nat} (hl : l ∈ rawLimits k) :
    ∃ d ∈ demands (rootRecipe k), d.agrees (coordName (rootRecipe k)) l := by
  let ds := demands (rootRecipe k)
  let ls := rawLimits k
  obtain ⟨hlen,hh⟩ := Bool.and_eq_true_iff.mp (demands_checked k)
  have hlen' : ls.length=ds.length := beq_iff_eq.mp hlen
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hl
  change i < ls.length at hi
  let d := ds[i]'(hlen' ▸ hi)
  have hp : (ls[i],d) ∈ ls.zip ds := by
    exact List.mem_iff_getElem.mpr ⟨i,by simpa [List.length_zip,hlen'] using (show i<ds.length by omega),by simp [d]⟩
  have h := List.all_eq_true.mp hh _ hp
  obtain ⟨he,hm⟩ := Bool.and_eq_true_iff.mp h
  have hdm : d∈ds := List.getElem_mem _
  refine ⟨d,hdm,beq_iff_eq.mp he,?_⟩
  change (ls[i].1.map unordered).Perm ((d.pairs (coordName (rootRecipe k))).map unordered)
  have hpairs := of_decide_eq_true hm
  change (ls[i].1.map unordered).Perm ((d.pairs (lookup (table54 (coordName (rootRecipe k))))).map unordered) at hpairs
  exact (demand_pairs_cache d (coordName (rootRecipe k))) ▸ hpairs

end H35Label
