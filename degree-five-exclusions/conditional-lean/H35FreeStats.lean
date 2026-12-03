import H35FreeCost
import H35FreeCounts

namespace H35FreeGraph
open H35 H35Chart H35Enum Finset SimpleGraph
open scoped BigOperators

def specialPop (s : H35Free.Shape) (t : Nat) :=
  if t<22 then (decide (t-20<s.sat.length)).toNat else if t<24 then (decide (t-22<s.joint.length)).toNat else
  if t=24 then (decide (s.star<5)).toNat else if t=25 then 4*(decide (s.star<5)).toNat else if t=26 then s.iso else 0

def vec (s : H35Free.Shape) (t v : Nat) :=
  if t<10 then (hasDir t v).toNat else if t<20 then (!hasDir (t-10) v).toNat else
  if t<22 then (s.sat[t-20]?.getD 0/20 != v).toNat else if t<24 then (s.joint[t-22]?.getD 0 != v).toNat else
  if t=24 then (s.star == v).toNat else if t=25 then (s.star != v).toNat else if t=26 then 1 else 0

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
namespace Layout
variable {F : Frame G u} (L : Layout F)

def fiber (t : Nat) := (outer G u).filter (fun x => L.tag x=t)
def count (t : Nat) := (L.fiber t).card

theorem small_tags (H : Geometry G u) {x : V} {t : Nat} (hx : x∈outer G u) (ht : t<20) :
    L.tag x=t ↔ F.tag x=t := by unfold tag; split_ifs <;> omega

theorem ordinary_card (H : Geometry G u) {t : Nat} (ht : t<20) : L.count t=F.count t := by
  unfold count fiber Frame.count Frame.fiber
  congr 1; ext x; simp only [mem_filter]
  exact and_congr_right (fun hx => L.small_tags H hx ht)

theorem identify (H : Geometry G u) {x : V} (hx : x∈outer G u) :
    (∀ i<2, L.tag x=20+i ↔ x∈L.sat ∧ L.sat.idxOf x=i) ∧
    (∀ i<2, L.tag x=22+i ↔ x∈L.joint ∧ L.joint.idxOf x=i) ∧
    (L.tag x=24 ↔ x∈level G u 1) ∧ (L.tag x=25 ↔ x∈leaves G u) ∧ (L.tag x=26 ↔ x∈level G u 5) := by
  obtain ⟨_,hle⟩ := L.lengths H
  have hS (h : x∈L.sat) : L.tag x=20+L.sat.idxOf x ∧ L.sat.idxOf x<2 := ⟨L.sat_tag h,by have := List.idxOf_lt_length_of_mem h; omega⟩
  have hJ (h : x∈L.joint) : L.tag x=22+L.joint.idxOf x ∧ L.joint.idxOf x<2 := ⟨L.joint_tag h,by have := List.idxOf_lt_length_of_mem h; omega⟩
  have hc := L.center_tag (x:=x)
  have hl := L.leaf_tag H (x:=x)
  have hi := L.iso_tag (x:=x)
  rcases L.categories H hx with ho|h|h|h|h|h
  · have hh := (L.ordinary H hx ho).2.1; grind
  all_goals first | have := hc h; grind | have := hi h; grind | have := hl h; grind | have := hJ h; grind | have := hS h; grind

private theorem index_count (xs : List V) (hn : xs.Nodup) (i : Nat) (S : Finset V) (hinc : ∀ x∈xs,x∈S) :
    (S.filter (fun x => x∈xs ∧ xs.idxOf x=i)).card=(decide (i<xs.length)).toNat := by
  by_cases hi : i<xs.length
  · have he : S.filter (fun x => x∈xs ∧ xs.idxOf x=i)={xs[i]} := by
      ext x; simp only [mem_filter,mem_singleton]
      constructor
      · rintro ⟨_,hx,hei⟩
        have hget := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
        rw [← hget]
        congr 1
      · rintro rfl
        exact ⟨hinc _ (List.getElem_mem hi),List.getElem_mem hi,hn.idxOf_getElem ..⟩
    simp [hi,he]
  · have he : S.filter (fun x => x∈xs ∧ xs.idxOf x=i)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x hx
      obtain ⟨_,hx,he⟩ := mem_filter.mp hx
      exact hi (he ▸ List.idxOf_lt_length_of_mem hx)
    simp [hi,he]

theorem pop_extra (H : Geometry G u) {t : Nat} (ht : 20≤t) : L.count t=specialPop L.config t := by
  let U := outer G u
  have fiberEq (p : V → Prop) [DecidablePred p] (h : ∀ x∈U,L.tag x=t ↔ p x) :
      L.fiber t=U.filter p := by unfold fiber; ext x; simp only [mem_filter]; exact and_congr_right (h _)
  have subsetEq (S : Finset V) (hS : S⊆U) (h : ∀ x∈U,L.tag x=t ↔ x∈S) : L.fiber t=S := by
    rw [fiberEq (·∈S) h]; exact filter_mem_eq_inter.trans (inter_eq_right.mpr hS)
  unfold count
  by_cases h22 : t<22
  · let i := t-20
    have hi : i<2 := by dsimp [i]; omega
    have he : 20+i=t := by dsimp [i]; omega
    have h := fiberEq _ (fun x hx => he ▸ (L.identify H hx).1 i hi)
    rw [h,index_count L.sat L.sat_nodup i U (fun x hx => (mem_filter.mp (L.sat_data H hx).1).1)]
    simp [specialPop,h22,config,i]
  by_cases h24 : t<24
  · let i := t-22
    have hi : i<2 := by dsimp [i]; omega
    have he : 22+i=t := by dsimp [i]; omega
    have h := fiberEq _ (fun x hx => he ▸ (L.identify H hx).2.1 i hi)
    rw [h,index_count L.joint L.joint_nodup i U (fun x hx => (mem_filter.mp (mem_sdiff.mp
      (mem_filter.mp ((L.mem_joint _).mp hx)).1).1).1)]
    simp [specialPop,h22,h24,config,i]
  by_cases ht24 : t=24
  · subst t
    rw [subsetEq _ (filter_subset _ _) (fun x hx => (L.identify H hx).2.2.1)]
    change nj G u 1=_
    have := H.small.1
    unfold specialPop config star; dsimp; split_ifs <;> simp_all <;> omega
  by_cases ht25 : t=25
  · subst t
    rw [subsetEq (leaves G u) (filter_subset _ _) (fun x hx => (L.identify H hx).2.2.2.1),H.leaf_count]
    have := H.small.1
    unfold specialPop config star; dsimp; split_ifs <;> simp_all <;> omega
  by_cases ht26 : t=26
  · subst t
    rw [subsetEq _ (filter_subset _ _) (fun x hx => (L.identify H hx).2.2.2.2)]
    rfl
  · have h : L.fiber t=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      have := (L.info H hx).1
      omega)
    simp [h,specialPop,h22,h24,ht24,ht25,ht26]

theorem paths (H : Geometry G u) (std : Standard F) {x : V} (hx : x∈outer G u) (v : Fin 5) :
    F.paths v x=vec L.config (L.tag x) v.val := by
  have hx0 := H.distinct_dirs _ hx
  have hl := L.lengths H
  rcases L.categories H hx with ho|hc|hi|hlf|hj|hs
  · obtain ⟨he,ht,_,_⟩ := L.ordinary H hx ho
    have h := F.paths_ordinary H.hb ho hx0 ⟨0,0,0,[]⟩ v
    rw [← he] at h
    by_cases hh : L.tag x<10 <;> simpa [vec,H35Chart.vec,ht,hh] using h
  · have h1 := (mem_filter.mp hc).2
    have hm := lone_eq ((H.dir_card F hx).trans h1)
    change F.dirset x={centerDir F x} at hm
    have hne : nj G u 1≠0 := (card_pos.mpr ⟨x,hc⟩).ne'
    rw [F.paths_nodup hx0,hm,std.center _ hc,L.center_tag hc]
    fin_cases v <;> simp [vec,config,star,hne]
  · have hh : F.dirset x=univ := eq_of_subset_of_card_le (subset_univ _) (by rw [H.dir_card F hx,(mem_filter.mp hi).2]; decide)
    simp [F.paths_nodup hx0,hh,L.iso_tag hi,vec]
  · obtain ⟨c,hc⟩ := (mem_filter.mp hlf).2
    obtain ⟨hc,hxc⟩ := (mem_nbr G).mp hc
    have hc' := lone_eq ((H.dir_card F (mem_filter.mp hc).1).trans (mem_filter.mp hc).2)
    change F.dirset c={centerDir F c} at hc'
    rw [std.center c hc] at hc'
    have hset := Frame.complements _ _ (by rw [H.dir_card F (mem_filter.mp hc).1,H.dir_card F hx,(mem_filter.mp hc).2,(mem_filter.mp (H.leaf_four hlf)).2])
      (H.coverDirs F c (mem_filter.mp hc).1 _ hx hxc.symm)
    have hne : nj G u 1≠0 := (card_pos.mpr ⟨c,hc⟩).ne'
    rw [L.leaf_tag H hlf,F.paths_nodup hx0,hset,hc']
    fin_cases v <;> simp [vec,config,star,hne]
  · have hx4 := (mem_sdiff.mp (mem_filter.mp ((L.mem_joint _).mp hj)).1).1
    have hidx := List.idxOf_lt_length_of_mem hj
    let i := L.joint.idxOf x
    have hi : i<2 := by dsimp [i]; omega
    have hg : L.config.joint[i]?.getD 0 = (missing F x).val := by simp [config,i,getElem!_pos,hidx,List.getElem_idxOf hidx]
    rw [L.joint_tag hj,F.paths_nodup hx0,H.missing_set F hx4]
    change (if v∈univ\{missing F x} then 1 else 0)=vec L.config (22+i) v.val
    simp only [vec,show ¬22+i<10 by omega,show ¬22+i<20 by omega,show ¬22+i<22 by omega,
      show 22+i<24 by omega,ite_false,ite_true,Nat.add_sub_cancel_left,hg,mem_sdiff,mem_univ,true_and,mem_singleton]
    by_cases he : v=missing F x
    · subst v; simp
    · simp [he,bne_iff_ne.mpr (fun hh => he (Fin.ext hh.symm))]
  · obtain ⟨hx4,hy,_,ha⟩ := L.sat_data H hs
    have ht := (L.ordinary H hy ha).2.1
    rw [(L.ordinary H hy ha).1] at ht
    have hidx := List.idxOf_lt_length_of_mem hs
    let i := L.sat.idxOf x
    have hi : i<2 := by dsimp [i]; omega
    have hg : L.config.sat[i]?.getD 0 /20=(missing F x).val := by
      simp [config,i,getElem!_pos,hidx,List.getElem_idxOf hidx,satCode]; omega
    rw [L.sat_tag hs,F.paths_nodup hx0,H.missing_set F hx4]
    change (if v∈univ\{missing F x} then 1 else 0)=vec L.config (20+i) v.val
    simp only [vec,show ¬20+i<10 by omega,show ¬20+i<20 by omega,show 20+i<22 by omega,
      ite_false,ite_true,Nat.add_sub_cancel_left,hg,mem_sdiff,mem_univ,true_and,mem_singleton]
    by_cases he : v=missing F x
    · subst v; simp
    · simp [he,bne_iff_ne.mpr (fun hh => he (Fin.ext hh.symm))]
end Layout
end
end H35FreeGraph
