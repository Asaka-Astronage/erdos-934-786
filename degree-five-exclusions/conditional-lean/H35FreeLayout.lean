import H35FreeOrient

namespace H35FreeGraph
open H35 H35Chart H35Enum Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

def byCode (S : Finset V) (f : V → Nat) := S.toList.mergeSort (fun a b => decide (f a≤f b))
theorem byCode_perm (S : Finset V) (f : V → Nat) : (byCode S f).Perm S.toList := List.mergeSort_perm ..
theorem byCode_sorted (S : Finset V) (f : V → Nat) : ((byCode S f).map f).Pairwise (·≤·) := by
  apply List.pairwise_map.mpr
  have hh := List.pairwise_mergeSort (le := fun a b => decide (f a≤f b))
    (fun a b c h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
    (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) S.toList
  simpa only [byCode,decide_eq_true_eq] using hh

structure Layout (F : Frame G u) where
  sat : List V
  joint : List V
  sat_perm : sat.Perm (satellites G u).toList
  joint_perm : joint.Perm (joined G u).toList
  sorted : (sat.map (satCode F)).Pairwise (·≤·)
  joint_form : joint=[] ∨ ∃ x y, joint=[x,y] ∧ x≠y ∧ missing F x=0 ∧ missing F y=1

theorem layout_exists (F : Frame G u) (hs : Standard F) : Nonempty (Layout F) := by
  let sats := byCode (satellites G u) (satCode F)
  by_cases hj : (joined G u).Nonempty
  · obtain ⟨x,y,hne,he,hx,hy⟩ := hs.joint hj
    refine ⟨⟨sats,[x,y],byCode_perm ..,?_,byCode_sorted ..,Or.inr ⟨_,_,rfl,hne,hx,hy⟩⟩⟩
    apply (List.perm_ext_iff_of_nodup (by simp [hne]) (joined G u).nodup_toList).mpr
    simp [he]
  · have he := not_nonempty_iff_eq_empty.mp hj
    exact ⟨⟨sats,[],byCode_perm ..,by simp [he],byCode_sorted ..,Or.inl rfl⟩⟩

namespace Layout
variable {F : Frame G u} (L : Layout F)

theorem mem_sat (x : V) : x∈L.sat ↔ x∈satellites G u := L.sat_perm.mem_iff.trans mem_toList
theorem mem_joint (x : V) : x∈L.joint ↔ x∈joined G u := L.joint_perm.mem_iff.trans mem_toList
theorem sat_nodup : L.sat.Nodup := L.sat_perm.nodup_iff.mpr (satellites G u).nodup_toList
theorem joint_nodup : L.joint.Nodup := L.joint_perm.nodup_iff.mpr (joined G u).nodup_toList

theorem lengths (H : Geometry G u) :
    L.sat.length+L.joint.length=nj G u 4-4*nj G u 1 ∧ L.sat.length+L.joint.length≤2 := by
  have hh := card_filter_add_card_filter_not (s:=rest G u) (p:=fun x => a G u (mate G u x)=4)
  have he : (joined G u).card+(satellites G u).card=(rest G u).card := hh
  have ha := L.sat_perm.length_eq
  have hb := L.joint_perm.length_eq
  rw [length_toList] at ha hb
  rw [H.remaining] at he
  have := H.small.2
  omega

def star (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) := if nj G u 1=0 then 5 else 0
def config : H35Free.Shape :=
  ⟨I G u,star G u,nj G u 5,L.sat.map (satCode F),L.joint.map (fun x => (missing F x).val),F.rrNumbers⟩
def tag (x : V) :=
  if F.tag x<20 then F.tag x else if a G u x=1 then 24 else if a G u x=5 then 26
  else if x∈leaves G u then 25 else if x∈L.joint then 22+L.joint.idxOf x else 20+L.sat.idxOf x

theorem ordinary (H : Geometry G u) {x : V} (hx : x∈outer G u) (ha : a G u x=2 ∨ a G u x=3) :
    L.tag x=F.tag x ∧ L.tag x<20 ∧ F.dirset x=Frame.maskTag (L.tag x) ∧ (L.tag x<10 ↔ a G u x=2) := by
  obtain ⟨hh,he,hf⟩ := F.tag_ordinary H.hb ha (H.distinct_dirs _ hx)
  simp [tag,hh,he,hf]

theorem sat_tag {x : V} (hx : x∈L.sat) : L.tag x=20+L.sat.idxOf x := by
  obtain ⟨hrest,ha⟩ := mem_filter.mp ((L.mem_sat x).mp hx)
  obtain ⟨hx4,hn⟩ := mem_sdiff.mp hrest
  have h4 := (mem_filter.mp hx4).2
  have hj : x∉L.joint := fun h => ha (mem_filter.mp ((L.mem_joint _).mp h)).2
  simp [tag,Frame.tag,h4,hn,hj]

theorem joint_tag {x : V} (hx : x∈L.joint) : L.tag x=22+L.joint.idxOf x := by
  obtain ⟨hr,ha⟩ := mem_filter.mp ((L.mem_joint x).mp hx)
  obtain ⟨hx4,hn⟩ := mem_sdiff.mp hr
  have h4 := (mem_filter.mp hx4).2
  simp [tag,Frame.tag,h4,hn,hx]

theorem center_tag {x : V} (hx : x∈level G u 1) : L.tag x=24 := by
  have h1 := (mem_filter.mp hx).2; simp [tag,Frame.tag,h1]
theorem iso_tag {x : V} (hx : x∈level G u 5) : L.tag x=26 := by
  have h5 := (mem_filter.mp hx).2; simp [tag,Frame.tag,h5]
theorem leaf_tag (H : Geometry G u) {x : V} (hx : x∈leaves G u) : L.tag x=25 := by
  have h4 := (mem_filter.mp (H.leaf_four hx)).2
  simp [tag,Frame.tag,h4,hx]

/-- The two ordinary classes, followed by all five exceptional classes. -/
theorem categories (H : Geometry G u) {x : V} (hx : x∈outer G u) :
    (a G u x=2 ∨ a G u x=3) ∨ x∈level G u 1 ∨ x∈level G u 5 ∨ x∈leaves G u ∨ x∈L.joint ∨ x∈L.sat := by
  have hh := H.degree _ hx
  have hn := H.nonzero _ hx
  by_cases ha : a G u x=4
  · by_cases hl : x∈leaves G u
    · tauto
    · have hr : x∈rest G u := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx,ha⟩,hl⟩
      by_cases hy : a G u (mate G u x)=4
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((L.mem_joint _).mpr (mem_filter.mpr ⟨hr,hy⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((L.mem_sat _).mpr (mem_filter.mpr ⟨hr,hy⟩))))))
  · have h : (a G u x=2 ∨ a G u x=3) ∨ a G u x=1 ∨ a G u x=5 := by omega
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hx,h⟩))
    · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨hx,h⟩)))

theorem sat_choices (H : Geometry G u) (hs : Standard F) :
    ((L.config.sat,L.config.joint)) ∈ H35Free.choices (nj G u 4-4*nj G u 1) (star G u) := by
  obtain ⟨hnum,hle⟩ := L.lengths H
  rw [← hnum]
  rcases L.joint_form with hj|⟨x,y,hj,hne,hx,hy⟩
  · rw [hj] at hle ⊢
    simp only [List.length_nil,Nat.add_zero] at hle ⊢
    have all (x : V) (hx : x∈L.sat) := H.sat_code_valid F ((L.mem_sat _).mp hx)
    have hstd : nj G u 1=0 → L.sat≠[] → ∃ w∈L.sat,satCode F w=0 ∨ satCode F w=14 := by
      intro hr hne
      obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨t,ht,h⟩ := hs.sat hr ⟨w,(L.mem_sat _).mp hw⟩
      exact ⟨t,(L.mem_sat _).mpr ht,h⟩
    generalize he : L.sat=xs at *
    cases xs with
    | nil => simp [config,he,hj,H35Free.choices]
    | cons x xs =>
      cases xs with
      | nil =>
        have hx := all x (by simp)
        by_cases hr : nj G u 1=0
        · obtain ⟨w,hw,hw'⟩ := hstd hr (by simp)
          simp only [List.mem_singleton] at hw
          subst w
          simp [config,he,hj,star,hr,H35Free.choices,hw']
        · simp [config,he,hj,star,hr,H35Free.choices,hx]
      | cons y ys =>
        have ht : ys=[] := by simpa using hle
        subst ys
        have hr : nj G u 1=0 := by
          have hh := H.histogram
          have hh' := L.lengths H
          rw [he,hj] at hh'; simp at hh'
          omega
        obtain ⟨w,hw,hw'⟩ := hstd hr (by simp)
        have hxy : satCode F x ≤ satCode F y := by simpa [he] using L.sorted
        have hm (t s : Nat) (ht : t=0 ∨ t=14) (hs : s∈H35Free.sourceSats) :
            (H35Enum.sortNums [t,s],[])∈H35Free.choices 2 5 :=
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨t,by simpa using ht,List.mem_map.mpr ⟨s,hs,rfl⟩⟩)
        have hsort : H35Enum.sortNums [satCode F x,satCode F y]=[satCode F x,satCode F y] :=
          by simp [sortNums,insertNum,hxy]
        change ((L.sat.map (satCode F)),L.joint.map _)∈_
        rw [he,hj]
        simp only [List.map_cons,List.map_nil,List.length_cons,List.length_nil,Nat.reduceAdd,star,hr,ite_true]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with hw|hw
        · subst w
          exact hsort ▸ hm _ _ hw' (all _ (by simp))
        · subst w
          have hswap : sortNums [satCode F y,satCode F x]=sortNums [satCode F x,satCode F y] :=
            by by_cases hh : satCode F y ≤ satCode F x
               · have heq := Nat.le_antisymm hh hxy; simp [heq]
               · simp [sortNums,insertNum,hxy,hh]
          exact (hswap.trans hsort) ▸ hm _ _ hw' (all _ (by simp))
  · have hsat : L.sat=[] := by
      by_contra hn
      obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ hn
      exact joint_no_satellite H ⟨x,(L.mem_joint _).mp (hj ▸ List.mem_cons_self)⟩ ⟨w,(L.mem_sat _).mp hw⟩
    simp [config,hsat,hj,hx,hy,H35Free.choices]
end Layout
end
end H35FreeGraph
