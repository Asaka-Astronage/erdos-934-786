import H35Exceptional
import H35SketchCounts

namespace H35Chart.Frame
open H35 H35Enum Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (F : Frame G u)

theorem four_mem {p : Nat} (hp : p<10) (m : Fin 5) (dup : Bool) (h : hasDir p m.val≠dup) :
    Shape.mk (if dup then 3 else 2) p m.val [] ∈ shapes := by
  have hh : Shape.mk (if dup then 3 else 2) p m.val [] ∈ fourShapes dup := by
    exact List.mem_flatMap.mpr ⟨p,List.mem_range.mpr hp,List.mem_filterMap.mpr ⟨m.val,List.mem_range.mpr m.isLt,by simp [h]⟩⟩
  cases dup <;> simp only [Bool.false_eq_true, ↓reduceIte] at hh ⊢ <;> simp [shapes,hh]

theorem four_sketch (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135)
    (hu : G.degree u=5) (hi : I G u=3) (h4 : nj G u 4=1) : ∃ d,F.Sketch d := by
  obtain ⟨hb,_,_,hh⟩ := I_three_histogram G hf hd hm hu hi
  have hk : nj G u 2=11 := by rcases hh with ⟨_,_,h,_⟩ | ⟨h,_⟩ <;> omega
  obtain ⟨t,ht,n,hn,hat,han,htn,_,hpos⟩ := four_positive_edge G hf hd hm hu hi h4
  have htt := F.tag_exception (Or.inl hat)
  have H := I_three_shapes G hf hd hm hu hi
  rcases H with ⟨hn4,_⟩ | ⟨z,hz,haz,hdz,other⟩
  · omega
  have he : t=z := by
    by_contra hne
    have h := (other t ht hne).1
    omega
  subst z
  change duplicates G u t≤1 at hdz
  have hdn : duplicates G u n=0 := (other n hn htn.ne.symm).2
  let p := index (F.dirset n)
  have hsn := F.dir_size hb n
  have hst := F.dir_size hb t
  have hcardn : (F.dirset n).card=2 := by omega
  obtain ⟨hp,hpair⟩ := pair_checked (F.dirset n) hcardn
  change p<10 at hp
  change pair p=F.dirset n at hpair
  have hnt : F.tag n=p := by simp [tag,han,p]
  have bag : ((positiveEdges G u).toList.map F.tagEdge).Perm [(p,20)] := by
    rw [hpos]
    have h : F.tagEdge (orient t n)=(p,20) := by
      rw [F.tag_orient]; simp [tagEdge,htt,hnt,min_eq_right (by omega : p≤20),max_eq_left (by omega : p≤20)]
    simp [h]
  have hcov := F.union_dirs hf hn ht htn.symm
  by_cases hdt : duplicates G u t=0
  · have hc : (univ\F.dirset t).card=1 := by simp [card_sdiff_of_subset]; omega
    obtain ⟨m,hm'⟩ := card_eq_one.mp hc
    have hloc : ∀ v : Fin 5, v∈F.dirset t ↔ v≠m := by
      intro v
      have hv : v∈univ\F.dirset t ↔ v∈({m} : Finset _) := hm' ▸ Iff.rfl
      simp only [mem_sdiff,mem_univ,true_and,mem_singleton] at hv
      tauto
    have hmcover : m∈F.dirset n ∪ F.dirset t := hcov ▸ mem_univ m
    have hmPair : hasDir p m.val=true :=
      (mem_filter.mp (hpair ▸ (mem_union.mp hmcover).resolve_right (fun h => (hloc m).mp h rfl) : m∈pair p)).2
    let d := Shape.mk 2 p m.val []
    refine ⟨d,F.exceptional_sketch hf hu hb ht htt (four_mem hp m false (by simp [hmPair]))
      (by change 2≠0; decide) hat other ?_ hk bag (by simp [d])⟩
    intro v
    simp only [F.paths_nodup hdt,hloc]
    by_cases hv : m=v
    · subst v; simp [extra,d]
    · have hv' : m.val≠v.val := fun h => hv (Fin.ext h)
      simp [Ne.symm hv,extra,d,show (m.val != v.val)=true from bne_iff_ne.mpr hv']
  · have hdup : duplicates G u t=1 := by omega
    have htset := complements _ _ (by omega) hcov
    obtain ⟨m,hmt,hpath⟩ := F.paths_one_duplicate hdup
    have hnp : m∉pair p := by rw [hpair]; exact (mem_sdiff.mp (htset ▸ hmt : m∈univ\F.dirset n)).2
    have hmdir : hasDir p m.val=false := by simpa [pair] using hnp
    let d := Shape.mk 3 p m.val []
    refine ⟨d,F.exceptional_sketch hf hu hb ht htt (four_mem hp m true (by simp [hmdir]))
      (by change 3≠0; decide) hat other ?_ hk bag (by simp [d])⟩
    intro v
    rw [hpath,htset,← hpair]
    simp only [mem_sdiff,mem_univ,true_and,pair,mem_filter,extra,d]
    by_cases hv : v=m
    · subst v; simp [hmdir]
    · have hv' : m.val≠v.val := fun h => hv (Fin.ext h.symm)
      by_cases hs : hasDir p v=true <;> simp [hv,hv',hs,beq_eq_false_iff_ne.mpr hv']

theorem sketch_exists (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135)
    (hu : G.degree u=5) (hi : I G u=3) : ∃ d,F.Sketch d := by
  obtain ⟨_,_,_,hh⟩ := I_three_histogram G hf hd hm hu hi
  rcases hh with ⟨_,_,h4,_⟩ | ⟨_,_,h4,_⟩
  · by_cases hdup : ∀x∈outer G u,duplicates G u x=0
    · exact ⟨_,F.plain_sketch hf hd hm hu hi h4 hdup⟩
    · push_neg at hdup
      obtain ⟨t,ht,hdp⟩ := hdup
      rcases I_three_shapes G hf hd hm hu hi with ⟨_,hshape,hone⟩ | ⟨z,hz,ha,_⟩
      · exact F.three_duplicate_sketch hf hd hm hu hi h4 ht (by omega) hshape hone
      · have hp : 0<nj G u 4 := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,ha⟩⟩
        omega
  · exact F.four_sketch hf hd hm hu hi h4

/-- The 37 actual encoder profiles cover every graph with an I=3 root. Data
are expressed in the five direction coordinates of the given graph. -/
theorem I_three_covered (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135)
    (hu : G.degree u=5) (hi : I G u=3) :
    ∃ (d : Shape) (r : Fin 37) (p : PermData), F.Sketch d ∧ p∈H35Enum.cert.perms ∧
      permOK p=true ∧ mapShape p H35Enum.cert.reps[r.val]!.cfg=d ∧
      H35Recipe.digits p H35Enum.cert.reps[r.val]!.counts=numbers.map F.count ∧
      (H35Recipe.i3 H35Enum.cert.reps[r.val]!).profile=H35SAT.profile (H35Recipe.i3Index r) := by
  obtain ⟨d,H⟩ := F.sketch_exists hf hd hm hu hi
  obtain ⟨r,p,hp,he⟩ := F.sketch_covered hf hd hm hu hi d H
  exact ⟨d,r,p,H,hp,he⟩

end
end H35Chart.Frame
#print axioms H35Chart.Frame.I_three_covered
