import H35Sketch

namespace H35Chart.Frame
open H35 H35Enum Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (F : Frame G u)

theorem complements : ∀ A B : Finset (Fin 5), A.card+B.card=5 → A∪B=univ → B=univ\A := by decide +kernel

theorem dir_size (hb : B G u=0) (x : V) : (F.dirset x).card+duplicates G u x=a G u x := by
  have h := directions_le_weight G u x
  rw [dir_card,duplicates,weight_of_B_zero G hb]
  rw [weight_of_B_zero G hb] at h
  omega

theorem all_zero_mix (hf : ¬Erdos934.HasFarEdges G 3) (hu : G.degree u=5) (hb : B G u=0)
    (hlo : ∀ x ∈ outer G u, 2≤a G u x) {x y : V} (hx : x ∈ outer G u) (hy : y ∈ outer G u)
    (he : G.Adj x y) (hn : orient x y ∉ positiveEdges G u) : normalMix (F.tag x) (F.tag y) := by
  have hc := weight_cover G hf hu hx hy he
  have hz : ¬0<edgeExcess G u (orient x y) := fun h => hn (mem_filter.mpr ⟨orient_mem G hx hy he,h⟩)
  rw [orient_excess] at hz
  have h5 : (firstLayer G u).card=5 := hu
  have sumw : weight G u x+weight G u y=5 := by omega
  obtain ⟨hx',hy',_⟩ := zero_complement G hf hu hx hy he sumw
  rw [weight_of_B_zero G hb,weight_of_B_zero G hb] at sumw
  have ha := hlo x hx
  have ha' := hlo y hy
  have htx := F.tag_ordinary hb (show a G u x=2 ∨ a G u x=3 by omega)
    (show duplicates G u x=0 by simp [duplicates,hx'])
  have hty := F.tag_ordinary hb (show a G u y=2 ∨ a G u y=3 by omega)
    (show duplicates G u y=0 by simp [duplicates,hy'])
  have hc' := F.union_dirs hf hx hy he
  rw [htx.2.1,hty.2.1] at hc'
  exact ordinary_check ⟨_,htx.1⟩ ⟨_,hty.1⟩ hc' (by dsimp; omega)

theorem exceptional_sketch (hf : ¬Erdos934.HasFarEdges G 3) (hu : G.degree u=5) (hb : B G u=0)
    {t : V} (ht : t ∈ outer G u) (htt : F.tag t=20) {d : Shape} (hd : d ∈ shapes) (hk : d.kind≠0)
    (hat : a G u t=if d.kind<2 then 3 else 4)
    (others : ∀ x ∈ outer G u, x≠t → (a G u x=2 ∨ a G u x=3) ∧ duplicates G u x=0)
    (hp : ∀ v : Fin 5,F.paths v t=extra d v.val)
    (hn : nj G u 2=sumK d)
    (hed : ((positiveEdges G u).toList.map F.tagEdge).Perm (expected d))
    (hr : d.kind=1 → 2≤F.count (10+d.pair)) : F.Sketch d := by
  have hh (x : V) (hx : x ∈ outer G u) (he : x≠t) := F.tag_ordinary hb (others x hx he).1 (others x hx he).2
  have hfib : F.fiber 20={t} := by
    ext x
    simp only [fiber,mem_filter,mem_singleton]
    constructor
    · rintro ⟨hx,hc⟩
      by_contra hne
      have := (hh x hx hne).1
      omega
    · rintro rfl; exact ⟨ht,htt⟩
  have hlo (x : V) (hx : x∈outer G u) : 2≤a G u x := by
    by_cases he : x=t
    · subst x; split at hat <;> omega
    · rcases (others x hx he).1 with hh|hh <;> omega
  refine ⟨hd,?_,?_,?_,by simp [count,hfib,hk],hn,hed,(fun _ hx _ hy => F.all_zero_mix hf hu hb hlo hx hy),hr⟩
  · intro x hx
    by_cases he : x=t
    · simpa [he,htt]
    · exact (hh x hx he).1.le
  · intro x hx
    by_cases he : x=t
    · simpa [he,htt] using hat
    · have h := hh x hx he
      have h' := (others x hx he).1
      split <;> (first | split <;> omega | omega)
  · intro v x hx
    by_cases he : x=t
    · simpa [he,htt,vec] using hp v
    · exact F.paths_ordinary hb (others x hx he).1 (others x hx he).2 d v


theorem bag_split {α β : Type*} [DecidableEq α] {s t : Finset α} (hsub : t ⊆ s)
    (f : α → β) (c : β) (h : ∀ e ∈ s\t, f e=c) :
    (s.toList.map f).Perm (t.toList.map f ++ List.replicate (s\t).card c) := by
  classical
  have hl : s.toList.Perm (t.toList ++ (s\t).toList) := by
    apply List.perm_ext_iff_of_nodup s.nodup_toList (List.nodup_append.mpr ⟨t.nodup_toList,(s\t).nodup_toList,?_⟩) |>.mpr
    · intro x
      simp only [mem_toList,List.mem_append,mem_sdiff]
      by_cases ht : x∈t
      · simp [ht,hsub ht]
      · simp [ht]
    · intro x hx y hy he
      exact (mem_sdiff.mp (mem_toList.mp hy)).2 (he ▸ mem_toList.mp hx)
  have he : ((s\t).toList.map f)=List.replicate (s\t).card c := by
    rw [List.map_congr_left (g := fun _ => c) (fun e he => h e (mem_toList.mp he))]
    simp
  simpa [he] using hl.map f

theorem three_duplicate_sketch (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135)
    (hu : G.degree u=5) (hi : I G u=3) (h4 : nj G u 4=0) {t : V} (ht : t∈outer G u)
    (hdp : 0<duplicates G u t)
    (hist : ∀ x ∈ outer G u, (a G u x=2 ∧ duplicates G u x=0) ∨ (a G u x=3 ∧ duplicates G u x≤1))
    (one : ((outer G u).filter (fun x => 0<duplicates G u x)).card≤1) : ∃ d,F.Sketch d := by
  obtain ⟨hb,_,_,hh⟩ := I_three_histogram G hf hd hm hu hi
  have hk : nj G u 2=10 := by rcases hh with ⟨h,_⟩ | ⟨_,_,h,_⟩ <;> omega
  have h := hist t ht
  have hat : a G u t=3 := by omega
  have d1 : duplicates G u t=1 := by omega
  have htag := F.tag_exception (Or.inr ⟨hat,d1⟩)
  have others (x : V) (hx : x∈outer G u) (hne : x≠t) :
      (a G u x=2 ∨ a G u x=3) ∧ duplicates G u x=0 := by
    refine ⟨(hist x hx).imp And.left And.left,?_⟩
    by_contra! hpos
    exact hne ((card_le_one.mp one) _ (mem_filter.mpr ⟨hx,by omega⟩) _ (mem_filter.mpr ⟨ht,hdp⟩))
  have hsize := F.dir_size hb t
  have hc : (F.dirset t).card=2 := by omega
  let p := index (F.dirset t)
  obtain ⟨hp,hpair⟩ := pair_checked (F.dirset t) hc
  change p<10 at hp
  change pair p=F.dirset t at hpair
  obtain ⟨m,hm',path⟩ := F.paths_one_duplicate d1
  have hmPair : hasDir p m.val=true := (mem_filter.mp (hpair ▸ hm' : m ∈ pair p)).2
  let U := outer G u
  let N := nbr G U t
  have hbn := ab_eq G hf hd hm ht
  have nc : N.card=2 := by change b G u t=2; omega
  have ntag (y : V) (hy : y∈N) : F.tag y=10+p := by
    obtain ⟨hyu,hty⟩ := (mem_nbr G).mp hy
    have hy' := others y hyu hty.ne.symm
    have hs := F.dir_size hb y
    have hcov := F.union_dirs hf ht hyu hty
    have hu' := card_union_le (F.dirset t) (F.dirset y)
    rw [hcov] at hu'
    have h5 : (univ : Finset (Fin 5)).card=5 := rfl
    have h3 : a G u y=3 := by omega
    have he := complements _ _ (by omega) hcov
    simp [tag,h3,hy'.2,he,p]
  have hng : N ⊆ F.fiber (10+p) := fun y hy => mem_filter.mpr ⟨((mem_nbr G).mp hy).1,ntag y hy⟩
  have hlim : 2≤F.count (10+p) := nc ▸ card_le_card hng
  obtain ⟨npos,pos⟩ := three_positive_edges G hf hd hm hu hi h4
  let P := positiveEdges G u
  have hrem : P\F.rrSet = N.image (orient t) := by
    ext e
    constructor
    · intro h
      obtain ⟨he,hn⟩ := mem_sdiff.mp h
      obtain ⟨hx,hy,hexy,ho⟩ := (mem_edgesIn G).mp (mem_filter.mp he).1
      have ho' : orient e.1 e.2=e := by simp [orient,ho]
      have haa := (pos _ hx _ hy hexy).mp (ho'.symm ▸ he)
      by_cases h1 : e.1=t
      · exact mem_image.mpr ⟨e.2,(mem_nbr G).mpr ⟨hy,h1 ▸ hexy⟩,h1 ▸ ho'⟩
      by_cases h2 : e.2=t
      · refine mem_image.mpr ⟨e.1,(mem_nbr G).mpr ⟨hx,h2 ▸ hexy.symm⟩,?_⟩
        simp [← h2,orient,show ¬rank e.2<rank e.1 by omega]
      have hx' := F.tag_ordinary hb (others _ hx h1).1 (others _ hx h1).2
      have hy' := F.tag_ordinary hb (others _ hy h2).1 (others _ hy h2).2
      exact (hn (mem_filter.mpr ⟨he,by omega⟩)).elim
    · rintro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨hyu,hty⟩ := (mem_nbr G).mp hy
      have hyy := ntag y hy
      have hh' := F.tag_ordinary hb (others _ hyu hty.ne.symm).1 (others _ hyu hty.ne.symm).2
      have ha := (others _ hyu hty.ne.symm).1
      refine mem_sdiff.mpr ⟨(pos _ ht _ hyu hty).mpr ⟨hat,by omega⟩,?_⟩
      intro hh
      obtain ⟨_,h1,h2,h3,h4⟩ := mem_filter.mp hh
      unfold orient at h2 h4
      split at h2 <;> simp_all
  have hrsub : F.rrSet ⊆ P := filter_subset _ _
  have hcard : (P\F.rrSet).card=2 := by
    rw [hrem,card_image_of_injective _ (show Function.Injective (orient t) by
      intro a b he
      rcases orient_eq_iff he with h|h <;> simp_all)]
    exact nc
  have hrc := card_sdiff_add_card_eq_card hrsub
  have hlen : F.rrNumbers.length=1 := by simp only [rrNumbers,List.length_mergeSort,List.length_map,length_toList]; change (P\F.rrSet).card+F.rrSet.card=P.card at hrc; change P.card=3 at npos; omega
  obtain ⟨e,he⟩ : ∃ e,F.rrNumbers=[e] := List.length_eq_one_iff.mp hlen
  have emem : e ∈ edgeTypes := by
    have mem : e ∈ F.rrNumbers := he ▸ (by simp)
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ((List.mergeSort_perm ..).mem_iff.mp mem)
    exact F.rr_valid hf (mem_toList.mp hq) (fun x hx htag' => (F.tag_ordinary hb (others _ hx (by rintro rfl; omega)).1
      (others _ hx (by rintro rfl; omega)).2).2.1)
  let d := Shape.mk 1 p m.val [e]
  have hdmem : d ∈ threeShapes := List.mem_flatMap.mpr ⟨p,List.mem_range.mpr hp,List.mem_flatMap.mpr
    ⟨m.val,List.mem_range.mpr m.isLt,by simp [hmPair,d,emem]⟩⟩
  refine ⟨d,F.exceptional_sketch hf hu hb ht htag (by simp [shapes,hdmem]) (by change 1≠0; decide) hat others ?_ hk ?_ (fun _ => hlim)⟩
  · intro v
    rw [path,← hpair]
    simp only [d,extra,pair,mem_filter,mem_univ,true_and]
    by_cases hv : v=m
    · subst v; simp [hmPair]
    · have hv' : m.val≠v.val := fun h => hv (Fin.ext h.symm)
      by_cases hs : hasDir p v=true <;> simp [hv,hv',hs,Bool.eq_false_iff.mpr]
  · have hbag := bag_split hrsub F.tagEdge (10+p,20) (by
      intro q hq
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (hrem ▸ hq)
      rw [F.tag_orient]
      simp [tagEdge,htag,ntag _ hy,min_eq_right (by omega : 10+p≤20),max_eq_left (by omega : 10+p≤20)])
    rw [hcard] at hbag
    exact hbag.trans ((F.rr_bag.trans (by rw [he])).append_right _)
end
end H35Chart.Frame
