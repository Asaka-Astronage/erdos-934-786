import H35FreeCovered
import H35FreeMap
import H35RealizeCounts
import H35Colored

namespace H35FreeMap
open H35 H35Chart H35Enum H35Recipe H35Label H35FreeGraph Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

theorem star_count (F : Frame G u) (H : Geometry G u) (L : Layout F) (tag : V → Nat)
    (h24 : ∀ x∈outer G u,tag x=24 ↔ L.tag x=24) (h25 : ∀ x∈outer G u,tag x=25 ↔ L.tag x=25) (hstar : L.config.star<5) :
    cross G (groups G u tag [24]) (groups G u tag [25])=4 := by
  have hc : nj G u 1=1 := by
    have h := H.small.1
    change Layout.star G u<5 at hstar
    unfold Layout.star at hstar; split at hstar <;> omega
  obtain ⟨x,hx⟩ := card_eq_one.mp hc
  have hm := mem_filter.mp (hx ▸ mem_singleton_self x : x∈level G u 1)
  have hL : groups G u tag [24]=level G u 1 := by
    ext z; simp only [groups,mem_filter,List.mem_singleton]
    constructor
    · rintro ⟨hz,ht⟩; exact (L.identify H hz).2.2.1.mp ((h24 _ hz).mp ht)
    · intro hz; have hu := (mem_filter.mp hz).1; exact ⟨hu,(h24 _ hu).mpr ((L.identify H hu).2.2.1.mpr hz)⟩
  have hR : nbr G (groups G u tag [25]) x=nbr G (outer G u) x := by
    ext z; simp only [mem_nbr,groups,mem_filter,List.mem_singleton]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨hz,he⟩
      have hl : z∈leaves G u := mem_filter.mpr ⟨hz,⟨x,(mem_nbr G).mpr ⟨hx ▸ mem_singleton_self x,he.symm⟩⟩⟩
      exact ⟨⟨hz,(h25 _ hz).mpr (L.leaf_tag H hl)⟩,he⟩
  rw [hL,hx,cross,sum_singleton,hR]
  change b G u x=4
  have hh := H.degree x hm.1
  omega

theorem realizes (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135)
    (hB : ∀v,B G v=0) (hu : G.degree u=5) (hi : I G u=1 ∨ I G u=2) (hmax : ∀v,I G v≤I G u) :
    ∃ (r : Fin 8) (A : Inner G u) (tag : V → Nat), Realizes A (rootRecipe (freeIndex r)) tag := by
  let H := geometry_of_root hf hd hm hB hu hi hmax
  obtain ⟨F,L,r,p,hstd,hp,hpOK,hmap,hks⟩ := Layout.free_covered hf hd hm hB hu hi hmax
  let rep := H35Free.cert.reps[r.val]!
  let s := L.config
  let recp := H35Recipe.free rep
  let f := back p rep.cfg
  let g := fwd p rep.cfg
  let ks := digits p rep.counts
  change H35Free.transform p rep.cfg=s at hmap
  change ks=numbers.map L.count at hks
  have hr : r.val<H35Free.cert.reps.size := by rw [H35Free.rep_count]; exact r.isLt
  have tab := Array.all_eq_true_iff_forall_mem.mp (Array.all_eq_true_iff_forall_mem.mp tables_checked _
    (show rep∈H35Free.cert.reps by simp [rep,getElem!_pos,hr])) _ hp
  change test rep p=true at tab
  simp only [test,hmap,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    true_implies,numbers,List.mem_range,beq_iff_eq] at tab
  obtain ⟨⟨⟨⟨⟨ht,hdir⟩,hzero⟩,hpos⟩,hstar⟩,hrow⟩ := tab
  have inv (t : Nat) : f (g t)=t ∧ g (f t)=t := by
    by_cases h : t<27
    · have hh := ht t h; exact ⟨hh.1.1.2,hh.1.2⟩
    · simp [f,g,fwd,back,reindex,show ¬t<20 by omega,show ¬t<22 by omega,show ¬t<24 by omega]
  have hc := L.counts H hstd hf hd hm hB hmax
  have hK (q : Nat) (hq : q<10) : ks[q]! =L.count q := by rw [hks]; simp [numbers,getElem!_pos,hq]
  have hR (q : Nat) (hq : q<10) : H35Free.ell ks[q]! (H35Free.positiveL s q) (H35Free.positiveR s q)=L.count (10+q) := by
    rw [hK q hq]
    have h := (hc.group q hq).2.2.2.1
    change 2*L.count (10+q)+H35Free.positiveL s q=3*L.count q+H35Free.positiveR s q at h
    unfold H35Free.ell
    omega
  have hpop (t : Nat) : L.count t=pop s ks t := by
    unfold pop
    split
    · next h => exact (hK t h).symm
    · next hn =>
      split
      · next h =>
        have hh := hR (t-10) (by omega)
        rw [show 10+(t-10)=t by omega] at hh
        exact hh.symm
      · exact L.pop_extra H (by omega)
  have hinc (v : Fin 5) : F.inc (H35I3Map.dir p v)=recp.incidence[v.val]! := by
    let j := H35I3Map.dir p v
    have hv := (hdir v).1
    change 16-used s ks j.val=recp.incidence[v.val]! at hv
    have hh := hc.direction j
    rw [show (⟨j.val%5,Nat.mod_lt _ (by decide)⟩ : Fin 5)=j from Fin.ext (Nat.mod_eq_of_lt j.isLt)] at hh
    change (numbers.map (fun q => if hasDir q j.val then L.count q else L.count (10+q))).sum + F.inc j + H35Free.extra s j.val=16 at hh
    have hparts : numbers.map (fun q => if hasDir q j.val then ks[q]! else pop s ks (10+q))=
        numbers.map (fun q => if hasDir q j.val then L.count q else L.count (10+q)) := by
      apply List.map_congr_left; intro q hq; rw [hK q (List.mem_range.mp hq),← hpop]
    unfold used at hv
    rw [hparts] at hv
    change F.inc j=recp.incidence[v.val]!
    omega
  let A := Inner.ofZero (reframe F (H35I3Map.equiv p hp)) (hB u)
  let tag := fun x => f (L.tag x)
  have hrec : rootRecipe (freeIndex r)=recp := by
    have h1 : ¬37+r.val<37 := by omega
    have h2 : 37+r.val<45 := by omega
    simp [rootRecipe,freeIndex,recp,rep,h1,h2]
  refine ⟨r,A,tag,hrec ▸ ?_⟩
  constructor
  · rfl
  · intro z hz; exact (notMem_empty z hz).elim
  · intro z hz; exact (notMem_empty z hz).elim
  · intro v
    change (nbr G (secondLayer G u) (F.coord (H35I3Map.dir p v)) \ ∅).card=4
    simpa using (first_saturated G hf hd hm.ge hu _ (F.coord_mem _)).1
  · intro t
    have he : (outer G u).filter (fun x => tag x=t)=L.fiber (g t) := by
      ext x; simp only [Layout.fiber,mem_filter,tag]
      apply and_congr_right; intro _
      exact ⟨fun h => (inv _).2.symm.trans (congrArg g h),fun h => (congrArg f h).trans (inv _).1⟩
    rw [he]
    change L.count (g t)=_
    by_cases h : t<27
    · have hg := (ht t h).1.1.1.2
      rw [hpop]
      have he := (ht _ hg).2
      change pop s ks (g t)=(bin recp (f (g t))).size at he
      rwa [(inv t).1] at he
    · have hg : g t=t := by simp [g,fwd,reindex,show ¬t<20 by omega,show ¬t<22 by omega,show ¬t<24 by omega]
      have h0 : L.fiber t=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by
        obtain ⟨hx,he⟩ := mem_filter.mp hx; exact h (he ▸ (L.info H hx).1))
      have hnone : recp.bins.find? (fun b => b.tag==t)=none := by
        apply List.find?_eq_none.mpr; intro b hb
        have hh := (facts (k:=freeIndex r)).2.1 b (hrec ▸ hb)
        simp [show b.tag≠t by omega]
      simp [hg,Layout.count,h0,bin,hnone,show (default : Bin).size=0 by rfl]
  · exact hinc
  · intro x hx v
    change (nbr G (nbr G (secondLayer G u) (F.coord (H35I3Map.dir p v)) \ ∅) x).card=_
    simp only [sdiff_empty]
    have hn : 0<L.count (L.tag x) := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    rw [hpop] at hn
    exact (L.paths H hstd hx _).trans (((hdir v).2 _ (L.info H hx).1).resolve_left (Nat.ne_of_gt hn))
  · intro x hx y hy he
    by_cases h : orient x y∈positiveEdges G u
    · have hb := (L.bag H).mem_iff.mp (List.mem_map.mpr ⟨_,mem_toList.mpr h,rfl⟩)
      rw [L.eTag_orient] at hb
      have ha := hpos _ hb
      rcases le_total (L.tag x) (L.tag y) with hh|hh
      · simpa [Layout.eTag,min_eq_left hh,max_eq_right hh] using ha
      · simpa [Layout.eTag,min_eq_right hh,max_eq_left hh,outerMix_comm] using ha
    · rcases L.zero_mix H hx hy he h with (⟨h,h'⟩|⟨h,h'⟩)|(⟨h,h'⟩|⟨h,h'⟩)
      · change outerMix recp (f (L.tag x)) (f (L.tag y))=true; rw [h']; exact hzero _ h
      · change outerMix recp (f (L.tag x)) (f (L.tag y))=true; rw [h',outerMix_comm]; exact hzero _ h
      all_goals have hc : (level G u 1).Nonempty := by
                  first | exact ⟨x,(L.identify H hx).2.2.1.mp h⟩ | exact ⟨y,(L.identify H hy).2.2.1.mp h'⟩
      all_goals have hn : nj G u 1≠0 := (card_pos.mpr hc).ne'
      all_goals have hs : ¬5 ≤ s.star := by simp [s,Layout.config,Layout.star,hn]
      all_goals have hh := hstar.resolve_left hs
      all_goals change outerMix recp (f (L.tag x)) (f (L.tag y))=true; rw [h,h']; first | exact hh | exact (outerMix_comm ..).trans hh
  · intro z hz n hn
    have h := hrow z hz
    rw [hn] at h
    by_cases hst : starRule z=true
    · simp only [hst,ite_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      obtain ⟨hleft,hright⟩ := of_decide_eq_true hst
      rw [hleft,hright,h.2]
      have h24 (x : V) (_ : x∈outer G u) : tag x=24 ↔ L.tag x=24 :=
        ⟨fun he => (inv _).2.symm.trans (congrArg g he),fun he => by change f (L.tag x)=_; rw [he]; rfl⟩
      have h25 (x : V) (_ : x∈outer G u) : tag x=25 ↔ L.tag x=25 :=
        ⟨fun he => (inv _).2.symm.trans (congrArg g he),fun he => by change f (L.tag x)=_; rw [he]; rfl⟩
      exact star_count F H L tag h24 h25 h.1
    · simp only [Bool.eq_false_iff.mpr hst,Bool.false_eq_true,ite_false,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,numbers,List.mem_range] at h
      rw [cross_from_bag L.tag tag f z (expected s) (fun _ _ => rfl) (L.bag H)]
      · exact h.2
      · intro x hx y hy he hn
        rcases L.zero_mix H hx hy he hn with (⟨hh,he'⟩|⟨hh,he'⟩)|(⟨hh,he'⟩|⟨hh,he'⟩)
        · rw [he']; exact h.1.1 _ hh
        · rw [he']; exact (H35I3Map.ruleWeight_comm f z _ _).trans (h.1.1 _ hh)
        · rw [hh,he']; exact h.1.2
        · rw [hh,he']; exact (H35I3Map.ruleWeight_comm f z _ _).trans h.1.2

end
end H35FreeMap
#print axioms H35FreeMap.realizes
