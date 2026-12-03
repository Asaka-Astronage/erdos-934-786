import H35FreeTools
import H35Measure

namespace H35FreeGraph.Layout
open H35 H35Chart H35Enum H35Label Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable {F : Frame G u} (L : Layout F)

theorem counts (H : Geometry G u) (std : Standard F) (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5)
    (hm : G.edgeFinset.card=135) (hB : ∀ v,B G v=0) (hmax : ∀ v,I G v≤I G u) :
    H35Free.Counts L.config L.count (fun q => L.count (10+q)) (fun v => F.inc ⟨v%5,Nat.mod_lt _ (by decide)⟩) := by
  let U := outer G u
  let s := L.config
  have hj : I G u=1 ∨ I G u=2 := by have := H.histogram; tauto
  obtain ⟨hpos,hvec,h16⟩ := numeric hj (L.in_search H std hf hd hm)
  change H35Free.sumK s≤16 at h16
  have htype (x : V) (hx : x∈U) := (L.info H hx).2
  have ha2 (x : V) (hx : x∈U) : a G u x=2 ↔ L.tag x<10 := by
    rw [htype _ hx]; unfold aTag; split_ifs <;> omega
  have hleft (q : Nat) (hq : q<10) : L.fiber q ⊆ level G u 2 := by
    intro x hx; obtain ⟨hx,ht⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,(ha2 _ hx).mpr (ht ▸ hq)⟩
  have hright (q : Nat) (hq : q<10) : L.fiber (10+q) ⊆ level G u 3 := by
    intro x hx; obtain ⟨hx,ht⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,by rw [htype _ hx,ht]; simp [aTag,show 10+q<20 by omega]⟩
  have hlpop : (numbers.map L.count).sum=H35Free.sumK s := by
    have hh := sum_card_fiberwise_eq_card_filter U (range 10) L.tag
    have he : U.filter (fun x => L.tag x ∈ range 10) = level G u 2 := by
      ext x; simp only [mem_filter,mem_range,level]; exact and_congr_right fun hx => (ha2 x hx).symm
    rw [he] at hh
    change (∑ t∈range 10,L.count t)=nj G u 2 at hh
    unfold numbers
    rw [← List.sum_toFinset _ List.nodup_range]
    change (∑ t∈range 10,L.count t)=_
    rw [hh]
    have hh' := outer_histogram G hf hd hm H.root_degree
    dsimp only at hh'
    obtain ⟨hLen,_⟩ := L.lengths H
    have hsmall := H.small
    have hS := H.histogram
    have hB0 := H.hb
    simp only [s,config,H35Free.sumK,star,List.length_map]
    by_cases hz : nj G u 1=0 <;> simp [hz] <;> omega
  have escape (t : Nat) (ht : t<20) :
      escaping G U (L.fiber t) (L.fiber (partner t))=((expected s).map (escapes t)).sum := by
    apply escaping_from_bag L.tag (expected s) t (L.bag H)
    intro x hx y hy he hn
    rcases L.zero_mix H hx hy he hn with h|h
    · exact normal_no_escape h
    · rcases h with h|h <;> omega
  constructor
  · exact hlpop
  · intro q hq
    obtain ⟨ho,hr,hol,hor⟩ := hpos q hq
    have hL : escaping G U (L.fiber q) (L.fiber (10+q))=H35Free.positiveL s q := by
      simpa [partner,hq] using (escape q (by omega)).trans ho
    have hR : escaping G U (L.fiber (10+q)) (L.fiber q)=H35Free.positiveR s q := by
      simpa [partner] using (escape (10+q) (by omega)).trans hr
    have he := group_balance G hf hd hm (hleft q hq) (hright q hq)
    rw [hL,hR] at he
    have hc := H35Free.free_group hf hd hm hB (L.fiber q) (L.fiber (10+q)) (hleft q hq) (hright q hq)
    dsimp only at hc
    change escaping G (outer G u) _ _=_ at hL
    rw [hL] at hc
    have hk := List.single_le_sum (fun _ (_ : _ ∈ numbers.map L.count) => Nat.zero_le _)
      (L.count q) (List.mem_map.mpr ⟨q,List.mem_range.mpr hq,rfl⟩)
    exact ⟨by omega,hol,hor,he,hc.2⟩
  · intro v
    have hh := F.dir_budget hf hd hm H.root_degree H.hb v
    rw [sum_congr rfl (fun x hx => L.paths H std hx v)] at hh
    have hs := Frame.sum_by_tag U L.tag 27 (fun x hx => (L.info H hx).1) (fun t => vec s t v.val)
    change (∑ x∈U,vec s (L.tag x) v.val)=∑ t∈range 27,L.count t*vec s t v.val at hs
    rw [hs,show 27=20+7 by decide,sum_range_add,show 20=10+10 by decide,sum_range_add,← sum_add_distrib] at hh
    have hreg (q : Nat) (hq : q∈range 10) : L.count q*vec s q v.val + L.count (10+q)*vec s (10+q) v.val =
        if hasDir q v.val then L.count q else L.count (10+q) := by
      have hq' := mem_range.mp hq
      by_cases h : hasDir q v.val=true <;> simp [vec,hq',show 10+q<20 by omega,h]
    rw [sum_congr rfl hreg] at hh
    have he := (hvec v).2
    rw [← List.sum_toFinset _ List.nodup_range] at he
    change (∑ i∈range 7,specialPop s (20+i)*vec s (20+i) v.val)=_ at he
    have hex : ∀ i∈range 7,L.count (20+i)*vec s (20+i) v.val=specialPop s (20+i)*vec s (20+i) v.val :=
      fun i _ => congrArg (· * _) (L.pop_extra H (by omega))
    change _ + (∑ i∈range 7,L.count (20+i)*vec s (20+i) v.val) + F.inc v=16 at hh
    rw [sum_congr rfl hex,he] at hh
    unfold numbers
    rw [← List.sum_toFinset _ List.nodup_range,show (⟨v.val%5,Nat.mod_lt _ (by decide)⟩ : Fin 5)=v from Fin.ext (Nat.mod_eq_of_lt v.isLt)]
    change (∑ q∈range 10,if hasDir q v.val then L.count q else L.count (10+q))+F.inc v+H35Free.extra s v.val=16
    dsimp only [s] at *
    omega
  · exact five_inc_sum F H.hb
  · intro v
    have h := shared_from_bag F L.tag (expected s) (vec s) v (L.bag H) (fun x hx => L.paths H std hx v)
    rw [(hvec v).1] at h
    have hh := F.incidence_le hf hd hm v
    have hb := hmax (F.coord v)
    rw [show (⟨v.val%5,Nat.mod_lt _ (by decide)⟩ : Fin 5)=v from Fin.ext (Nat.mod_eq_of_lt v.isLt)]
    change F.inc v+H35Free.overlap s v.val ≤ I G u
    dsimp only [s] at *
    omega

/-- The original graph determines the exceptional edges, all ordinary group
populations and a representative of the corrected eight square-free types. -/
theorem free_covered (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135)
    (hB : ∀v,B G v=0) (hu : G.degree u=5) (hi : I G u=1 ∨ I G u=2) (hmax : ∀v,I G v≤I G u) :
    ∃ (F : Frame G u) (L : Layout F) (r : Fin 8) (p : PermData), Standard F ∧ p∈H35Enum.cert.perms ∧
      permOK p=true ∧ H35Free.transform p H35Free.cert.reps[r.val]!.cfg=L.config ∧
      H35Recipe.digits p H35Free.cert.reps[r.val]!.counts=numbers.map L.count := by
  let H := geometry_of_root hf hd hm hB hu hi hmax
  obtain ⟨F,hF⟩ := standard_exists H
  obtain ⟨L⟩ := layout_exists F hF
  obtain ⟨r,p,hp,hr,he,hk⟩ := H35Free.counts_covered hi (L.in_search H hF hf hd hm)
    (L.counts H hF hf hd hm hB hmax)
  exact ⟨F,L,r,p,hF,hp,hr,he,hk⟩
end
end H35FreeGraph.Layout
#print axioms H35FreeGraph.Layout.free_covered
