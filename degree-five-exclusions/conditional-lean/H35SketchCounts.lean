import H35Sketch

namespace H35Chart
open H35 H35Enum H35Arithmetic Finset SimpleGraph
open scoped BigOperators

theorem countP_fin {α : Type*} [DecidableEq α] (S : Finset α) (p : α → Bool) :
    S.toList.countP p=(S.filter (fun x => p x=true)).card := by
  rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup (S.nodup_toList.filter p)]
  congr 1
  ext x
  simp

set_option maxHeartbeats 1000000000 in
theorem repeat_checked : shapes.all (fun d => !(d.kind==1 || d.kind==3) || extra d d.mark==2)=true := by decide +kernel

noncomputable section
namespace Frame
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (F : Frame G u)

theorem sketch_overlap (d : Shape) (H : F.Sketch d) (v : Fin 5) : overlap d v ≤
    ((edgesIn G (outer G u)).filter (fun e => v ∈ F.dirset e.1 ∧ v ∈ F.dirset e.2)).card := by
  have hn := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp shared_checked d H.legal) v (List.mem_range.mpr v.isLt))
  have hp := H.positives.countP_congr (p := shares d v) (p' := shares d v) (fun _ _ => rfl)
  rw [List.countP_map,countP_fin,hn] at hp
  rw [← hp]
  apply card_le_card
  intro e he
  obtain ⟨he,hs⟩ := mem_filter.mp he
  obtain ⟨hx,hy,_,_⟩ := (mem_edgesIn G).mp (mem_filter.mp he).1
  refine mem_filter.mpr ⟨(mem_filter.mp he).1,?_⟩
  rw [← F.via_pos,← F.via_pos,H.path_eq v _ hx,H.path_eq v _ hy]
  have h' := of_decide_eq_true hs
  rcases le_total (F.tag e.1) (F.tag e.2) with h | h
  · simpa [tagEdge,min_eq_left h,max_eq_right h] using h'
  · simpa [tagEdge,min_eq_right h,max_eq_left h,and_comm] using h'

theorem sketch_counts (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135)
    (hu : G.degree u=5) (hi : I G u=3) (d : Shape) (H : F.Sketch d) :
    I3Counts d F.count (fun q => F.count (10+q)) (fun v => F.inc ⟨v%5,Nat.mod_lt _ (by decide)⟩) := by
  let U := outer G u
  obtain ⟨hb,_,_,_⟩ := I_three_histogram G hf hd hm hu hi
  have a2 (x : V) (hx : x ∈ U) : a G u x=2 ↔ F.tag x<10 := by
    rw [H.a_eq x hx]
    split_ifs <;> omega
  have hL (q : Nat) (hq : q<10) : F.fiber q ⊆ level G u 2 := by
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,(a2 x hx).mpr (ht ▸ hq)⟩
  have hR (q : Nat) (hq : q<10) : F.fiber (10+q) ⊆ level G u 3 := by
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    rw [H.a_eq _ hx,ht]
    split_ifs <;> omega
  have countE (q : Nat) (hq : q<10) :
      escaping G U (F.fiber q) (F.fiber (10+q)) = positiveL d q ∧
      escaping G U (F.fiber (10+q)) (F.fiber q) = positiveR d q := by
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp
      (List.all_eq_true.mp edge_counts_checked d H.legal) q (List.mem_range.mpr hq))
    have hleft := F.escaping_eq d H q (by omega)
    have hright := F.escaping_eq d H (10+q) (by omega)
    simpa [partner,hq,U] using And.intro (hleft.trans (beq_iff_eq.mp h1)) (hright.trans (beq_iff_eq.mp h2))
  have full_neighbors (q : Nat) (hq : q<10) (han : positiveL d q=0) :=
    outer_group_degrees G hf hd hm (hL q hq) (filter_subset _ _) ((countE q hq).1.trans han)
  constructor
  · have hh := sum_card_fiberwise_eq_card_filter U (range 10) F.tag
    have he : U.filter (fun x => F.tag x ∈ range 10) = level G u 2 := by
      ext x
      simp only [mem_filter,mem_range,level]
      exact and_congr_right fun hx => (a2 x hx).symm
    rw [he] at hh
    unfold numbers
    rw [← List.sum_toFinset _ List.nodup_range]
    change (∑ q ∈ range 10, F.count q)=sumK d
    exact hh.trans H.left_count
  · intro q hq
    have hh := group_balance G hf hd hm (hL q hq) (hR q hq)
    rw [(countE q hq).1,(countE q hq).2] at hh
    exact hh
  · intro q hq hx hk
    obtain ⟨x,hx'⟩ := card_pos.mp hk
    have hh := card_le_card (filter_subset (G.Adj x) (F.fiber (10+q)))
    rw [show (filter (G.Adj x) (F.fiber (10+q))).card=3 from full_neighbors q hq hx x hx'] at hh
    exact hh
  · intro q hq hx hk
    have hh := (small_blocks G hf hd hm (fun x hx' => (full_neighbors q hq hx x hx').ge)).1
    exact fun hl => by
      change (F.fiber q).card=2 at hk
      change (F.fiber (10+q)).card=3 at hl
      have hbad : 4≤(F.fiber (10+q)).card := hh hk.ge
      omega
  · exact H.repeated_neighbors
  · intro v
    have hp := F.dir_budget hf hd hm hu hb v
    rw [sum_congr rfl (H.path_eq v)] at hp
    have hh := sum_by_tag U F.tag 21 (fun x hx => by have := H.range_tag x hx; omega) (fun t => vec d t v.val)
    change (∑ x ∈ U,vec d (F.tag x) v.val)=(∑ t ∈ range 21,F.count t*vec d t v.val) at hh
    rw [hh,sum_range_succ,show 20=10+10 by decide,sum_range_add,← sum_add_distrib] at hp
    have hterm (q : Nat) (hq : q ∈ range 10) :
        F.count q*vec d q v.val + F.count (10+q)*vec d (10+q) v.val =
        (if hasDir q v.val then F.count q else F.count (10+q)) := by
      have hq' := mem_range.mp hq
      by_cases h : hasDir q v.val=true <;> simp [vec,hq',show 10+q<20 by omega,h]
    rw [sum_congr rfl hterm] at hp
    have he : F.count 20*vec d 20 v.val=extra d v.val := by
      rw [H.extra_count]
      by_cases h : d.kind=0
      · simp [vec,h,extra]
      · simp [vec,h]
    unfold numbers
    rw [← List.sum_toFinset _ List.nodup_range]
    change (∑ q ∈ range 10, if hasDir q v.val then F.count q else F.count (10+q)) + F.inc ⟨v.val%5,_⟩ + extra d v.val=16
    rw [show (⟨v.val%5,Nat.mod_lt _ (by decide)⟩ : Fin 5)=v from Fin.ext (Nat.mod_eq_of_lt v.isLt)]
    change (∑ q ∈ range 10, if hasDir q v.val then F.count q else F.count (10+q)) + F.inc v + extra d v.val=16
    change _ + (F.count 20*vec d 20 v.val) + F.inc v=16 at hp
    rw [he] at hp
    omega
  · intro v
    have h1 := F.incidence_le hf hd hm v
    have h2 := F.sketch_overlap d H v
    rw [show (⟨v.val%5,Nat.mod_lt _ (by decide)⟩ : Fin 5)=v from Fin.ext (Nat.mod_eq_of_lt v.isLt)]
    change F.inc v + overlap d v.val ≤ _
    split
    · next h =>
      obtain ⟨hkind,hmark⟩ := Bool.and_eq_true_iff.mp h
      have hm' := beq_iff_eq.mp hmark
      have hkind' := Bool.or_eq_true_iff.mp hkind
      have hk0 : d.kind≠0 := by simp only [beq_iff_eq] at hkind'; omega
      obtain ⟨x,hx⟩ := card_pos.mp (show 0<F.count 20 by simp [H.extra_count,hk0])
      obtain ⟨hx,ht⟩ := mem_filter.mp hx
      have hh := List.all_eq_true.mp repeat_checked d H.legal
      simp [hkind] at hh
      have hpath := H.path_eq v x hx
      rw [ht] at hpath
      have hx2 : F.paths v x=2 := by simpa [vec,← hm',hh] using hpath
      have := F.repeated_incidence_le hf hd hm v hx hx2.ge
      omega
    · have hdv := regular_of_large G hf hd hm.ge (F.coord v) (endpoint_active G
        (show G.Adj u (F.coord v) by simpa [firstLayer] using F.coord_mem v).symm)
      have hh := root_budget_135 G hf hd hm hdv
      omega

theorem sketch_covered (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135)
    (hu : G.degree u=5) (hi : I G u=3) (d : Shape) (H : F.Sketch d) :
    ∃ r : Fin 37, ∃ p ∈ H35Enum.cert.perms, permOK p=true ∧ mapShape p H35Enum.cert.reps[r.val]!.cfg=d ∧
      H35Recipe.digits p H35Enum.cert.reps[r.val]!.counts=numbers.map F.count ∧
      (H35Recipe.i3 H35Enum.cert.reps[r.val]!).profile=H35SAT.profile (H35Recipe.i3Index r) :=
  i3_from_counts H.legal (F.sketch_counts hf hd hm hu hi d H)

end Frame
end
end H35Chart
#print axioms H35Chart.Frame.sketch_covered
