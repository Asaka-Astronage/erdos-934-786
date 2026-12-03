import H35I3Transport
import H35Mix
import H35RealizeCounts
import H35Colored

namespace H35I3Map
open H35 H35Chart H35Enum H35Recipe H35Label Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

private theorem value_at (g : Nat → Nat) (q : Nat) (hq : q<10) : (numbers.map g)[q]! = g q := by
  simp [numbers,getElem!_pos,hq]

theorem realizes (F : Frame G u) (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5)
    (hm : G.edgeFinset.card=135) (hu : G.degree u=5) (hi : I G u=3) :
    ∃ (r : Fin 37) (A : Inner G u) (tag : V → Nat), Realizes A (rootRecipe (i3Index r)) tag := by
  obtain ⟨d,r,p,H,hp,_,hmap,hks,_⟩ := F.I_three_covered hf hd hm hu hi
  let rep := H35Enum.cert.reps[r.val]!
  let s := H35Recipe.i3 rep
  let ks := digits p rep.counts
  change mapShape p rep.cfg=d at hmap
  change ks=numbers.map F.count at hks
  have hstat := unpack r hp
  change (∀ t<21, pop (mapShape p rep.cfg) ks t=(bin s (back p t)).size) ∧ _ at hstat
  rw [hmap] at hstat
  obtain ⟨hpop,hdir,hnmix,hpmix,hrule⟩ := hstat
  have hc := F.sketch_counts hf hd hm hu hi d H
  obtain ⟨hb,_,_,_⟩ := I_three_histogram G hf hd hm hu hi
  let A := Inner.ofZero (Frame.mk ((equiv p hp).trans F.equiv)) hb
  let tag := fun x => back p (F.tag x)
  have hg (q : Nat) (hq : q<10) : ks[q]! = F.count q := hks ▸ value_at F.count q hq
  have hR (q : Nat) (hq : q<10) : ell d q ks[q]! = F.count (10+q) := by
    rw [hg q hq]
    have hh := hc.balance q hq
    unfold ell
    omega
  have hpop' (t : Nat) (ht : t<21) : F.count t=pop d ks t := by
    unfold pop
    split
    · next h => exact (hg t h).symm
    · next h =>
      split
      · next h' =>
        have hh := hR (t-10) (by omega)
        rw [show 10+(t-10)=t by omega] at hh
        exact hh.symm
      · have he : t=20 := by omega
        subst t; simp [H.extra_count]
  have hinc (v : Fin 5) : F.inc (dir p v)=s.incidence[v.val]! := by
    obtain ⟨hv,_⟩ := hdir v
    have hh := hc.direction (dir p v)
    rw [show (⟨(dir p v).val%5,Nat.mod_lt _ (by decide)⟩ : Fin 5)=dir p v from Fin.ext (Nat.mod_eq_of_lt (dir p v).isLt)] at hh
    have hparts : numbers.map (fun q => if hasDir q (dir p v).val then ks[q]! else ell d q ks[q]!) =
        numbers.map (fun q => if hasDir q (dir p v).val then F.count q else F.count (10+q)) := by
      apply List.map_congr_left
      intro q hq
      rw [hR q (List.mem_range.mp hq),hg q (List.mem_range.mp hq)]
    change 16-used d ks (dir p v).val=s.incidence[v.val]! at hv
    change (numbers.map (fun q => if hasDir q (dir p v).val then F.count q else F.count (10+q))).sum + F.inc (dir p v) + extra d (dir p v).val=16 at hh
    unfold used at hv
    rw [hparts] at hv
    omega
  have hrep : rootRecipe (i3Index r)=s := by simp [rootRecipe,i3Index,r.isLt,s,rep]
  refine ⟨r,A,tag,hrep ▸ ?_⟩
  constructor
  · rfl
  · intro z hz; exact (notMem_empty z hz).elim
  · intro z hz; exact (notMem_empty z hz).elim
  · intro v
    change (nbr G (secondLayer G u) (F.coord (dir p v)) \ ∅).card=4
    simpa using (first_saturated G hf hd hm.ge hu _ (F.coord_mem (dir p v))).1
  · intro t
    by_cases htl : t<21
    · have htag : (outer G u).filter (fun x => tag x=t)=F.fiber (fwd p t) := by
        ext x
        simp only [Frame.fiber,mem_filter,tag]
        apply and_congr_right
        intro _
        exact ⟨fun h => ((inverse hp).2.1 (F.tag x)).1.symm.trans (congrArg (fwd p) h),
          fun h => (congrArg (back p) h).trans ((inverse hp).2.1 t).2⟩
      rw [htag]
      change F.count (fwd p t)=_
      obtain ⟨hft,_⟩ := (inverse hp).2.2 t htl
      rw [hpop' _ hft,hpop _ hft,((inverse hp).2.1 t).2]
    · have hnil : (outer G u).filter (fun x => tag x=t)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hx,he⟩ := mem_filter.mp hx
        have hh := ((inverse hp).2.2 _ (Nat.lt_succ_of_le (H.range_tag _ hx))).2
        exact htl (he ▸ hh)
      have hnone : s.bins.find? (fun b => b.tag==t)=none := by
        apply List.find?_eq_none.mpr
        intro b hb
        have h := of_decide_eq_true (List.all_eq_true.mp (tail_bins r) b hb)
        simp [show b.tag≠t by omega]
      simp [hnil,bin,hnone,show (default : Bin).size=0 by rfl]
  · exact hinc
  · intro x hx v
    change (nbr G (nbr G (secondLayer G u) (F.coord (dir p v)) \ ∅) x).card=_
    simp only [sdiff_empty]
    change F.paths (dir p v) x=_
    exact (H.path_eq _ _ hx).trans ((hdir v).2 _ (Nat.lt_succ_of_le (H.range_tag _ hx)))
  · intro x hx y hy he
    exact mix_of_sketch F H (back p) s hnmix hpmix hx hy he
  · intro row hr n hn
    obtain ⟨hzero,hpos⟩ := hrule row hr n hn
    rw [cross_from_bag F.tag tag (back p) row (expected d) (fun _ _ => rfl) H.positives]
    · exact hpos
    · intro x hx y hy he hnot
      rcases H.regular_edge _ hx _ hy he hnot with ⟨h,h'⟩|⟨h,h'⟩
      · rw [h']; exact hzero _ h
      · rw [h']; exact (ruleWeight_comm (back p) row _ _).trans (hzero _ h)

theorem type_of_I_three_of_checks (hc : ∀ k, cellsCheck k=true) (hl : ∀ k, demandsCheck k=true)
    (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5)
    (hm : G.edgeFinset.card=135) (hu : G.degree u=5) (hi : I G u=3) :
    ∃ r : Fin 37, H35SAT.TypeK (i3Index r) := by
  let F : Frame G u := ⟨Fintype.equivOfCardEq (show Fintype.card (Fin 5) = Fintype.card ↥(firstLayer G u) by
    rw [Fintype.card_fin,Fintype.card_coe]; exact hu.symm)⟩
  obtain ⟨r,A,tag,hfit⟩ := realizes F hf hd hm hu hi
  refine ⟨r,model_of_colors_of_checks G hc hl (hfit.localModel hf hd hm hu) hf hd hm ?_⟩
  intro h
  rw [← H35Recipe.i3_exact] at h
  change false=true at h
  cases h

end
end H35I3Map
#print axioms H35I3Map.type_of_I_three_of_checks
