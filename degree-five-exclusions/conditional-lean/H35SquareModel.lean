import H35SquareRootStats
import H35SquareTransport
import H35RealizeCounts
import H35Colored
import H35Demands
namespace H35SquareMap
open H35 H35Chart H35Enum H35Label H35Recipe H35SquareGraph Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

def reindexInner (A : Inner G u) (p : Fin 5 ≃ Fin 5) : Inner G u :=
  ⟨H35FreeGraph.reframe A.toFrame p,A.shared,A.second,A.single,A.clean⟩

set_option maxRecDepth 10000 in
theorem realizes_of_orbit (H : Hyp G u) (R : Root G u) (horbit : R.HasOrbit) :
    ∃ (r : Fin 5) (A : Inner G u) (tag : V → Nat), Realizes A (rootRecipe (squareIndex r)) tag := by
  obtain ⟨r,w,hw,hp,hmap,hks⟩ := horbit
  let rep := H35Sq.cert.reps[r.val]!
  let p := H35Enum.cert.perms[w.1]!
  let o := H35Sq.cert.orders[w.2]!
  let s := R.cfg
  let recp := square rep
  let f := back p o
  let g := fwd p o
  let ks := digits p rep.counts
  change H35Sq.mapped p o rep.cfg=s at hmap
  change ks=numbers.map R.count at hks
  have hh := unpack r w hw
  dsimp only at hh
  change (∀ t<24,f t<24 ∧ g t<24 ∧ f (g t)=t ∧ g (f t)=t ∧ pop (H35Sq.mapped p o rep.cfg) ks t=(bin recp (f t)).size ∧ _ ) ∧ _ at hh
  rw [hmap] at hh
  obtain ⟨ht,hd,hzero,hpos,hrules,htail⟩ := hh
  have inv (t : Nat) : f (g t)=t ∧ g (f t)=t := by
    by_cases h : t<24
    · exact ⟨(ht t h).2.2.1,(ht t h).2.2.2.1⟩
    · simp [f,g,back,fwd,show ¬t<20 by omega,show ¬t<23 by omega]
  have hK (q : Nat) (hq : q<10) : ks[q]! =R.count q := by rw [hks];simp [numbers,getElem!_pos,hq]
  have hpop (t : Nat) (ht : t<24) : R.count t=pop s ks t := by
    unfold pop
    split
    · next h => exact (hK _ h).symm
    · next hn =>
      split
      · next h =>
        have hq : t-10<10 := by omega
        have hg := (R.group_fits H hq).1
        rw [show 10+(t-10)=t by omega] at hg
        rw [hK _ hq]; exact hg.symm
      · have hx := R.extra_pop H (by omega : 20≤t) ht
        by_cases h : t<23
        · simpa [extraPop,h] using hx
        · have he : t=23 := by omega
          subst t; exact R.ab_count H
  have hinc (v : Fin 5) : R.inc (H35I3Map.dir p v)=recp.incidence[v.val]! := by
    let j := H35I3Map.dir p v
    have hv := (hd v).2.1
    change (if j.val<2 then 15 else 16)-used s ks j.val=recp.incidence[v.val]! at hv
    have hpath := R.path_total H j
    have hparts : numbers.map (fun q => if hasDir q j.val then ks[q]! else pop s ks (10+q))=
        numbers.map (fun q => if hasDir q j.val then R.count q else R.count (10+q)) := by
      apply List.map_congr_left; intro q hq; have hi := List.mem_range.mp hq
      rw [hK q hi,← hpop _ (by omega)]
    unfold used at hv; rw [hparts] at hv
    change _+R.inc j+H35Sq.extras s j.val=_ at hpath
    change R.inc j=_; omega
  let A := reindexInner (R.inner H) (H35I3Map.equiv p hp)
  have jcoord (v : Fin 5) : A.toFrame.coord v=R.coord (H35I3Map.dir p v) := rfl
  have jinc (v : Fin 5) : A.toFrame.inc v=R.inc (H35I3Map.dir p v) := rfl
  have jchild (v : Fin 5) : A.child v=(R.inner H).child (H35I3Map.dir p v) := rfl
  let tag := fun x => f (R.tag x)
  have hrec : rootRecipe (squareIndex r)=recp := by
    have h1 : ¬45+r.val<37 := by omega
    have h2 : ¬45+r.val<45 := by omega
    simp [rootRecipe,squareIndex,recp,rep,h1,h2]
  refine ⟨r,A,tag,hrec ▸ ?_⟩
  constructor
  · rfl
  · intro z hz v; obtain rfl : z=R.opp := mem_singleton.mp hz
    rw [jcoord,R.opp_dir H,show recp.square=true from rfl]; simpa using (hd v).1
  · intro z hz x hx; obtain rfl : z=R.opp := mem_singleton.mp hz
    change G.Adj R.opp x ↔ (bin recp (f (R.tag x))).shared=true
    rw [(ht _ (R.bound H hx)).2.2.2.2.2,(R.tag_info H hx).2.2]
    simp [Root.X,H35.special,mem_nbr,hx]
  · intro v
    rw [jchild,R.child_card H,show recp.square=true from rfl]
    by_cases hv : v.val<2
    · have h : (H35I3Map.dir p v).val<2 := (hd v).1.mpr hv
      simp only [hv,h,decide_true,Bool.and_true,ite_true]
    · have h : ¬(H35I3Map.dir p v).val<2 := (hd v).1.not.mpr hv
      simp only [hv,h,decide_false,Bool.and_false,Bool.false_eq_true,ite_false]
  · intro t
    have he : (outer G u).filter (fun x => tag x=t)=R.fiber (g t) := by
      ext x; simp only [Root.fiber,mem_filter,tag]; apply and_congr_right; intro _
      exact ⟨fun h => (inv _).2.symm.trans (congrArg g h),fun h => (congrArg f h).trans (inv _).1⟩
    rw [he]; change R.count (g t)=_
    by_cases h : t<24
    · have hg := (ht t h).2.1
      rw [hpop _ hg]
      have hh := (ht _ hg).2.2.2.2.1
      rwa [(inv t).1] at hh
    · have hg : g t=t := by simp [g,fwd,show ¬t<20 by omega,show ¬t<23 by omega]
      have hn : R.fiber t=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by
        obtain ⟨hu,he⟩ := mem_filter.mp hx; exact h (he ▸ R.bound H hu))
      have hs : recp.bins.find? (fun b => b.tag==t)=none := by
        apply List.find?_eq_none.mpr; intro b hb; have := htail _ hb; simp [show b.tag≠t by omega]
      simp [hg,Root.count,hn,bin,hs,show (default : Bin).size=0 by rfl]
  · intro v; exact (jinc v).trans (hinc v)
  · intro x hx v
    let j := H35I3Map.dir p v
    have hgt : 0<R.count (R.tag x) := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    rw [hpop _ (R.bound H hx)] at hgt
    have hv := ((hd v).2.2 _ (R.bound H hx)).resolve_left (Nat.ne_of_gt hgt)
    have hh := R.child_paths H hx j
    rw [R.paths_at H hx j] at hh
    have hsp := (R.tag_info H hx).2.2
    rw [jchild]
    change (nbr G ((R.inner H).child j) x).card=listed recp (f (R.tag x)) v
    change pathVec (H35Sq.description R.base (R.tag x)) j.val - (H35Sq.special (R.tag x) && j.val<2).toNat=listed recp (f (R.tag x)) v at hv
    have hn : (if x∈R.X ∧ j.val<2 then 1 else 0)=(H35Sq.special (R.tag x) && j.val<2).toNat := by
      by_cases hj : j.val<2
      · rw [decide_eq_true hj]; simp only [hj,and_true,Bool.and_true]
        by_cases hx' : x∈R.X
        · rw [if_pos hx',hsp.mpr hx']; rfl
        · rw [if_neg hx',Bool.eq_false_iff.mpr (hsp.not.mpr hx')]; rfl
      · simp only [hj,and_false,ite_false,decide_false,Bool.and_false,Bool.toNat_false]
    rw [hn] at hh
    omega
  · intro x hx y hy ha
    change outerMix recp (f (R.tag x)) (f (R.tag y))=true
    by_cases h : orient x y∈positiveEdges G u
    · have he : R.code (orient x y)∈R.edgeList := R.edge_perm.mem_iff.mpr (List.mem_map.mpr ⟨_,mem_toList.mpr h,rfl⟩)
      have hh := hpos _ he
      change outerMix recp (f (R.code (orient x y)/24)) (f (R.code (orient x y)%24))=true at hh
      have hcode : R.code (orient x y)=H35Sq.edgeCode (R.tag x) (R.tag y) := by unfold Root.code orient; split <;> simp [H35Sq.edgeCode,min_comm,max_comm]
      have hl := R.bound H hx; have hr := R.bound H hy
      rw [hcode] at hh
      have hmin : H35Sq.edgeCode (R.tag x) (R.tag y)/24=min (R.tag x) (R.tag y) := by unfold H35Sq.edgeCode;omega
      have hmax : H35Sq.edgeCode (R.tag x) (R.tag y)%24=max (R.tag x) (R.tag y) := by unfold H35Sq.edgeCode;omega
      rw [hmin,hmax] at hh
      rcases le_total (R.tag x) (R.tag y) with h|h
      · simpa [min_eq_left h,max_eq_right h] using hh
      · exact (outerMix_comm ..).trans (by simpa [min_eq_right h,max_eq_left h] using hh)
    · exact hzero _ _ ((R.available H hx hy ha).2.1 h)
  · intro z hz n hn
    obtain ⟨hz0,hzpos⟩ := hrules z hz n hn
    rw [cross_from_bag R.tag tag f z (R.edgeList.map Root.decode) (fun _ _ => rfl) (R.bag H)]
    · change (R.edgeList.map (fun e => H35I3Map.ruleWeight f z (e/24) (e%24))).sum=n at hzpos
      rw [List.map_map]; exact hzpos
    · intro x hx y hy he hn
      exact hz0 _ _ ((R.available H hx hy he).2.1 hn)

theorem type_of_root_orbit (H : Hyp G u) (C : Root G u) (ho : C.HasOrbit) :
    ∃ r : Fin 5,H35SAT.TypeK (squareIndex r) := by
  obtain ⟨r,A,tag,R⟩ := realizes_of_orbit H C ho
  refine ⟨r,model_of_colors_of_checks G cells_checked demands_checked (R.localModel H.near H.max_degree H.edges H.reg) H.near H.max_degree H.edges ?_⟩
  intro h; rw [← square_exact] at h; change false=true at h; cases h
end
end H35SquareMap
#print axioms H35SquareMap.type_of_root_orbit
