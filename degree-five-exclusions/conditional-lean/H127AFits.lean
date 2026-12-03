import H127AGeometry
open Finset SimpleGraph
open private H35c.mem_nbr H35c.outer_spec H35c.outer_degree H35c.second_degree_eq H35c.directions_cover
  H35c.nbr H35c.cross from H35_131c
namespace H127A
open H127 H127Number H127SAT H127Fine H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (C : Context G u) {D : Naming G u} {f : Spec} {e : Id f.base ≃ ↥(live G)} (L : Aligned D e)
local notation "vtx" => vertex G e
local notation "mat" => matrix G e
include L
lemma root_adj (y : Id f.base) : G.Adj u (vtx y) ↔ ∃ i,tag f.base y=.spoke i := by
  constructor
  · intro h
    let w : ↥(A G u) := ⟨vtx y,(mem_A G).mpr h⟩
    exact ⟨D.symm w,(L.arm ..).mpr (congrArg Subtype.val (D.apply_symm_apply w)).symm⟩
  · rintro ⟨i,h⟩
    rw [(L.arm ..).mp h]
    exact (mem_A G).mp (D i).property

include C in
lemma arm_adj (i : Fin 4) (y : Id f.base) : G.Adj (D i).val (vtx y) ↔
    tag f.base y=.root ∨ (tag f.base y).branch i=true := by
  rw [←G.mem_neighborFinset]
  rw [kids_near C D,mem_insert,L.root,L.kid]

include C in
lemma allowed_true (x y : Id f.base) (a : mat x y=true) :
    permits f.base (get f) x y=true := by
  have had := (matrix_true ..).mp a
  simp only [permits]
  split
  next h =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
    apply List.all_eq_true.mpr
    intro i _
    simpa using covers C L (List.mem_filter.mpr ⟨List.mem_finRange _,hx⟩)
      (List.mem_filter.mpr ⟨List.mem_finRange _,hy⟩) a i
  next =>
    split
    next h =>
      have hy := (Bool.and_eq_true_iff.mp h).2
      apply List.all_eq_true.mpr
      intro i _
      by_cases hb : (tag f.base x).branch i=true
      · simp [hb,kid_vector L hb hy had]
      · simp [Bool.eq_false_iff.mpr hb]
    next =>
      split
      next h =>
        have hx := (Bool.and_eq_true_iff.mp h).2
        apply List.all_eq_true.mpr
        intro i _
        by_cases hb : (tag f.base y).branch i=true
        · simp [hb,kid_vector L hb hx had.symm]
        · simp [Bool.eq_false_iff.mpr hb]
      next => rfl

include C in
lemma fixed_root (x y : Id f.base) (hx : tag f.base x=.root) (b : Bool)
    (h : restricted f.base (tag f.base x) (tag f.base y)=some b) : mat x y=b := by
  rw [hx] at h
  have he := root_adj L y
  change decide (G.Adj (vtx x) (vtx y))=b
  rw [(L.root x).mp hx]
  cases hy : tag f.base y <;> simp [hy,restricted] at h he <;> simp [←h,he]

include C in
lemma fixed_arm {x y : Id f.base} {i : Fin 4} (hx : tag f.base x=.spoke i) (b : Bool)
    (h : restricted f.base (tag f.base x) (tag f.base y)=some b) : mat x y=b := by
  rw [hx] at h
  have he := arm_adj C L i y
  change decide (G.Adj (vtx x) (vtx y))=b
  rw [(L.arm ..).mp hx]
  simp only [he]
  cases hy : tag f.base y <;> simp [hy,Site.branch,restricted] at h ⊢ <;> simp_all

omit L in
lemma restricted_flip (s : Shape) (t w : Site) : restricted s t w=restricted s w t := by
  cases t <;> cases w <;> simp [restricted,union_comm]

include C in
lemma fixed_nonroot {x y : Id f.base} (b : Bool) (h : restricted f.base (tag f.base x) (tag f.base y)=some b) :
    mat x y=b := by
  by_cases hx0 : tag f.base x=.root
  · exact fixed_root C L _ _ hx0 _ h
  by_cases hy0 : tag f.base y=.root
  · rw [matrix_symm G e x y]
    exact fixed_root C L _ _ hy0 _ ((restricted_flip ..) ▸ h)
  by_cases hx1 : ∃ i, tag f.base x=.spoke i
  · obtain ⟨i,hi⟩ := hx1; exact fixed_arm C L hi _ h
  by_cases hy1 : ∃ i, tag f.base y=.spoke i
  · obtain ⟨i,hi⟩ := hy1
    rw [matrix_symm G e x y]
    exact fixed_arm C L hi _ ((restricted_flip ..) ▸ h)
  have ch {x y : Id f.base} {ds ts : Dirs} (hx : tag f.base x=.child ds) (hy : tag f.base y=.ordinary ts)
      (hn : ¬ds⊆ts) : mat x y=false := by
    apply Bool.eq_false_iff.mpr
    intro ha
    obtain ⟨i,hi,hn⟩ := not_subset.mp hn
    have hz := kid_vector L (x:=x) (y:=y) (i:=i) (by simp [hx,Site.branch,hi])
      (by simp [hy,Site.outer]) ((matrix_true ..).mp ha)
    simp [L.ordinary y ts hy i,hn] at hz
  have ou {a d : Dirs} (hx : tag f.base x=.ordinary a) (hy : tag f.base y=.ordinary d)
      (hn : a∪d≠univ) : mat x y=false := by
    apply Bool.eq_false_iff.mpr
    intro ha
    apply hn
    apply eq_univ_of_forall
    intro i
    have hh := covers C L (x:=x) (y:=y) (by simp [outside,sites,hx,Site.outer])
      (by simp [outside,sites,hy,Site.outer]) ha i
    simp [L.ordinary x a hx i,L.ordinary y d hy i] at hh
    apply mem_union.mpr
    by_cases hi : i∈a <;> by_cases hj : i∈d <;> simp_all
  have cc (hs : f.base.innerArcs=0) (hx : (tag f.base x).second=true) (hy : (tag f.base y).second=true) : mat x y=false :=
    decide_eq_false (independent (L.inn ▸ hs) ((L.layer x).mp hx) ((L.layer y).mp hy))
  have nx := L.noLow x; have ny := L.noLow y
  cases hx : tag f.base x <;> cases hy : tag f.base y <;>
    simp [hx,hy,restricted] at h hx0 hy0 hx1 hy1 nx ny <;>
    (try split at h) <;> simp_all [Site.second]
  rw [matrix_symm G e x y]
  exact ch hy hx h.1

include C in
lemma fine_fits : FitsFine f mat := by
  have dh (x : Id f.base) : G.degree (vtx x)=if tag f.base x=.root then 4 else 5 := by
    by_cases hr : tag f.base x=.root
    · rw [if_pos hr,(L.root x).mp hr,C.deg]
    · rw [if_neg hr]
      exact C.high _ (v_mem G e x) (mt (L.root x).mpr hr)
  have dg (x : Id f.base) : (degreeRange f.base (tag f.base x)).1=G.degree (vtx x) ∧
      (degreeRange f.base (tag f.base x)).2=G.degree (vtx x) := by
    rw [dh]
    have h := L.noLow x
    cases ht : tag f.base x <;> simp_all [degreeRange,L.low]
  have cv (x y : Id f.base) (hx : x∈outside f.base) (hy : y∈outside f.base) (ha : mat x y=true)
      (i : Fin 4) : trueDir mat x i || trueDir mat y i = true := by
    have h := covers C L hx hy ha i
    simpa only [trueDir,any_iff_count,directions L x hx,directions L y hy,Bool.or_eq_true_iff,decide_eq_true_eq] using h
  have rep0 : repeatsAt G u=0 := by
    rw [←repeatSum G]
    exact sum_eq_zero fun z hz => by rw [C.parent z hz]; decide
  have budget := budgets51 G C.candidate.far C.candidate.deg C.candidate.edges C.candidate.size C.deg
  refine ⟨?_,?_,?_,directions L,?_,?_,?_,?_⟩
  · refine ⟨matrix_symm G e,matrix_diag G e,(fun x y => fixed_nonroot C L (x:=x) (y:=y)),?_,?_,(fun x hx y hy => cv x y hx hy),?_,named_close G e C.candidate.far⟩
    · intro x
      simp only [named_degree,(dg x).1,(dg x).2,le_refl,and_self]
    · intro x d ht i
      have hx : x∈outside f.base := List.mem_filter.mpr ⟨List.mem_finRange _,by simp [ht,Site.outer]⟩
      exact (directions L x hx i).trans (L.ordinary x d ht i)
    · intro ht; simp [L.tri] at ht
  · intro x y hn
    exact Bool.eq_false_iff.mpr fun ha => by simpa [allowed_true C L x y ha] using hn
  · intro x y i hx hy
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,named_near,(L.arm x i).mp hx,L.parents y hy]
    exact outer_spoke C D ((L.outer y).mp hy) i
  · intro x hx
    rw [oc L,(dg x).1,L.parents x (List.mem_filter.mp hx).2,parent_sum C D]
    have h := H35c.outer_degree G ((outside_iff L x).mp hx)
    change parents G u (vtx x)+inside G u (vtx x)=G.degree (vtx x) at h
    omega
  · intro h0 _ x hx
    have hb := (second_iff L x).mp hx
    have hh : arcs G (B G u) (B G u)=0 := L.inn.symm.trans h0
    have zero := single_le_sum (f:=fun z => (nb G (B G u) z).card) (fun _ _ => Nat.zero_le _) hb
    change (nb G (B G u) (vtx x)).card ≤ arcs G (B G u) (B G u) at zero
    have h := H35c.second_degree_eq G hb
    change (common G u (vtx x)).card + inside G u (vtx x) + (nb G (B G u) (vtx x)).card=G.degree (vtx x) at h
    rw [C.parent _ hb,C.high _ (v_mem G e x) ((mem_B G).mp hb).1.symm] at h
    rw [oc L]; omega
  · intro x
    have hr := named_rep G e x
    have low (y : Id f.base) : isLow f.base y=true ↔ vtx y=u := by
      simp [isLow,L.noLow,L.root]
    by_cases hx : vtx x=u
    · rw [hx,rep0] at hr
      refine ⟨by omega,fun _ => by omega,fun _ _ _ => by omega,?_⟩
      simp [L.size]
    · have hh := (budget.2 (vtx x) (v_mem G e x) hx).2
      refine ⟨by omega,fun h => (hx ((low x).mp h)).elim,?_,?_⟩
      · intro y hl ha
        have hy := hh.2 ((low y).mp hl ▸ (matrix_true ..).mp ha)
        simp only [L.size,ite_true]; omega
      · simp [L.size]
  · simp [L.size]

include C in
lemma fine_model : ∃ σ,H35Gadgets.Satisfies (H127Fine.cnf f) σ := by
  exact H127Fine.model (fine_fits C L)

end H127A
#print axioms H127A.fine_model
