import H127EdgeTransport
import H127EdgeCaps
open Finset SimpleGraph
open scoped BigOperators
open private H35c.directions_cover from H35_131c
namespace H127Edge
open H127 H127Number H127SAT H127Fine H127Twin H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {reg : Bool} {R : EdgeRoot G reg} {p : Frame} (X : EdgeName R) (C : EdgeCase G reg) (M : Matches X p)
  (e : Ix p ≃ ↥(live G)) (hn : ∀ i,tint X (vertex G e i)=label p i)
include hn
lemma length_first (s : Bool) : (first p s).length=(A G (R.pt s)).card := by
  unfold first select
  rw [←List.countP_eq_length_filter]
  apply named_count G e _ _ (first_live G _)
  intro i; rw [←hn,X.first_tint]

include C M
lemma matrix_compatible : Compatible p (matrix G e) := by
  have inner (s : Bool) : 2*innerN (m:=matrix G e) s=arcs G (B G (R.pt s)) (B G (R.pt s)) :=
    named_inner G e _ (select_unique _) _ (second_live G _) (in_second X e hn s)
  constructor
  · exact matrix_symm G e
  · exact matrix_diag G e
  · intro x y b hb
    rw [←hn,←hn] at hb
    exact X.fixed_graph C M (v_mem G e x) (v_mem G e y) hb
  · intro x
    have ht : tag p.shape x=if !p.regular && (label p x==Label.root false) then Site.low else Site.special := by
      simp [tag,Frame.shape,label]
    dsimp only
    rw [ht,named_degree,M.reg_eq]
    cases reg
    · by_cases h : label p x=.root false
      · have he := (X.tint_root false _).mp ((hn x).trans h)
        have d4 : G.degree (vertex G e x)=4 := he.symm ▸ R.degree false
        simp [h,d4,degreeRange]
      · have he : vertex G e x≠R.pt false := fun hh => h ((hn x).symm.trans ((X.tint_root ..).mpr hh))
        have hh := R.high _ (v_mem G e x) (.inr he)
        simp [h,hh,degreeRange]
    · have hh := R.high _ (v_mem G e x) (.inl rfl)
      simp [hh,degreeRange]
  · intro s x
    rw [outer_parent X e hn]
    exact (neighbor_bound _ _).trans (C.deg _)
  · intro s x i
    have hh := List.Sublist.countP_le (p:=matrix G e x) (List.filter_sublist (p:=fun z =>
      (allowed p (label p i) (label p z)).getD false) (l:=second p s))
    change rawBranch (m:=matrix G e) s x i ≤ rawCount (m:=matrix G e) s x at hh
    rw [outer_parent X e hn] at hh
    exact hh.trans ((neighbor_bound _ _).trans (C.deg _))
  · exact fun s => X.local_cap C M s _ (inner s)
  · intro s
    have hs : ((outer p s).map (rawLoss (m:=matrix G e) s)).sum=
        ∑ z∈U G (R.pt s),pathLoss G (R.pt s) z :=
      named_sum G e _ (select_unique _) _ (outer_live G _) (in_outer X e hn s) _ _ fun x hx =>
        loss_named X C M e hn s x hx (R.high_outer s ((in_outer X e hn ..).mp hx))
    have hh := X.total_cap C M s
    dsimp only at hh
    rw [←inner,←overlap_named X C M e hn,←hs] at hh
    rw [length_first X e hn]
    nlinarith only [hh]
  · intro s x hx y hy hxy i hi
    have hcover := H35c.directions_cover G C.far ((in_outer X e hn ..).mp hx)
      ((in_outer X e hn ..).mp hy) ((matrix_true ..).mp hxy)
    have hm := (in_first X e hn ..).mp hi
    have eq : dirs G (R.pt s) (vertex G e x) ∪ dirs G (R.pt s) (vertex G e y)=A G (R.pt s) := hcover
    rw [←eq,mem_union] at hm
    simpa only [Bool.or_eq_true_iff,decide_eq_true_eq,dir_named X C M e hn s x hi,dir_named X C M e hn s y hi] using hm
  · intro hr x y z hxy hxz
    exact decide_eq_false (C.triangle (M.reg_eq ▸ hr) ((matrix_true ..).mp hxy) ((matrix_true ..).mp hxz))
  · intro x
    obtain ⟨h0,h1,h2,h3⟩ := X.global_cap C M (v_mem G e x) _ _ (named_rep G e x) (allInner_eq G p e x)
    refine ⟨h0,h1,h2,?_⟩
    intro u hr hu he
    have hh := (X.tint_root ..).mp ((hn u).trans hu)
    exact h3 hr (hh ▸ (matrix_true ..).mp he)
  · exact named_close G e C.far

lemma matrix_fits
    (maximal : ∀ x y,label p x=label p y → ranked p (fun i j => matrix G e (Equiv.swap x y i) (Equiv.swap x y j))≤ranked p (matrix G e)) :
    Fits p (matrix G e) := by
  have h := matrix_compatible X C M e hn
  exact ⟨h.symm,h.diag,h.fixed,h.degree,h.parent,h.branchBound,h.localInner,h.budget,h.cover,h.triangle,h.repetition,maximal,h.close⟩

omit hn C M in
theorem edges_to_cnf (C' : EdgeCase G reg)
    (cover : ∀ k : Fin NQueries, ¬∃ σ,Satisfies (coverCNF k) σ)
    (stats : ∀ k : Fin 20, ¬∃ σ,Satisfies (headerCNF k) σ) :
    ∃ k : Fin NFrames, ∃ σ, Satisfies (indexed k) σ := by
  have hroot : Nonempty (EdgeRoot G reg) := by
    cases reg
    · exact choose_edge51 G C'.far C'.deg C'.edges C'.size
    · exact choose_edge130 G C'.far C'.deg C'.edges C'.size
  obtain ⟨root⟩ := hroot
  obtain ⟨k,X',hm⟩ := root.choose_frame C' cover
  obtain ⟨e',hn',hmax⟩ := X'.number (X'.population C' hm (header_checked stats k))
  exact ⟨k,model (matrix_fits X' C' hm e' hn' hmax)⟩

end H127Edge
#print axioms H127Edge.edges_to_cnf
