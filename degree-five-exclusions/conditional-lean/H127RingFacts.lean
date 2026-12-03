import H127RingEncoding
import H127FreeMapModel
open Finset SimpleGraph
namespace H127Ring
open H127 H127Edge H127Number H127Signature H127FreeMap H127SAT H127Circuit H127Twin H127Fine H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma linked_iff {R : EdgeRoot G true} {p : Frame} (Y : EdgeName R) (M : Matches Y p) (s t : Bool)
    (i : {x // x∈tips true s}) (j : {x // x∈tips true t}) :
    linked p s t i j=true ↔ both G (R.pt false) (R.pt true) (limb Y s i) (limb Y t j) := by
  simp only [linked,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨c,hc,hl,hr⟩
    have h := M.special.mem_iff.mp hc
    change c∈((bodySet R).toList.map (sideCell Y)).filter Cell.marked at h
    obtain ⟨hz,hm⟩ := List.mem_filter.mp h
    obtain ⟨z,hmemb,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hv,hcorner⟩ := mem_filter.mp (mem_toList.mp hmemb)
    exact ⟨z,hv,is_marked.mp ⟨hcorner,hm⟩,of_decide_eq_true ((bit_limb (X:=Y) s i z) ▸ hl),
      of_decide_eq_true ((bit_limb (X:=Y) t j z) ▸ hr)⟩
  · rintro ⟨z,hz,hm,hl,hr⟩
    obtain ⟨hc,hm⟩ := (is_marked (X:=Y)).mpr hm
    refine ⟨sideCell Y z,M.special.mem_iff.mpr ?_,?_,?_⟩
    · exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨z,mem_toList.mpr (mem_filter.mpr ⟨hz,hc⟩),rfl⟩,hm⟩
    · exact (bit_limb (X:=Y) s i z).trans (decide_eq_true hl)
    · exact (bit_limb (X:=Y) t j z).trans (decide_eq_true hr)

lemma mapped_pairs {α β γ δ ε ζ : Type} (xs : List α) (ys : List β) (f : α→γ) (g : β→δ)
    (a : α→β→ε) (b : γ→δ→ζ) (h : ε→ζ) (eq : ∀ i∈xs,∀ j∈ys,h (a i j)=b (f i) (g j)) :
    (xs.flatMap fun x => ys.map (a x)).map h=(xs.map f).flatMap fun x => (ys.map g).map (b x) := by
  simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  apply List.flatMap_congr;intro x hx;exact List.map_congr_left (eq x hx)

lemma mapped_within {α β γ δ : Type} (xs : List α) (f : α→β) (a : α→α→γ) (b : β→β→δ)
    (h : γ→δ) (eq : ∀ i∈xs,∀ j∈xs,h (a i j)=b (f i) (f j)) :
    (within xs a).map h=within (xs.map f) b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [within,List.map_cons,List.map_append,List.map_map,Function.comp_def]
    rw [List.map_congr_left (fun j hj => eq x (by simp) j (by simp [hj])),ih (fun i hi j hj => eq i (by simp [hi]) j (by simp [hj]))]

variable {p : Frame} (e : Ix p ≃ ↥(live G)) (P : Fits p (matrix G e))
include P in
lemma observed {q : Frame} {T : EdgeRoot G true} (Y : EdgeName T) (M : Matches Y q)
    (u v : Ix p) (hu : vertex G e u=T.pt false) (hv : vertex G e v=T.pt true)
    (ls rs : List (Ix p)) (l r : Ix p→Branch)
    (hl : ∀ x∈ls,limb Y false ⟨l x,by simp [tips]⟩=vertex G e x)
    (hr : ∀ x∈rs,limb Y true ⟨r x,by simp [tips]⟩=vertex G e x) :
    (seen p u v ls rs).map (val (assignment (matrix G e)))=signature q (ls.map l) (rs.map r) := by
  let g := assignment (matrix G e)
  have sh (s t : Bool) (x y : Ix p) (i : {b // b∈tips true s}) (j : {b // b∈tips true t})
      (hx : limb Y s i=vertex G e x) (hy : limb Y t j=vertex G e y) :
      val g (share p u v x y)=linked q s t i j := by
    apply Bool.eq_iff_iff.mpr
    rw [share_iff e P,linked_iff Y M s t i j,hu,hv,hx,hy]
  have cr (x) (hx : x∈ls) (y) (hy : y∈rs) : val g (arc p x y)=q.crosses (l x) (r y) := by
    apply Bool.eq_iff_iff.mpr
    rw [eval_edge P,matrix_true]
    change G.Adj _ _ ↔ q.edges.contains (single (l x),single (r y))=true
    rw [List.contains_iff_mem,M.core.mem_iff,Y.cross_iff ⟨l x,by simp [tips]⟩ ⟨r y,by simp [tips]⟩,hl x hx,hr y hy]
  simp only [seen,signature,read_table_fn,List.map_append]
  rw [mapped_pairs ls rs l r (arc p) q.crosses (val g) cr,
      mapped_pairs ls rs l r (share p u v) (linked q false true) (val g) (fun x hx y hy => sh false true x y _ _ (hl x hx) (hr y hy)),
      mapped_within ls l (share p u v) (linked q false false) (val g) (fun x hx y hy => sh false false x y _ _ (hl x hx) (hl y hy)),
      mapped_within rs r (share p u v) (linked q true true) (val g) (fun x hx y hy => sh true true x y _ _ (hr x hx) (hr y hy))]
  simp only [List.map_map,Function.comp_def,val_atLeast,mark_total e P,hu,hv,M.special.length_eq,Y.marked_eq]
end H127Ring
#print axioms H127Ring.observed
