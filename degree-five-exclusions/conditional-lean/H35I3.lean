import H35Chart
import H35Arithmetic

namespace H35Chart.Frame
open H35 Finset SimpleGraph H35Enum H35Arithmetic
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {u : V} (F : Frame G u)

/-- Tags 0--9 identify a two-direction set, 10--19 a missing two-direction
set, and 20 the sole exceptional vertex when it exists. -/
def tag (x : V) := if a G u x=2 then index (F.dirset x) else
  if a G u x=3 ∧ duplicates G u x=0 then 10+index (univ \ F.dirset x) else 20
def fiber (t : Nat) := (outer G u).filter fun x => F.tag x=t
def count (t : Nat) := (F.fiber t).card
def maskTag (t : Nat) := if t<10 then pair t else univ \ pair (t-10)
def pairCode (a b : Nat) := 10*min a b+max a b

theorem mask_mem {t : Nat} (ht : t<20) (v : Fin 5) :
    v ∈ maskTag t ↔ (if t<10 then hasDir t v else !(hasDir (t-10) v)) = true := by
  by_cases hl : t<10 <;> simp [maskTag,hl,pair]

theorem tag_ordinary (hb : B G u=0) {x : V}
    (ha : a G u x=2 ∨ a G u x=3) (hdup : duplicates G u x=0) :
    F.tag x<20 ∧ F.dirset x=maskTag (F.tag x) ∧ (F.tag x<10 ↔ a G u x=2) := by
  have h1 := directions_le_weight G u x
  have hsize := F.dir_card x
  have hz := hdup
  unfold duplicates at hdup
  rw [weight_of_B_zero G hb] at h1 hdup
  have card : (F.dirset x).card=a G u x := by omega
  rcases ha with h2|h3
  · obtain ⟨ht,he⟩ := pair_checked (F.dirset x) (card.trans h2)
    simp [tag,h2,maskTag,ht,he]; omega
  · have h2 : a G u x ≠ 2 := by omega
    have cc : (univ \ F.dirset x).card=2 := by simp [card_sdiff_of_subset,card,h3]
    obtain ⟨ht,he⟩ := pair_checked (univ \ F.dirset x) cc
    simp [tag,h2,h3,hz,maskTag,ht,he]; omega

theorem tag_exception {t : V} (h : a G u t=4 ∨ (a G u t=3 ∧ duplicates G u t=1)) : F.tag t=20 := by
  rcases h with h | ⟨h,h'⟩ <;> simp_all [tag]

def pairRR (e : V × V) := pairCode (F.tag e.1-10) (F.tag e.2-10)
def rrSet := (positiveEdges G u).filter (fun e => 10 ≤ F.tag e.1 ∧ F.tag e.1<20 ∧ 10 ≤ F.tag e.2 ∧ F.tag e.2<20)
def rrNumbers := ((F.rrSet.toList.map F.pairRR).mergeSort (· ≤ ·))

/-- Every edge between ordinary three-direction vertices has disjoint missing
pairs. Both the direction numbering and the endpoint numbering are arbitrary. -/
theorem rr_valid (hf : ¬Erdos934.HasFarEdges G 3) {e : V×V} (he : e ∈ F.rrSet)
    (hmask : ∀ x ∈ outer G u, F.tag x<20 → F.dirset x=maskTag (F.tag x)) :
    F.pairRR e ∈ edgeTypes := by
  obtain ⟨he,h1,h2,h3,h4⟩ := mem_filter.mp he
  obtain ⟨hx,hy,hxy,_⟩ := (mem_edgesIn G).mp (mem_filter.mp he).1
  have hc := F.union_dirs hf hx hy hxy
  rw [hmask e.1 hx h2,hmask e.2 hy h4] at hc
  simp only [maskTag,if_neg (by omega : ¬F.tag e.1<10),if_neg (by omega : ¬F.tag e.2<10)] at hc
  let i := F.tag e.1-10
  let j := F.tag e.2-10
  have hi : i<10 := by dsimp [i]; omega
  have hj : j<10 := by dsimp [j]; omega
  have hd (v : Fin 5) : ¬(hasDir i v=true ∧ hasDir j v=true) := by
    rintro ⟨ha,hb⟩
    have hm : v ∈ (univ \ pair i) ∪ (univ \ pair j) := by rw [show (univ \ pair i) ∪ (univ \ pair j)=univ from hc]; exact mem_univ v
    simp [pair,ha,hb] at hm
  have hne : i≠j := by
    intro he
    have hh : (pair i).card=2 := (pair_fields ⟨i,hi⟩).1
    obtain ⟨v,hv⟩ := card_pos.mp (show 0<(pair i).card by omega)
    have hp : hasDir i v=true := (mem_filter.mp hv).2
    exact hd v ⟨hp,he ▸ hp⟩
  have adm (a b : Nat) (ha : a<10) (hb : b<10) (h : a<b)
      (hd : ∀ v : Fin 5, ¬(hasDir a v=true ∧ hasDir b v=true)) : 10*a+b ∈ edgeTypes := by
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr ha,List.mem_filterMap.mpr ⟨b,List.mem_range.mpr hb,?_⟩⟩
    have hall : dirs.all (fun v => !(hasDir a v && hasDir b v))=true := by
      apply List.all_eq_true.mpr
      intro v hv
      have h' := hd ⟨v,List.mem_range.mp hv⟩
      have hfalse := Bool.eq_false_iff.mpr (fun hh => h' (Bool.and_eq_true_iff.mp hh))
      change !(hasDir a v && hasDir b v) = true
      rw [hfalse]
      rfl
    rw [if_pos (show (decide (a<b) && dirs.all (fun v => !(hasDir a v && hasDir b v)))=true by rw [hall]; simp [h])]
  change pairCode i j ∈ edgeTypes
  rcases lt_or_gt_of_ne hne with h|h
  · simpa [pairCode,min_eq_left h.le,max_eq_right h.le] using adm i j hi hj h hd
  · simpa [pairCode,min_eq_right h.le,max_eq_left h.le] using adm j i hj hi h (fun v h => hd v h.symm)

theorem plain_shape_mem {es : List Nat} (len : es.length=3) (order : es.Pairwise (· ≤ ·))
    (ht : ∀ n ∈ es,n ∈ edgeTypes) : Shape.mk 0 0 0 es ∈ shapes := by
  obtain ⟨e,f,g,rfl⟩ : ∃ e f g, es=[e,f,g] := by
    cases es with
    | nil => simp at len
    | cons e es => cases es with
      | nil => simp at len
      | cons f es => cases es with
        | nil => simp at len
        | cons g es => exact ⟨e,f,g,by simpa using len⟩
  have he := ht e (by simp)
  have hf := ht f (by simp)
  have hg := ht g (by simp)
  have hh : e≤f ∧ f≤g := by simpa [List.pairwise_cons] using
    (show e≤f ∧ f≤g from ⟨(List.pairwise_cons.mp order).1 _ (by simp),(List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1 _ (by simp)⟩)
  have hmem : Shape.mk 0 0 0 [e,f,g] ∈ plainShapes := List.mem_flatMap.mpr ⟨e,he,List.mem_flatMap.mpr ⟨f,hf,
    by simp only [ite_eq_left hh.1]; exact List.mem_filterMap.mpr ⟨g,hg,by simp [hh.2]⟩⟩⟩
  simp [shapes,hmem]

theorem plain_shape (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135)
    (hu : G.degree u=5) (hi : I G u=3) (h4 : nj G u 4=0) (nodup : ∀x ∈ outer G u, duplicates G u x=0) :
    Shape.mk 0 0 0 F.rrNumbers ∈ shapes ∧ F.rrSet=positiveEdges G u ∧
    (∀ x ∈ outer G u,F.tag x<20 ∧ F.dirset x=maskTag (F.tag x) ∧ (F.tag x<10 ↔ a G u x=2)) := by
  obtain ⟨hb,_,_,_⟩ := I_three_histogram G hf hd hm hu hi
  obtain ⟨hc,hedge⟩ := three_positive_edges G hf hd hm hu hi h4
  have ht (x : V) (hx : x ∈ outer G u) : a G u x=2 ∨ a G u x=3 := by
    rcases I_three_shapes G hf hd hm hu hi with ⟨_,hh,_⟩ | ⟨t,ht,hat,_⟩
    · exact (hh x hx).imp And.left And.left
    · have hpos : 0<nj G u 4 := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,hat⟩⟩
      omega
  have H (x : V) (hx : x ∈ outer G u) := F.tag_ordinary hb (ht x hx) (nodup x hx)
  have he : F.rrSet=positiveEdges G u := by
    apply filter_eq_self.mpr
    intro p hp
    obtain ⟨hx,hy,hxy,hord⟩ := (mem_edgesIn G).mp (mem_filter.mp hp).1
    have orient' : orient p.1 p.2=p := by simp [orient,hord]
    have ha := (hedge p.1 hx p.2 hy hxy).mp (by rw [orient']; exact hp)
    have h1 := H p.1 hx
    have h2 := H p.2 hy
    omega
  refine ⟨?_,he,H⟩
  apply plain_shape_mem
  · simp [rrNumbers,he,hc]
  · exact List.pairwise_mergeSort' (· ≤ ·) _
  · intro n hn
    have hperm := List.mergeSort_perm (le := fun a b : Nat => decide (a≤b)) (F.rrSet.toList.map F.pairRR)
    obtain ⟨e,he',rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hn)
    exact F.rr_valid hf (Finset.mem_toList.mp he') (fun x hx _ => (H x hx).2.1)

end
end H35Chart.Frame
#print axioms H35Chart.Frame.plain_shape
