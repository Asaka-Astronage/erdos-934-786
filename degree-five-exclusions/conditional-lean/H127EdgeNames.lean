import H127EdgeRoot
open Finset SimpleGraph
open private H35c.active_mem H35c.adj_active H35c.mem_nbr H35c.nbr from H35_131c
namespace H127Edge
@[simp] lemma bit_zero (i : Branch) : bit 0 i=false := by fin_cases i <;> decide
@[simp] lemma bit_single (i j : Branch) : bit (single i) j=(j==i) := bit_build .. 
lemma single_inj : Function.Injective single := by
  intro a b h
  have h' := congrArg (fun x => bit x a) h
  simpa using h'
lemma some_bit (m : Mask) : m≠0 ↔ ∃ i,bit m i=true := by
  exact (by decide +kernel : ∀ (x : Mask), x≠0 ↔ ∃ i, bit x i=true) m
lemma single_bits (i : Branch) : bits (single i)=1 := (by decide +kernel : ∀ i : Branch, bits (single i)=1) i
lemma single_ne (i : Branch) : single i≠0 := (some_bit _).mpr ⟨i,by simp⟩
lemma ren_single (g : Equiv.Perm Branch) (i : Branch) : renMask g (single i)=single (g i) := by
  apply mask_ext
  intro j; simp only [renMask,bit_build,bit_single]
  apply Bool.eq_iff_iff.mpr; simp [Equiv.symm_apply_eq]
lemma bits_ren (g : Equiv.Perm Branch) (c : Mask) : bits (renMask g c)=bits c := by
  have h := (Equiv.Perm.map_finRange_perm g.symm).countP_eq (bit c)
  unfold bits
  rw [show bit (renMask g c) = (fun i => bit c (g.symm i)) from funext (bit_build _)]
  simpa [List.countP_map,Function.comp_def] using h
lemma marked_ren (g : Motion) (c : Cell) : (ren g c).marked=c.marked := by simp [Cell.marked,ren,bits_ren]
end H127Edge

namespace H127
open H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {reg : Bool} {R : EdgeRoot G reg} (X : EdgeName R)
lemma EdgeRoot.half_live (R : EdgeRoot G reg) (s : Bool) : sideSet G R.pt s⊆live G := fun _ hx =>
  first_live G _ (mem_erase.mp hx).2
lemma EdgeRoot.pt_live (R : EdgeRoot G reg) (s : Bool) : R.pt s∈live G := H35c.adj_active G (R.adj s)
lemma EdgeRoot.pt_inj (R : EdgeRoot G reg) : Function.Injective R.pt := by
  intro s t; cases s <;> cases t <;> simp [R.joins.ne,R.joins.ne.symm]
lemma opposite_disjoint {s : Bool} {x : V} (h : x∈sideSet G R.pt s) : x∉sideSet G R.pt (!s) := fun h' =>
  R.half_disjoint h (mem_erase.mp h').2
lemma EdgeName.tint_root (s : Bool) (x : V) : tint X x=.root s ↔ x=R.pt s := by
  cases s <;> unfold tint <;> split_ifs <;> simp_all [R.joins.ne.symm,R.joins.ne]
lemma EdgeName.tint_arm (s : Bool) (i : Branch) (x : V) : tint X x=.arm s i ↔
    ∃ hx : x∈sideSet G R.pt s, (X.num s ⟨x,hx⟩).val=i := by
  have hno (s : Bool) (h : x∈sideSet G R.pt s) (t : Bool) : x≠R.pt t := fun hh => R.root_nohalf t s (hh ▸ h)
  have sep : x∈sideSet G R.pt false → x∉A G (R.pt true) := R.half_disjoint
  cases s <;> unfold tint <;> split_ifs <;> simp_all [R.root_nohalf] <;> grind
lemma EdgeName.at_limb (s : Bool) (i) : tint X (limb X s i)=.arm s i.val :=
  (X.tint_arm ..).mpr ⟨limb_mem X s i,congrArg Subtype.val ((X.num s).apply_symm_apply i)⟩
lemma EdgeName.is_limb {s : Bool} {i : Branch} {x} (h : tint X x=.arm s i) :
    ∃ hi : i∈tips reg s, x=limb X s ⟨i,hi⟩ := by
  obtain ⟨hx,ht⟩ := (X.tint_arm ..).mp h
  have hi : i∈tips reg s := ht ▸ (X.num s ⟨x,hx⟩).property
  refine ⟨hi,?_⟩
  have he : X.num s ⟨x,hx⟩=⟨i,hi⟩ := Subtype.ext ht
  exact (congrArg Subtype.val ((X.num s).symm_apply_eq.mpr he.symm)).symm
lemma EdgeName.at_body {x : V} (h : corner R x) : tint X x=.rest (sideCell X x) := (tint_rest ..).mpr ⟨h,rfl⟩

lemma EdgeName.cross_pair {x y : V} (hx : x∈sideSet G R.pt false) (hy : y∈sideSet G R.pt true) :
    pairColor X (x,y)=(single (X.num false ⟨x,hx⟩).val,single (X.num true ⟨y,hy⟩).val) := by simp [pairColor,hx,hy]
lemma EdgeName.cross_iff (i : {a // a∈tips reg false}) (j : {a // a∈tips reg true}) :
    (single i.val,single j.val)∈graphCore X ↔ G.Adj (limb X false i) (limb X true j) := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨hm,hxy⟩ := mem_filter.mp (mem_toList.mp hm)
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    rw [X.cross_pair hx hy] at he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    have h1 := (X.num false).apply_eq_iff_eq_symm_apply.mp (Subtype.ext (single_inj h1))
    have h2 := (X.num true).apply_eq_iff_eq_symm_apply.mp (Subtype.ext (single_inj h2))
    simpa only [← congrArg Subtype.val h1,← congrArg Subtype.val h2,limb] using hxy
  · intro h
    apply List.mem_map.mpr
    refine ⟨(limb X false i,limb X true j),mem_toList.mpr (mem_filter.mpr ⟨mem_product.mpr
      ⟨limb_mem X false i,limb_mem X true j⟩,h⟩),?_⟩
    rw [X.cross_pair (limb_mem X false i) (limb_mem X true j)]
    simp [limb]

def restrictMotion (g : Motion) (hg : keeps reg g) (s : Bool) :
    {i // i∈tips reg s} ≃ {i // i∈tips reg s} where
  toFun i := ⟨g s i.val,(hg s i.val).mp i.property⟩
  invFun i := ⟨(g s).symm i.val,((hg s ((g s).symm i.val)).mpr (by simpa using i.property))⟩
  left_inv i := Subtype.ext ((g s).symm_apply_apply i.val)
  right_inv i := Subtype.ext ((g s).apply_symm_apply i.val)
def EdgeName.turn (g : Motion) (hg : keeps reg g) : EdgeName R :=
  ⟨fun s => (X.num s).trans (restrictMotion g hg s)⟩
lemma EdgeName.turn_limb (g : Motion) (hg : keeps reg g) (s : Bool) (i : {a // a∈tips reg s}) :
    limb (X.turn g hg) s (restrictMotion g hg s i)=limb X s i := by simp [limb,EdgeName.turn]
lemma EdgeName.turn_cell (g : Motion) (hg : keeps reg g) (x : V) : sideCell (X.turn g hg) x=ren g (sideCell X x) := by
  have h (s : Bool) : maskAt (X.turn g hg) s x=renMask (g s) (maskAt X s x) := by
    apply mask_ext
    intro j
    obtain ⟨i,rfl⟩ := (g s).surjective j
    rw [renMask,bit_build,(g s).symm_apply_apply]
    apply Bool.eq_iff_iff.mpr
    rw [maskAt_mem,maskAt_mem]
    by_cases hi : i∈tips reg s
    · have hi' := (hg s i).mp hi
      have eq := X.turn_limb g hg s ⟨i,hi⟩
      constructor <;> rintro ⟨_,h⟩
      · exact ⟨hi,eq ▸ h⟩
      · exact ⟨hi',eq.symm ▸ h⟩
    · have hn := mt (hg s i).mpr hi
      simp [hi,hn]
  exact Prod.ext (h false) (h true)
lemma EdgeName.turn_core (g : Motion) (hg : keeps reg g) : graphCore (X.turn g hg)=(graphCore X).map (ren g) := by
  unfold graphCore
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨x,y⟩ hm
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp (mem_toList.mp hm)).1
  rw [(X.turn g hg).cross_pair hx hy,Function.comp_apply,X.cross_pair hx hy]
  simp [ren,ren_single,EdgeName.turn,restrictMotion]
lemma EdgeName.turn_special (g : Motion) (hg : keeps reg g) :
    (graphFrame (X.turn g hg)).special=(graphFrame X).special.map (ren g) := by
  simp [graphFrame,graphCells,X.turn_cell,List.filter_map,List.map_map,Function.comp_def,marked_ren]

end H127
