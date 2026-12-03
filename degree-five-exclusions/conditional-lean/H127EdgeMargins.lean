import H127EdgeCensus
import H127CoverIndex
open Finset SimpleGraph
open scoped BigOperators
open private H35c.mem_nbr H35c.nbr H35c.cross H35c.cross_swap H35c.second_card_le_cross from H35_131c
namespace H127Edge
lemma mask_zero_bits : ∀ a : Mask, bits a=0 ↔ a=0 := by decide +kernel
lemma unmarked_extra : ∀ (c : Cell) (s : Bool), c.marked=false → extraWeight s c=0 := by decide +kernel
lemma unmarked_share : ∀ (c : Cell) (s : Bool), c.marked=false → shareWeight s c=0 := by decide +kernel
lemma filter_sum_zero {α : Type*} (xs : List α) (f : α→Bool) (w : α→Nat) (hz : ∀ c, f c=false → w c=0) :
    ((xs.filter f).map w).sum=(xs.map w).sum := by
  induction xs with
  | nil => rfl
  | cons c xs ih => cases h : f c <;> simp [h,hz,ih]
lemma extra_plus_hits (xs : List Cell) (s : Bool) :
    (xs.map (extraWeight s)).sum+xs.countP (fun c => c.get s != 0)=(xs.map (fun c => bits (c.get s))).sum := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    have h := mask_zero_bits (c.get s)
    by_cases hc : c.get s=0 <;> simp [List.countP_cons,extraWeight,hc] at * <;> omega
end H127Edge
namespace H127
open H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {reg : Bool} {R : EdgeRoot G reg} (X : EdgeName R)
noncomputable def hitters (s : Bool) := (bodySet R).filter fun x => maskAt X s x≠0

lemma EdgeName.hits_count (s : Bool) :
    (graphCells X).countP (fun c => c.get s != 0)=(hitters X s).card := by
  unfold graphCells hitters
  rw [List.countP_map,count_finlist]
  simp [Function.comp_def,side_get]

lemma EdgeName.repeat_eq (s : Bool) : excess (graphFrame X) s=repeatsAt G (R.pt s) := by
  have hB := congrArg Finset.card (X.second_set s)
  have hj : Disjoint (sideSet G R.pt (!s)) (hitters X s) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have hh := (mem_filter.mp (mem_filter.mp hy).1).2
    cases s; exact hh.2.2.2 hx; exact hh.2.2.1 hx
  change _=(_∪hitters X s).card at hB
  rw [card_union_of_disjoint hj] at hB
  have hA := R.cross_first s
  have h := extra_plus_hits (graphCells X) s
  rw [X.hits_count] at h
  have he := X.cell_slots s
  change (graphCore X).length+(((graphCells X).filter Cell.marked).map (extraWeight s)).sum=_
  rw [filter_sum_zero _ _ _ (fun c => unmarked_extra c s)]
  unfold repeatsAt
  omega

lemma EdgeName.body_inc (s : Bool) (i : {a // a∈tips reg s}) :
    (graphCells X).countP (fun c => bit (c.get s) i.val)=(nb G (bodySet R) (limb X s i)).card := by
  unfold graphCells
  rw [List.countP_map,count_finlist]
  apply congrArg Finset.card
  ext x
  simp only [Function.comp_apply,mem_filter,side_get,maskAt_mem,nb,H35c.mem_nbr]
  constructor
  · rintro ⟨h,_,he⟩; exact ⟨h,he⟩
  · rintro ⟨h,he⟩; exact ⟨h,i.property,he⟩

lemma EdgeName.pair_inc {x y : V} (hx : x∈sideSet G R.pt false) (hy : y∈sideSet G R.pt true)
    (s : Bool) (i : {a // a∈tips reg s}) :
    bit ((pairColor X (x,y)).get s) i.val=true ↔ (if s then y else x)=limb X s i := by
  rw [X.cross_pair hx hy]
  cases s <;> simp only [Cell.get,Bool.false_eq_true,ite_false,ite_true,bit_single,beq_iff_eq]
  · constructor
    · intro he; exact congrArg Subtype.val ((X.num false).apply_eq_iff_eq_symm_apply.mp (Subtype.ext he.symm))
    · intro he; exact (congrArg Subtype.val ((X.num false).apply_eq_iff_eq_symm_apply.mpr (Subtype.ext he))).symm
  · constructor
    · intro he; exact congrArg Subtype.val ((X.num true).apply_eq_iff_eq_symm_apply.mp (Subtype.ext he.symm))
    · intro he; exact (congrArg Subtype.val ((X.num true).apply_eq_iff_eq_symm_apply.mpr (Subtype.ext he))).symm

lemma EdgeName.core_inc (s : Bool) (i : {a // a∈tips reg s}) :
    (graphCore X).countP (fun c => bit (c.get s) i.val)=(nb G (sideSet G R.pt (!s)) (limb X s i)).card := by
  unfold graphCore
  rw [List.countP_map,count_finlist]
  let co := fun (t : V×V) => if s then t.1 else t.2
  apply card_bij (fun t _ => co t)
  · rintro ⟨x,y⟩ h
    obtain ⟨hm,hbit⟩ := mem_filter.mp h
    obtain ⟨hxy,he⟩ := mem_filter.mp hm
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have eq := (X.pair_inc hx hy s i).mp hbit
    cases s
    · exact (H35c.mem_nbr G).mpr ⟨hy,eq ▸ he⟩
    · exact (H35c.mem_nbr G).mpr ⟨hx,eq ▸ he.symm⟩
  · rintro ⟨a,b⟩ hab ⟨x,y⟩ hxy h
    obtain ⟨hm,ha⟩ := mem_filter.mp hab; obtain ⟨hm',hx⟩ := mem_filter.mp hxy
    have ht := mem_product.mp (mem_filter.mp hm).1
    have ht' := mem_product.mp (mem_filter.mp hm').1
    have h1 := (X.pair_inc ht.1 ht.2 s i).mp ha
    have h2 := (X.pair_inc ht'.1 ht'.2 s i).mp hx
    cases s <;> simp_all [co]
  · intro y hy
    obtain ⟨hy,had⟩ := (H35c.mem_nbr G).mp hy
    cases s
    · have hx := limb_mem X false i
      exact ⟨(limb X false i,y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,had⟩,
        (X.pair_inc hx hy false i).mpr rfl⟩,rfl⟩
    · have hx := limb_mem X true i
      exact ⟨(y,limb X true i),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,had.symm⟩,
        (X.pair_inc hy hx true i).mpr rfl⟩,rfl⟩

lemma EdgeName.tip_slots (s : Bool) (i : {a // a∈tips reg s}) :
    (graphCore X).countP (fun c => bit (c.get s) i.val)+(graphCells X).countP (fun c => bit (c.get s) i.val)=4 := by
  rw [X.core_inc,X.body_inc]
  exact EdgeRoot.spoke_slots (limb_mem X s i)

lemma two_arcs {S T B : Finset V} (hS : S⊆B) (hT : T⊆B) (hdis : Disjoint S T) :
    2*arcs G S T ≤ arcs G B B := by
  have hsch := sum_le_sum_of_subset (f:=fun x => (nb G B x).card) (union_subset hS hT)
  rw [sum_union hdis] at hsch
  have sub (A D : Finset V) (hd : D⊆B) : arcs G A D≤arcs G A B := by
    apply sum_le_sum
    intro x _
    exact card_le_card fun _ h => (H35c.mem_nbr G).mpr ⟨hd ((H35c.mem_nbr G).mp h).1,((H35c.mem_nbr G).mp h).2⟩
  have h1 := sub S T hT; have h2 := sub T S hS
  rw [arcs_flip T S] at h2
  change arcs G S B+arcs G T B≤arcs G B B at hsch
  omega

lemma EdgeName.share_bound (s : Bool) : 2*forcedInner (graphFrame X) s≤arcs G (B G (R.pt s)) (B G (R.pt s)) := by
  let T := hitters X s
  let D := sideSet G R.pt (!s)
  have hS : T⊆B G (R.pt s) := fun x hx => (X.mask_second s (mem_filter.mp (mem_filter.mp hx).1).2).mp (mem_filter.mp hx).2
  have hD : D⊆B G (R.pt s) := by rw [X.second_set]; exact subset_union_left
  have hdis : Disjoint T D := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have ho := (mem_filter.mp (mem_filter.mp hx).1).2
    cases s; exact ho.2.2.2 hy; exact ho.2.2.1 hy
  apply le_trans _ (two_arcs (G:=G) hS hD hdis)
  apply Nat.mul_le_mul_left
  change ((((graphCells X).filter Cell.marked).map (shareWeight s)).sum)≤_
  rw [filter_sum_zero _ _ _ (fun c => unmarked_share c s)]
  unfold graphCells
  rw [List.map_map,list_fin_sum]
  change _≤∑ x∈(bodySet R).filter (fun x => maskAt X s x≠0), (nb G D x).card
  rw [sum_filter]
  apply sum_le_sum
  intro x hx
  simp only [Function.comp_apply,shareWeight]
  by_cases hh : (sideCell X x).shared=true
  · have nz : maskAt X s x≠0 := by cases s <;> simp_all [Cell.shared,sideCell]
    rw [if_pos hh,if_pos nz,side_get,X.mask_card]
  · simp [hh]

end H127
