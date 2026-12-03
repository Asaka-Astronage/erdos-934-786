import H127EdgeNames
open Finset SimpleGraph
open scoped BigOperators
open private H35c.active_mem H35c.adj_active H35c.mem_nbr H35c.nbr H35c.cross H35c.cross_swap H35c.second_card_le_cross from H35_131c
namespace H127
open H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {reg : Bool} {R : EdgeRoot G reg} (X : EdgeName R)

lemma EdgeRoot.body_live (R : EdgeRoot G reg) : bodySet R⊆live G := filter_subset _ _
lemma EdgeRoot.body_not_first (R : EdgeRoot G reg) {x : V} (hx : corner R x) (s : Bool) :
    x∉A G (R.pt s) := by
  intro h
  cases s
  · exact hx.2.2.1 (mem_erase.mpr ⟨hx.2.1,h⟩)
  · exact hx.2.2.2 (mem_erase.mpr ⟨hx.1,h⟩)
lemma EdgeRoot.half_high (R : EdgeRoot G reg) {s : Bool} {x : V} (hx : x∈sideSet G R.pt s) : G.degree x=5 :=
  R.high x (R.half_live s hx) (.inr fun h => R.root_nohalf false s (h ▸ hx))
lemma EdgeRoot.split_A (R : EdgeRoot G reg) (s : Bool) :
    A G (R.pt s)=insert (R.pt (!s)) (sideSet G R.pt s) :=
  (insert_erase ((mem_A G).mpr (R.adj s))).symm

lemma EdgeName.mask_card (s : Bool) (x : V) : bits (maskAt X s x)=(nb G (sideSet G R.pt s) x).card := by
  rw [bits,List.countP_eq_length_filter,←List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  have prop {i : Branch} (hi : bit (maskAt X s x) i=true) : i∈tips reg s := ((maskAt_mem X s x i).mp hi).choose
  apply card_bij (fun i hi => limb X s ⟨i,prop (List.mem_filter.mp (List.mem_toFinset.mp hi)).2⟩)
  · intro i hi
    have hbit := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    obtain ⟨hit,had⟩ := (maskAt_mem X s x i).mp hbit
    exact (H35c.mem_nbr G).mpr ⟨limb_mem X s _,had.symm⟩
  · intro a ha b hb he
    exact congrArg Subtype.val ((X.num s).symm.injective (Subtype.ext he))
  · intro y hy
    obtain ⟨hy,had⟩ := (H35c.mem_nbr G).mp hy
    let v := X.num s ⟨y,hy⟩
    have hv : limb X s v=y := congrArg Subtype.val ((X.num s).symm_apply_apply ⟨y,hy⟩)
    have hh := (maskAt_mem X s x v.val).mpr ⟨v.property,hv.symm ▸ had.symm⟩
    exact ⟨v.val,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _,hh⟩),hv⟩

lemma EdgeName.mask_second (s : Bool) {x : V} (hx : corner R x) :
    maskAt X s x≠0 ↔ x∈B G (R.pt s) := by
  rw [some_bit]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨hit,had⟩ := (maskAt_mem X s x i).mp hi
    have hne : R.pt s≠x := by cases s; exact hx.1.symm; exact hx.2.1.symm
    exact (mem_B G).mpr ⟨hne,
      fun ha => R.body_not_first hx s ((mem_A G).mpr ha),
      ⟨limb X s ⟨i,hit⟩,(H35c.mem_nbr G).mpr ⟨(mem_erase.mp (limb_mem X s _)).2,had.symm⟩⟩⟩
  · intro hb
    obtain ⟨z,hz⟩ := (mem_B G).mp hb |>.2.2
    obtain ⟨hz,had⟩ := (H35c.mem_nbr G).mp hz
    have hne : z≠R.pt (!s) := fun he => R.body_not_first hx (!s) ((mem_A G).mpr (he ▸ had.symm))
    let v := X.num s ⟨z,mem_erase.mpr ⟨hne,hz⟩⟩
    have hv : limb X s v=z := congrArg Subtype.val ((X.num s).symm_apply_apply _)
    exact ⟨v.val,(maskAt_mem X s x _).mpr ⟨v.property,hv.symm ▸ had.symm⟩⟩

lemma EdgeName.second_set (s : Bool) : B G (R.pt s)=sideSet G R.pt (!s) ∪ (bodySet R).filter (fun x => maskAt X s x≠0) := by
  ext x
  constructor
  · intro hb
    by_cases ha : x∈sideSet G R.pt (!s)
    · exact mem_union_left _ ha
    apply mem_union_right
    have ht := (mem_B G).mp hb
    have opposite : x≠R.pt (!s) := fun he => ht.2.1 (he ▸ R.adj s)
    have hnot : x∉sideSet G R.pt s := fun hh => ht.2.1 ((mem_A G).mp (mem_erase.mp hh).2)
    have ho : corner R x := by cases s <;> simp_all [corner,ne_comm]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨second_live G _ hb,ho⟩,(X.mask_second s ho).mpr hb⟩
  · intro h
    rcases mem_union.mp h with h|h
    · have ne : x≠R.pt s := by simpa using (mem_erase.mp h).1
      have he := (mem_A G).mp (mem_erase.mp h).2
      refine (mem_B G).mpr ⟨ne.symm,fun ha => R.half_disjoint h (by simpa using (mem_A G).mpr ha),?_⟩
      exact ⟨R.pt (!s),(H35c.mem_nbr G).mpr ⟨(mem_A G).mpr (R.adj s),he.symm⟩⟩
    · exact (X.mask_second s (mem_filter.mp (mem_filter.mp h).1).2).mp (mem_filter.mp h).2

lemma EdgeRoot.spoke_slots {s : Bool} {a : V} (ha : a∈sideSet G R.pt s) :
    (nb G (sideSet G R.pt (!s)) a).card+(nb G (bodySet R) a).card=4 := by
  have hne : R.pt s∉nb G (sideSet G R.pt (!s)) a ∪ nb G (bodySet R) a := by
    simp only [mem_union,nb,H35c.mem_nbr,bodySet,mem_filter]
    have ho : ¬corner R (R.pt s) := by cases s <;> simp [corner]
    have := R.root_nohalf s (!s)
    tauto
  have hd : Disjoint (nb G (sideSet G R.pt (!s)) a) (nb G (bodySet R) a) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have h := (mem_filter.mp ((H35c.mem_nbr G).mp hy).1).2
    have h' := ((H35c.mem_nbr G).mp hx).1
    cases s; exact h.2.2.2 h'; exact h.2.2.1 h'
  have hh : G.neighborFinset a=insert (R.pt s) (nb G (sideSet G R.pt (!s)) a ∪ nb G (bodySet R) a) := by
    ext x
    simp only [mem_neighborFinset,mem_insert,mem_union,nb,H35c.mem_nbr]
    constructor
    · intro he
      by_cases hs : x=R.pt s
      · exact .inl hs
      by_cases h : x∈sideSet G R.pt (!s)
      · exact .inr (.inl ⟨h,he⟩)
      have ht : x≠R.pt (!s) := fun eq => R.half_disjoint ha ((mem_A G).mpr (eq ▸ he.symm))
      have hna : x∉sideSet G R.pt s := fun hx => neighbors_indep G (R.ind s) (mem_erase.mp ha).2 (mem_erase.mp hx).2 he
      have ho : corner R x := by cases s <;> simp_all [corner]
      exact .inr (.inr ⟨mem_filter.mpr ⟨H35c.adj_active G he.symm,ho⟩,he⟩)
    · rintro (rfl|⟨_,he⟩|⟨_,he⟩)
      · exact ((mem_A G).mp (mem_erase.mp ha).2).symm
      · exact he
      · exact he
  have hc := congrArg Finset.card hh
  rw [G.card_neighborFinset_eq_degree,R.half_high ha,card_insert_of_notMem hne,card_union_of_disjoint hd] at hc
  omega

lemma product_count (S T : Finset V) :
    ((S×ˢT).filter (fun p => G.Adj p.1 p.2)).card=arcs G S T := by
  simp only [card_eq_sum_ones,sum_filter,sum_product,arcs,H35c.cross,nb,H35c.nbr]

lemma arcs_flip (S T : Finset V) : arcs G S T=arcs G T S := H35c.cross_swap G S T

lemma EdgeName.core_size (s : Bool) : (graphCore X).length=arcs G (sideSet G R.pt s) (sideSet G R.pt (!s)) := by
  cases s <;> simp [graphCore,edgePairs,product_count]
  exact arcs_flip ..
lemma list_fin_sum {α : Type*} [DecidableEq α] (S : Finset α) (f : α→Nat) : (S.toList.map f).sum=∑ x∈S,f x := by
  rw [←List.sum_toFinset f S.nodup_toList,Finset.toList_toFinset]
lemma EdgeName.cell_slots (s : Bool) :
    ((graphCells X).map (fun c => bits (c.get s))).sum+(graphCore X).length=4*(sideSet G R.pt s).card := by
  unfold graphCells
  rw [List.map_map]
  simp only [Function.comp_def,side_get,X.mask_card,list_fin_sum]
  change arcs G (bodySet R) (sideSet G R.pt s)+_ = _
  rw [arcs_flip (bodySet R) (sideSet G R.pt s),X.core_size s]
  have h := sum_congr (s₁:=sideSet G R.pt s) rfl (fun a ha => EdgeRoot.spoke_slots ha)
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at h
  change arcs G (sideSet G R.pt s) (sideSet G R.pt (!s))+arcs G (sideSet G R.pt s) (bodySet R)=_ at h
  omega

lemma EdgeRoot.cross_first (R : EdgeRoot G reg) (s : Bool) : arcs G (B G (R.pt s)) (A G (R.pt s))=
    4*(sideSet G R.pt s).card+(sideSet G R.pt (!s)).card := by
  rw [arcs_flip (B G (R.pt s)) (A G (R.pt s))]
  change (∑ z∈A G (R.pt s), (nb G (B G (R.pt s)) z).card)=_
  have each {z : V} (hz : z∈A G (R.pt s)) : (nb G (B G (R.pt s)) z).card+1=G.degree z := by
    have h0 : nb G (A G (R.pt s)) z=∅ := eq_empty_iff_forall_notMem.mpr fun w hw =>
      neighbors_indep G (R.ind s) hz ((H35c.mem_nbr G).mp hw).1 ((H35c.mem_nbr G).mp hw).2
    have h := firstBalance G hz; rwa [h0,card_empty,zero_add] at h
  rw [R.split_A s,sum_insert (R.root_nohalf (!s) s)]
  have hn := each ((mem_A G).mpr (R.adj s))
  have hh : G.degree (R.pt (!s))=(sideSet G R.pt (!s)).card+1 := by
    rw [R.halfcard,R.degree]; cases reg <;> cases s <;> decide
  rw [sum_congr rfl (g:=fun _ => 4) (fun z hz => by have := each (mem_erase.mp hz).2; have := R.half_high hz; omega)]
  simp only [sum_const,Nat.nsmul_eq_mul]; omega
end H127
