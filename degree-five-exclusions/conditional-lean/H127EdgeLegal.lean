import H127EdgeMargins
open Finset SimpleGraph
open scoped BigOperators
open private H35c.mem_nbr H35c.nbr from H35_131c
namespace H127
open H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {reg : Bool} {R : EdgeRoot G reg} (X : EdgeName R)

structure EdgeCase (G : SimpleGraph V) [DecidableRel G.Adj] (reg : Bool) : Prop where
  far : Admissible G
  deg : ∀ v,G.degree v≤5
  size : (live G).card=if reg then 52 else 51
  edges : G.edgeFinset.card=if reg then 130 else 127

lemma EdgeCase.triangle (C : EdgeCase G reg) (hr : reg=true) {u x y : V}
    (hux : G.Adj u x) (huy : G.Adj u y) : ¬G.Adj x y := by
  subst reg
  exact noTriangles129 G C.far C.deg (by have := C.edges; simp_all) C.size hux huy

lemma EdgeName.bounds (C : EdgeCase G reg) (s : Bool) :
    let b := excess (graphFrame X) s
    let k := forcedInner (graphFrame X) s
    if reg then 2*b+k≤6 else if s then 20*b+10*k≤43 else 5*b+4*k≤8 := by
  dsimp only
  rw [X.repeat_eq]
  have hk := X.share_bound s
  cases reg
  · have hu := budgets51 G C.far C.deg C.edges C.size (show G.degree (R.pt false)=4 from R.degree false)
    cases s
    · have := hu.1.2; simp only [Bool.false_eq_true,ite_false]; omega
    · have := (hu.2 _ (R.pt_live true) R.joins.ne.symm).2.2 R.joins.symm
      simp only [Bool.true_eq,ite_true,Bool.false_eq_true,ite_false]; omega
  · have hh := (budgets130 G C.far C.deg C.edges C.size (R.pt_live s)).2.2
    simp only [ite_true]; omega

lemma EdgeName.core_len (C : EdgeCase G reg) : (graphCore X).length < if reg then 4 else 2 := by
  have h := X.bounds C false
  change (if reg then 2*((graphCore X).length+_)+_≤6 else if false then _ else 5*((graphCore X).length+_)+_≤8) at h
  cases reg <;> simp_all <;> omega

lemma all_digit (c : Cell) : c∈digits := by simp [digits]
lemma EdgeName.proper_cell (x : V) : proper reg (sideCell X x)=true := by
  cases reg
  · have h : bit (maskAt X false x) 3≠true := fun h => by
      obtain ⟨hi,_⟩ := (maskAt_mem X false x 3).mp h; exact (by decide : (3 : Branch)∉tips false false) hi
    simpa [proper,sideCell] using h
  · simp [proper]

lemma EdgeName.core_legal : Legal (coreProblem reg) (graphCore X) := by
  constructor
  · intro c hc
    obtain ⟨⟨x,y⟩,hs,rfl⟩ := List.mem_map.mp hc
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp (mem_toList.mp hs)).1
    apply List.mem_filter.mpr
    refine ⟨all_digit _,?_⟩
    rw [X.cross_pair hx hy]
    simp only [proper,single_bits,beq_self_eq_true,Bool.and_true,bit_single]
    cases reg
    · have h := (X.num false ⟨x,hx⟩).property
      simp only [Bool.false_or,Bool.not_eq_true',beq_eq_false_iff_ne]
      intro e; exact (by decide : (3 : Branch)∉tips false false) (e ▸ h)
    · simp
  · simp [coreProblem]
  · intro _
    refine List.Nodup.map_on (l:=(edgePairs R).toList) (f:=pairColor X) ?_ (edgePairs R).nodup_toList
    rintro ⟨x,y⟩ h ⟨u,v⟩ h' he
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp (mem_toList.mp h)).1
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp (mem_toList.mp h')).1
    rw [X.cross_pair hx hy,X.cross_pair hu hv] at he
    obtain ⟨hl,hr⟩ := Prod.mk.inj he
    exact Prod.ext (congrArg Subtype.val ((X.num false).injective (Subtype.ext (single_inj hl))))
      (congrArg Subtype.val ((X.num true).injective (Subtype.ext (single_inj hr))))

lemma EdgeName.empty_repeats (hr : reg=true) (h : graphCore X=[]) :
    ∀ x∈live G,repeatsAt G x=0 := by
  apply R.square hr
  rintro ⟨x,hx,y,hy,he⟩
  have ht : (x,y)∈edgePairs R := mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,he⟩
  have hh : pairColor X (x,y)∈graphCore X := List.mem_map.mpr ⟨_,mem_toList.mpr ht,rfl⟩
  simp [h] at hh

lemma EdgeName.common_unique (C : EdgeCase G reg) (hr : reg=true) (h : graphCore X=[])
    {x y : V} (hx : x∈live G) (hne : x≠y) : (common G x y).card≤1 := by
  by_contra! hlt
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(common G x y).card by omega)
  obtain ⟨ha,hya⟩ := (H35c.mem_nbr G).mp ha
  have hxy : ¬G.Adj x y := fun he => C.triangle hr he ((mem_A G).mp ha) hya
  have hB := (mem_B G).mpr ⟨hne,hxy,a,(H35c.mem_nbr G).mpr ⟨ha,hya⟩⟩
  have hc := single_le_sum (f:=fun z => (common G x z).card-1) (fun _ _ => Nat.zero_le _) hB
  rw [repeatSum,X.empty_repeats hr h x hx] at hc
  omega

lemma EdgeName.free_bits (C : EdgeCase G reg) (hr : reg=true) (h : graphCore X=[]) {x : V}
    (hx : x∈bodySet R) (s : Bool) : bits (maskAt X s x)≤1 := by
  rw [X.mask_card]
  apply le_trans _ (X.common_unique C hr h (R.pt_live s) (by
    have ho := (mem_filter.mp hx).2; cases s; exact ho.1.symm; exact ho.2.1.symm))
  exact card_le_card fun y hy => (H35c.mem_nbr G).mpr
    ⟨(mem_erase.mp ((H35c.mem_nbr G).mp hy).1).2,((H35c.mem_nbr G).mp hy).2⟩

lemma intersect_single (i : Branch) (m : Mask) : intersect (single i) m=bit m i := by
  apply Bool.eq_iff_iff.mpr
  simp [intersect,bit_single]

lemma EdgeName.frag_support (C : EdgeCase G reg) {p : Frame} (hreg : p.regular=reg)
    (hp : p.edges.Perm (graphCore X)) {x : V} (hx : x∈bodySet R) (hm : (sideCell X x).marked=true) :
    fragOK p (sideCell X x)=true := by
  have nc : p.regular=true → ∀ c∈p.edges,conflicts c (sideCell X x)=false := by
    intro hr c hc
    obtain ⟨⟨u,v⟩,hm,rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hc)
    obtain ⟨hm,huv⟩ := mem_filter.mp (mem_toList.mp hm)
    obtain ⟨hu,hv⟩ := mem_product.mp hm
    rw [X.cross_pair hu hv]
    simp only [conflicts,intersect_single,sideCell,Bool.and_eq_false_imp]
    intro h1; apply Bool.eq_false_iff.mpr; intro h2
    obtain ⟨_,hux⟩ := (maskAt_mem X false x _).mp h1
    obtain ⟨_,hvx⟩ := (maskAt_mem X true x _).mp h2
    change G.Adj (((X.num false).symm ((X.num false) ⟨u,hu⟩)).val) x at hux
    change G.Adj (((X.num true).symm ((X.num true) ⟨v,hv⟩)).val) x at hvx
    simp only [Equiv.symm_apply_apply] at hux hvx
    exact C.triangle (hreg ▸ hr) huv hux hvx
  have hf : p.free=true → bits (sideCell X x).1=1 ∧ bits (sideCell X x).2=1 := by
    simp only [Frame.free,Bool.and_eq_true,List.isEmpty_iff] 
    rintro ⟨hr,he⟩
    have he' : graphCore X=[] := (List.Perm.nil_eq (he ▸ hp)).symm
    have h0 := X.free_bits C (hreg ▸ hr) he' hx false
    have h1 := X.free_bits C (hreg ▸ hr) he' hx true
    change decide (2≤bits (maskAt X false x)+bits (maskAt X true x))=true at hm
    simp only [decide_eq_true_eq] at hm; change bits (maskAt X false x)=1 ∧ bits (maskAt X true x)=1; exact ⟨by omega,by omega⟩
  have hproper := X.proper_cell x
  unfold fragOK
  simp only [hreg,hm,hproper,Bool.true_and,Bool.and_eq_true,Bool.not_eq_true',Bool.and_eq_false_imp,
    List.any_eq_false,Bool.or_eq_true_iff,beq_iff_eq]
  constructor
  · exact fun h c hc => Bool.eq_false_iff.mp (nc (hreg.trans h) c hc)
  · cases he : p.free
    · simp
    · exact .inr (hf he)

end H127
