import H127BLists
import H127Small

open Finset SimpleGraph
open private H35c.active_mem from H35_131c
namespace H127
open H127Twin H127SAT H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {R : Roots G} (X : Arms R)

lemma pop_neutral {α : Type*} [Fintype α] (f : α → Color) (q : Color → Bool)
    (hq : ∀ c, q (neutral c)=q c) : pop (neutral ∘ f) q=pop f q := by simp [pop,Function.comp_def,hq]

lemma Arms.neutralPop (hf : Admissible G) (hn : (live G).card=52) :
    ∀ t, qty (color (make X.k X.r 0)) t=qty (neutral ∘ real X) t := by
  let k : Fin 5 := ⟨X.k,by have := X.bound; omega⟩
  let r : Fin 5 := ⟨X.r,by have := X.bound; omega⟩
  obtain ⟨⟨hs,hroot,hsp,hc,hstar⟩,hl⟩ := checked k r X.bound (X.noDoubleAtZero hf) 0
  dsimp only [k,r,Fin.val_zero] at hs hroot hsp hc hstar hl
  apply census_eq _ _ X.k
  · intro s
    simp only [qty]; rw [pop_neutral _ (· == Color.root s) (by intro c; cases c <;> rfl),color_pop,hroot,← qty,root_qty]
  · intro s i
    simp only [qty]; rw [pop_neutral _ (· == Color.spoke s i) (by intro c; cases c <;> rfl),color_pop,hsp,← qty,spoke_qty]
  · intro i j
    rw [pop_neutral _ _ (by intro c; cases c <;> rfl),color_pop,hc,shared_pop X hf]
  · intro s i
    rw [pop_neutral _ _ (by intro c; cases c <;> rfl),color_pop,hstar,star_pop X]
  · simp [pop,Chart.shape,hs,hn]
  · intro a b
    rw [qty,color_pop,hl]
    simp only [Fin.val_zero,ite_self]
    apply Eq.symm
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hh := beq_iff_eq.mp (mem_filter.mp hx).2
    change neutral (real X x) = .rest a b true at hh
    cases hx : real X x <;> simp [hx,neutral] at hh

lemma count_finlist {α : Type*} [DecidableEq α] (S : Finset α) (p : α → Bool) :
    S.toList.countP p=(S.filter (fun x => p x=true)).card := by
  simpa using (S.nodup_toList.card_eq_countP (P:=fun x => p x=true)).symm

lemma Arms.b_extra (hf : Admissible G) (hd : ∀ x, G.degree x≤5)
    (hm : G.edgeFinset.card=127) (hn : (live G).card=52) :
    ∃ h : Extra, ∀ a b, h.targets.count (a,b)=qty (real X) (.rest a b true) := by
  classical
  let E := ((low G).erase (R.point false)).erase (R.point true)
  have hh := sizeCases G hf hd (by omega) (by omega)
  have hn6 : (low G).card=6 := by omega
  have rootmem (s : Bool) : R.point s∈low G := mem_filter.mpr
    ⟨(H35c.active_mem G).mpr (by rw [(R.clean s).deg]; decide),(R.clean s).deg⟩
  have r2 : R.point true∈(low G).erase (R.point false) := mem_erase.mpr ⟨R.distinct.symm,rootmem true⟩
  have hE : E.card=4 := by simp [E,card_erase_of_mem,r2,rootmem,hn6]
  let cell := fun x => (par X false x,par X true x)
  let L := E.toList.map cell
  have hlen : L.length=4 := by simpa [L] using hE
  have side (s : Bool) : E.toList.countP (fun x => (par X s x).isSome)≤1 := by
    rw [count_finlist]
    have hsub : E.filter (fun x => (par X s x).isSome=true) ⊆ (B G (R.point s)).filter (fun x => G.degree x=4) := by
      intro x hx
      obtain ⟨he,hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(X.par_some s x).mp hb,(mem_filter.mp (mem_erase.mp (mem_erase.mp he).2).2).2⟩
    have H := lowCount G hd (minDegree127 G hf hd hm.ge) (B G (R.point s)) (second_live G _)
    exact (card_le_card hsub).trans (H ▸ (noInner127128 G hf hd hm.ge (by omega) hn (R.clean s).deg).2)
  have hcnt := pick_ok L hlen (by simpa [L,cell,List.countP_map,Function.comp_def] using side false)
    (by simpa [L,cell,List.countP_map,Function.comp_def] using side true)
  refine ⟨pick L,fun a b => (hcnt (a,b)).trans ?_⟩
  let S := E.filter (fun x => (cell x == (a,b))=true)
  have hS : S ⊆ live G := fun x hx => (mem_filter.mp (mem_erase.mp (mem_erase.mp (mem_filter.mp hx).1).2).2).1
  rw [qty,X.pop_real _ S hS ?_]
  · change (E.toList.map cell).count (a,b)=_
    rw [List.count_eq_countP,List.countP_map,count_finlist]; rfl
  · intro x hx
    simp only [beq_iff_eq,X.shade_rest,decide_eq_true_eq,S,E,mem_filter,mem_erase,low,cell,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1,h2,_,_⟩,ha,hb,h4⟩
      exact ⟨⟨h2,h1,hx,h4⟩,ha,hb⟩
    · rintro ⟨⟨ht,hf,_,h4⟩,ha,hb⟩
      have hah (s : Bool) : x ∉ A G (R.point s) := fun h => by have := ((R.clean s).children x h).2.1; omega
      exact ⟨⟨hf,ht,hah false,hah true⟩,ha,hb,h4⟩

lemma Arms.b_pop (hf : Admissible G) (hd : ∀ x, G.degree x≤5)
    (hm : G.edgeFinset.card=127) (hn : (live G).card=52) :
    ∃ h : Extra, ∀ t, qty (color (makeB X.k X.r h)) t=qty (real X) t := by
  obtain ⟨h,hl⟩ := X.b_extra hf hd hm hn
  let k : Fin 5 := ⟨X.k,by have := X.bound; omega⟩
  let r : Fin 5 := ⟨X.r,by have := X.bound; omega⟩
  obtain ⟨hs,hz⟩ := checked k r X.bound (X.noDoubleAtZero hf) 0
  dsimp only [k,r,Fin.val_zero] at hs hz
  refine ⟨h,X.populations hf hn (recolor_stats hs h) ?_⟩
  intro a b
  have zero (c d) : Color.rest c d true ∉ (make X.k X.r 0).colors.toList := by
    apply List.count_eq_zero.mp
    rw [List.count_eq_countP,hz]; simp
  have cap : qty (real X) (.rest a b true)≤qty (neutral ∘ real X) (.rest a b false) := by
    apply card_le_card
    intro x hx
    have he := beq_iff_eq.mp (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,beq_iff_eq.mpr (by change neutral (real X x)=_; rw [he]; rfl)⟩
  rw [← X.neutralPop hf hn] at cap
  simp only [qty,color_pop,←List.count_eq_countP] at cap
  rw [qty,color_pop]
  change ((recolor h.targets (make X.k X.r 0).colors.toList).toArray.toList).countP _ = _
  rw [List.toList_toArray,← List.count_eq_countP,low_placed _ zero,hl]
  exact min_eq_left cap

theorem to_twin_127B (hf : Admissible G) (hd : ∀ x, G.degree x≤5)
    (hm : G.edgeFinset.card=127) (hn : (live G).card=52) :
    ∃ i : Fin BSize, ∃ σ, Satisfies (bcnf i) σ := by
  obtain ⟨R⟩ := chooseRoots G hf hd hm.ge (by omega) hn
  obtain ⟨X⟩ := R.order_arms
  obtain ⟨h,hpop⟩ := X.b_pop hf hd hm hn
  let p := makeB X.k X.r h
  have h6 : p.colors.toList.countP Color.low=6 := by
    have hx := X.pop_real Color.low (low G) (filter_subset _ _) (by intro x hx; simp [low,hx,X.low_shade])
    have hh := sizeCases G hf hd hm.ge (by omega)
    have ht : pop (color p) Color.low=pop (real X) Color.low := by rw [pop_fibers,pop_fibers]; simp [p,hpop]
    rw [color_pop,hx] at ht; omega
  have hk := X.bound
  have hmem : (X.k,X.r,h)∈bcodes := List.mem_flatMap.mpr ⟨X.k,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨X.r,List.mem_range.mpr (by omega),List.mem_filterMap.mpr ⟨h,extra_mem h,
      by simp [← show p=makeB X.k X.r h from rfl,h6]⟩⟩⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
  obtain ⟨e,he,hmax⟩ := X.optimal hpop
  refine ⟨i,?_⟩
  unfold bcnf bchart; rw [hi]
  exact H127Twin.model (X.realizes e he hmax rfl hf hd hm.ge (by omega) hn (by simp [makeB]) (by simp [makeB]))

end H127
#print axioms H127.to_twin_127B
