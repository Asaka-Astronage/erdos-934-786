import H35SquareEdges
namespace H35SquareGraph.Root
open H35 H35Chart H35Enum H35Sq H35Label Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (R : Root G u)
def posNbr (x : V) := (nbr G (outer G u) x).filter (fun y => orient x y∈positiveEdges G u)
def hits (t : Nat) (ok : Nat → Bool) (e : Nat) := (e/24==t && ok (e%24)) || (e%24==t && ok (e/24))

theorem pos_sum (H : Hyp G u) (t : Nat) (ok : Nat → Bool) :
    R.edgeList.countP (hits t ok)=∑ x∈R.fiber t,((posNbr (G:=G) (u:=u) x).filter (fun y => ok (R.tag y))).card := by
  let U := outer G u
  let P := positiveEdges G u
  let f := fun x y => (decide (R.tag x=t ∧ ok (R.tag y)=true ∧ orient x y∈P)).toNat
  have hsum : (∑ x∈R.fiber t,((posNbr (G:=G) (u:=u) x).filter (fun y => ok (R.tag y))).card)=∑ x∈U,∑ y∈nbr G U x,f x y := by
    unfold fiber; rw [sum_filter]; apply sum_congr rfl
    intro x hx
    by_cases h : R.tag x=t
    · simp only [h,ite_true,f,true_and,decided_nat,← card_filter]
      congr 1; ext y; simp [posNbr,P,U,and_comm,and_left_comm,and_assoc]
    · simp [h,f]
  rw [hsum,← edgesIn_both]
  have h0 (e : V×V) (he : e∈edgesIn G U) (hn : e∉P) : f e.1 e.2+f e.2 e.1=0 := by
    have hh := ((mem_edgesIn G).mp he).2.2.2
    simp [f,orient,hh,not_lt_of_ge hh.le,hn]
  rw [← sum_subset (show P ⊆ edgesIn G U from filter_subset _ _) h0]
  rw [R.edge_perm.countP_eq,List.countP_map,countP_fin,card_filter]
  apply sum_congr rfl
  intro e he
  obtain ⟨hx,hy,ha,ho⟩ := (mem_edgesIn G).mp (mem_filter.mp he).1
  have hne := R.diff_tags H hx hy ha
  have hxy : orient e.1 e.2∈P := by simpa [orient,ho] using he
  have hyx : orient e.2 e.1∈P := H35FreeGraph.orient_swap e.2 e.1 ▸ hxy
  have hl := R.bound H hx; have hr := R.bound H hy
  have hmin : R.code e/24=min (R.tag e.1) (R.tag e.2) := by unfold code edgeCode; omega
  have hmax : R.code e%24=max (R.tag e.1) (R.tag e.2) := by unfold code edgeCode; omega
  simp only [hits,Function.comp_apply,f,hmin,hmax,hxy,hyx,and_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  rcases le_total (R.tag e.1) (R.tag e.2) with hh|hh <;>
    simp only [min_eq_left hh,max_eq_right hh,min_eq_right hh,max_eq_left hh] <;>
    by_cases ha : R.tag e.1=t <;> by_cases hb : R.tag e.2=t <;> simp_all <;>
    split <;> simp_all

theorem degree_sum (H : Hyp G u) (t : Nat) :
    H35Sq.degree R.edgeList t=∑ x∈R.fiber t,(posNbr (G:=G) (u:=u) x).card := by
  have he : hits t (fun _ => true)=(fun e => e/24==t || e%24==t) := by funext e; simp [hits]
  simpa [he,H35Sq.degree] using R.pos_sum H t (fun _ => true)

theorem degree_le (H : Hyp G u) (t : Nat) :
    H35Sq.degree R.edgeList t≤R.count t*(5-pa (description R.base t)) := by
  rw [R.degree_sum H]
  calc
    _ ≤ ∑ _x∈R.fiber t,(5-pa (description R.base t)) := by
      apply sum_le_sum; intro x hx
      obtain ⟨hu,ht⟩ := mem_filter.mp hx
      have hh : (posNbr (G:=G) (u:=u) x).card≤b G u x := card_le_card (filter_subset _ _)
      have hb := ab_eq G H.near H.max_degree H.edges hu
      rw [← ht,R.a_at H hu]; omega
    _ = _ := by simp [count]

theorem single_count (H : Hyp G u) {f : Nat} (hf : 20≤f) (hmem : f∈vertices R.base) : R.count f=1 := by
  by_cases h : f<23
  · rw [count,show f=20+(f-20) by omega,R.sp_fiber H _ (by omega),card_singleton]
  · have hh := List.mem_range.mp hmem
    change f<(if R.base.ab=0 then 23 else 24) at hh
    split at hh
    · omega
    · next ha => have he : f=23 := by omega
                 rw [he,R.ab_count H,bne_iff_ne.mpr ha]; rfl

theorem forced_degree (H : Hyp G u) {f : Nat} (hf : forced R.base=some f) :
    H35Sq.degree R.edgeList f=5-pa (description R.base f) ∧
    R.edgeList.countP (hits f H35Sq.special)≤1 := by
  have law := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp laws_checked _ (R.base_mem H))).2
  rw [hf] at law
  obtain ⟨hl,hm⟩ := Bool.and_eq_true_iff.mp law
  have hc := R.single_count H (of_decide_eq_true hl) (List.contains_iff_mem.mp hm)
  obtain ⟨x,hx⟩ := card_eq_one.mp hc
  obtain ⟨hu,ht⟩ := mem_filter.mp (hx ▸ mem_singleton_self x : x∈R.fiber f)
  have he : posNbr (G:=G) (u:=u) x=nbr G (outer G u) x := by
    apply filter_eq_self.mpr
    intro y hy; obtain ⟨hy,ha⟩ := (mem_nbr G).mp hy
    by_contra hn
    have haveZ := R.available H hu hy ha
    exact (haveZ.2.2 (haveZ.2.1 hn)).2.1 (ht ▸ hf)
  constructor
  · rw [R.degree_sum H,hx,sum_singleton,he,← ht,R.a_at H hu]
    change b G u x=_
    have := ab_eq G H.near H.max_degree H.edges hu; omega
  · rw [R.pos_sum H,hx,sum_singleton,he]
    apply le_trans (card_le_card (t:=nbr G R.X x) ?_) ((square_budget G H.near H.max_degree H.edges R.square).one_neighbor x hu)
    intro y hy
    obtain ⟨hy,hs⟩ := mem_filter.mp hy
    obtain ⟨hU,ha⟩ := (mem_nbr G).mp hy
    exact (mem_nbr G).mpr ⟨(R.tag_info H hU).2.2.mp hs,ha⟩
end
end H35SquareGraph.Root
