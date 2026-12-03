import H127Quiet

open Finset SimpleGraph
open scoped BigOperators
open private H35c.active_mem H35c.adj_active H35c.count_active H35c.mem_nbr H35c.nbr H35c.cross
  H35c.cover_card H35c.directions_cover H35c.outer_degree H35c.directions H35c.firstLayer from H35_131c
namespace H127
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

structure Totals (u : V) : Prop where
  fst : (A G u).card=4
  snd : (B G u).card=16
  last : (U G u).card=31
  firstDef : deficitOn G (A G u)=0
  parentSlots : arcs G (U G u) (B G u) + arcs G (B G u) (B G u) + deficitOn G (B G u)=64
  budget : arcs G (B G u) (B G u)+deficitOn G (B G u) ≤ 2

lemma cleanTotals (hf : Admissible G) (hd : ∀ x, G.degree x≤5) (hm : 127≤G.edgeFinset.card)
    (hn : (live G).card=52) {u : V} (hu : G.degree u=4) : Totals G u := by
  have R := clean52 G hf hd hm hn hu
  have hA : (A G u).card=4 := hu
  have hC : arcs G (B G u) (A G u)=16 := by
    change (∑ x ∈ B G u, _) = _
    rw [sum_congr rfl (fun x hx => R.parent x hx)]
    simp [R.secondCard]
  have he := secondDegreeSums G hd u
  have hh := fourBudget G hf hd hm hu
  dsimp only at hh
  have hS := firstSlots G hd u
  have hB := R.secondCard
  have hN := H35c.count_active G ((H35c.active_mem G).mpr (by omega : 0<G.degree u))
  change (live G).card=1+(A G u).card+(B G u).card+(U G u).card at hN
  exact ⟨hA,hB,by omega,by omega,by omega,by omega⟩

lemma internalZeroOrTwo (S : Finset V) : arcs G S S=0 ∨ 2 ≤ arcs G S S := by
  by_cases h : arcs G S S=0
  · exact .inl h
  right
  obtain ⟨x,hx,hp⟩ := Finset.sum_pos_iff.mp (show 0 < ∑ x ∈ S, (nb G S x).card by
    change 0<arcs G S S; omega)
  obtain ⟨y,hy⟩ := card_pos.mp hp
  obtain ⟨hy,he⟩ := (H35c.mem_nbr G).mp hy
  have hq : 0 < (nb G S y).card := card_pos.mpr ⟨x,(H35c.mem_nbr G).mpr ⟨hx,he.symm⟩⟩
  exact (by omega : 2 ≤ (nb G S x).card+(nb G S y).card).trans (twinSum (fun y => (nb G S y).card) hx hy he.ne)

lemma lowNeighbors (hf : Admissible G) (hd : ∀ x, G.degree x≤5) (hm : 127≤G.edgeFinset.card)
    (hn : (live G).card=52) (z : V) : (nb G (low G) z).card ≤ if 128≤G.edgeFinset.card then 1 else 2 := by
  by_cases hm' : 128≤G.edgeFinset.card
  · rw [if_pos hm']
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hzx⟩ := (H35c.mem_nbr G).mp hx
    obtain ⟨hy,hzy⟩ := (H35c.mem_nbr G).mp hy
    by_contra he
    exact noCommonLow G hf hd hm' hn (mem_filter.mp hx).2 (mem_filter.mp hy).2 he hzx.symm hzy.symm
  rw [if_neg hm']
  by_cases h : (nb G (low G) z).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨hx,hzx⟩ := (H35c.mem_nbr G).mp hx
    have hx4 := (mem_filter.mp hx).2
    have hz5 := ((clean52 G hf hd hm hn hx4).children z ((mem_A G).mpr hzx.symm)).2.1
    have hA : (A G z).card=5 := hz5
    have hdS := firstSlots G hd z
    have hb := fiveBudget G hf hd hm hz5
    dsimp only at hb
    have hAU := deficitAU G z
    have hD := handshake G hd
    have he := lowCount G hd (minDegree127 G hf hd hm) (A G z)
      (fun w hw => H35c.adj_active G ((mem_A G).mp hw).symm)
    have eq : nb G (low G) z = (A G z).filter (fun w => G.degree w=4) := by
      ext w
      simp only [nb,H35c.mem_nbr,low,mem_filter,mem_A]
      constructor
      · rintro ⟨⟨_,h⟩,ha⟩; exact ⟨ha,h⟩
      · rintro ⟨ha,h⟩; exact ⟨⟨H35c.adj_active G ha.symm,h⟩,ha⟩
    rw [eq,← he]
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- Any outer low point in the tight parent budget needs a second-layer edge incident to one of its parents. -/
lemma lowOutsideBound (hf : Admissible G) (hd : ∀ x, G.degree x≤5) (hm : 127≤G.edgeFinset.card)
    (hn : (live G).card=52) {u : V} (R : CleanRoot G u)
    (ht : arcs G (U G u) (B G u) = 2*(U G u).card) :
    ((U G u).filter (fun x => G.degree x=4)).card ≤
      arcs G (B G u) (B G u) * (if 128≤G.edgeFinset.card then 1 else 2) := by
  let S := (B G u).filter (fun z => 0<(nb G (B G u) z).card)
  let T := (U G u).filter (fun x => G.degree x=4)
  have h2 := two_at_tight G hf hd (minDegree127 G hf hd hm) R ht
  have sub : T ⊆ S.biUnion (nb G (low G)) := by
    intro x hx
    obtain ⟨hx,h4⟩ := mem_filter.mp hx
    have hq : ¬quiet G u x := quietLowImpossible G hf hd R hx h4 (h2 x hx).1 (fun y hy => (h2 y hy).1.le)
    unfold quiet at hq
    push_neg at hq
    obtain ⟨z,hz,p,hp,he⟩ := hq
    obtain ⟨hz,hxz⟩ := (H35c.mem_nbr G).mp hz
    exact mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨hz,card_pos.mpr ⟨p,(H35c.mem_nbr G).mpr ⟨hp,he.symm⟩⟩⟩,
      (H35c.mem_nbr G).mpr ⟨mem_filter.mpr ⟨outer_live G u hx,h4⟩,hxz.symm⟩⟩
  have hsc : S.card ≤ arcs G (B G u) (B G u) := by
    rw [card_eq_sum_ones]
    calc
      _ ≤ ∑ z ∈ S, (nb G (B G u) z).card := sum_le_sum fun z hz => (mem_filter.mp hz).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  exact (card_le_card sub).trans ((H35c.cover_card S _ _ (fun z _ => lowNeighbors G hf hd hm hn z)).trans
    (Nat.mul_le_mul_right _ hsc))

theorem noInner127128 (hf : Admissible G) (hd : ∀ x, G.degree x≤5) (hm : 127≤G.edgeFinset.card)
    (hm' : G.edgeFinset.card≤128) (hn : (live G).card=52) {u : V} (hu : G.degree u=4) :
    arcs G (B G u) (B G u)=0 ∧ deficitOn G (B G u)≤1 := by
  have R := clean52 G hf hd hm hn hu
  obtain ⟨_,_,hnU,h0,hP,hI⟩ := cleanTotals G hf hd hm hn hu
  have hpart := deficitPartition G ((H35c.active_mem G).mpr (by omega : 0<G.degree u))
  have hD := handshake G hd
  have he := lowCount G hd (minDegree127 G hf hd hm) (U G u) (outer_live G u)
  have bound (h : arcs G (B G u) (B G u)+deficitOn G (B G u)=2) :
      ((U G u).filter (fun x => G.degree x=4)).card ≤
      arcs G (B G u) (B G u)*(if 128≤G.edgeFinset.card then 1 else 2) :=
    lowOutsideBound G hf hd hm hn R (by omega)
  rcases internalZeroOrTwo G (B G u) with hi|hi
  · refine ⟨hi,?_⟩
    by_contra! hh
    have hb := bound (by omega)
    rw [hi,zero_mul] at hb
    omega
  · have hb := bound (by omega)
    split at hb <;> omega

end H127
#print axioms H127.noInner127128
