import H127Local
open Finset SimpleGraph
open scoped BigOperators
open private H35c.active_mem H35c.adj_active H35c.count_active H35c.firstLayer H35c.secondLayer
  H35c.outer H35c.layers_cover H35c.outer_spec H35c.outer_second_disjoint H35c.deficit
  H35c.nbr H35c.mem_nbr H35c.cross H35c.cross_swap H35c.outer_degree H35c.directions_cover from H35_131c
namespace H127
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma deficitPartition {u : V} (hu : u ∈ live G) :
    5-G.degree u + deficitOn G (A G u) + deficitOn G (B G u) + deficitOn G (U G u) =
      deficitOn G (live G) := by
  have hab : Disjoint (A G u) (B G u) := Finset.disjoint_left.mpr fun x hx hy =>
    ((mem_B G).mp hy).2.1 ((mem_A G).mp hx)
  have hau := layerDisjoint G u
  have hbu := H35c.outer_second_disjoint G u
  have hroot : u ∉ (A G u ∪ B G u) ∪ U G u := by
    intro h
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · exact G.irrefl ((mem_A G).mp h)
      · exact ((mem_B G).mp h).1 rfl
    · exact (H35c.outer_spec G h).1 rfl
  have he : live G = insert u ((A G u ∪ B G u) ∪ U G u) := H35c.layers_cover G hu
  unfold deficitOn H35c.deficit
  rw [he, sum_insert hroot,sum_union (disjoint_union_left.mpr ⟨hau,hbu⟩),sum_union hab]
  omega

lemma two_at_tight (hf : Admissible G) (hd : ∀ x, G.degree x ≤ 5) (hmin : ∀ v ∈ live G, 4 ≤ G.degree v)
    {u : V} (R : CleanRoot G u) (hh : arcs G (U G u) (B G u) = 2*(U G u).card) :
    ∀ x ∈ U G u, parents G u x = 2 ∧ directionCount G u x = 2 := by
  have h := lossBudget G hf hd hmin R
  rw [hh] at h
  have hl (x : V) (hx : x ∈ U G u) : loss G u x=0 := by
    have := single_le_sum (f:=loss G u) (fun _ _ => Nat.zero_le _) hx
    omega
  have hge (x : V) (hx : x ∈ U G u) : 2 ≤ parents G u x := by
    have hs := loss_eq G hd hmin R hx
    have hi := hl x hx
    have hdir := directions_le G R x
    have hb := H35c.outer_degree G hx
    change parents G u x + inside G u x = _ at hb
    have h4 := hmin x (outer_live G u hx)
    have h5 := hd x
    by_contra! hh
    have ho : directionCount G u x = 0 ∨ directionCount G u x = 1 := by omega
    rcases ho with h | h <;> rw [h] at hs <;> simp at hs <;> omega
  have hp (x : V) (hx : x ∈ U G u) : parents G u x=2 := by
    apply Eq.symm
    apply H35c.tight_at hge _ x hx
    change _ = arcs G (U G u) (B G u)
    simp [hh,Nat.mul_comm]
  intro x hx
  have hs := loss_eq G hd hmin R hx
  have hi := hl x hx
  have hdir := directions_le G R x
  have hb := H35c.outer_degree G hx
  change parents G u x + inside G u x = _ at hb
  have h4 := hmin x (outer_live G u hx)
  have h5 := hd x
  have h2 := hp x hx
  refine ⟨h2,?_⟩
  by_contra! hh
  have ho : directionCount G u x = 0 ∨ directionCount G u x = 1 := by omega
  rcases ho with h | h <;> rw [h] at hs <;> simp at hs <;> omega

lemma complementary {u x y : V} (hf : Admissible G) (R : CleanRoot G u)
    (h2 : ∀ t ∈ U G u, directionCount G u t = 2)
    (hx : x ∈ U G u) (hy : y ∈ U G u) (he : G.Adj x y) :
    dirs G u y = A G u \ dirs G u x := by
  have hcov : dirs G u x ∪ dirs G u y = A G u := H35c.directions_cover G hf hx hy he
  have ha : (A G u).card=4 := R.deg
  have hx2 := h2 x hx
  have hy2 := h2 y hy
  change (dirs G u x).card = 2 at hx2
  change (dirs G u y).card = 2 at hy2
  have dis := card_union_eq_card_add_card.mp (show (dirs G u x ∪ dirs G u y).card =
    (dirs G u x).card+(dirs G u y).card by rw [hcov,ha,hx2,hy2])
  ext z
  rw [←hcov,mem_sdiff,mem_union]
  exact ⟨fun hz => ⟨Or.inr hz,fun hz' => Finset.disjoint_left.mp dis hz' hz⟩,fun h => h.1.resolve_left h.2⟩

/-- With one low outer vertex and exactly two parents at every vertex, one
side of a complementary pair has a degree sum congruent to 2 modulo 3. -/
lemma loneLowImpossible (hf : Admissible G) (hd : ∀ x, G.degree x≤5) (hmin : ∀ v ∈ live G, 4≤G.degree v)
    {u : V} (R : CleanRoot G u) (hD : deficitOn G (U G u)=1)
    (hh : arcs G (U G u) (B G u) = 2*(U G u).card) : False := by
  have hp := two_at_tight G hf hd hmin R hh
  have hl := lowCount G hd hmin (U G u) (outer_live G u)
  obtain ⟨v,hv⟩ := card_eq_one.mp (hl.symm.trans hD)
  have hv' : v ∈ (U G u).filter (fun x => G.degree x=4) := hv ▸ mem_singleton_self v
  obtain ⟨hvU,hv4⟩ := mem_filter.mp hv'
  let s := dirs G u v
  let L := (U G u).filter (fun x => dirs G u x = s)
  let Rg := (U G u).filter (fun x => dirs G u x = A G u \ s)
  have hsub : s ⊆ A G u := H35c.dir_subset G u v
  have hs : s.Nonempty := card_pos.mp (by change 0 < directionCount G u v; rw [(hp v hvU).2]; decide)
  have hn : s ≠ A G u \ s := by
    intro he
    obtain ⟨i,hi⟩ := hs
    exact (mem_sdiff.mp (he ▸ hi)).2 hi
  have hL : v ∈ L := mem_filter.mpr ⟨hvU,rfl⟩
  have hR : v ∉ Rg := fun h => hn (mem_filter.mp h).2
  have eqCross (S T : Finset V) (hT : T ⊆ U G u)
      (hall : ∀ x ∈ S, ∀ y ∈ nb G (U G u) x, y ∈ T) : arcs G S T = arcs G S (U G u) := by
    apply sum_congr rfl
    intro x hx
    apply congrArg Finset.card
    exact Subset.antisymm (fun y hy => (H35c.mem_nbr G).mpr
      ⟨hT ((H35c.mem_nbr G).mp hy).1,((H35c.mem_nbr G).mp hy).2⟩)
      (fun y hy => (H35c.mem_nbr G).mpr ⟨hall x hx y hy,((H35c.mem_nbr G).mp hy).2⟩)
  have comp {x y : V} (hx : x ∈ U G u) (hy : y ∈ U G u) (he : G.Adj x y) :
      dirs G u y = A G u \ dirs G u x := complementary G hf R (fun z hz => (hp z hz).2) hx hy he
  have lr := eqCross L Rg (filter_subset _ _) (by
    intro x hx y hy
    obtain ⟨hx,hsx⟩ := mem_filter.mp hx
    obtain ⟨hy,hxy⟩ := (H35c.mem_nbr G).mp hy
    exact mem_filter.mpr ⟨hy,(comp hx hy hxy).trans (by rw [hsx])⟩)
  have rl := eqCross Rg L (filter_subset _ _) (by
    intro x hx y hy
    obtain ⟨hx,hsx⟩ := mem_filter.mp hx
    obtain ⟨hy,hxy⟩ := (H35c.mem_nbr G).mp hy
    exact mem_filter.mpr ⟨hy,(comp hx hy hxy).trans (by rw [hsx,Finset.sdiff_sdiff_eq_self hsub])⟩)
  have swap : arcs G L Rg = arcs G Rg L := H35c.cross_swap G _ _
  have sumSide (S : Finset V) (hS : S ⊆ U G u) :
      arcs G S (U G u) + deficitOn G S = S.card*3 := by
    change (∑ _ ∈ _, _) + (∑ _ ∈ _, _) = _
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ S, 3 := sum_congr rfl fun x hx => by
        have h := H35c.outer_degree G (hS hx)
        change parents G u x + inside G u x = _ at h
        change inside G u x + (5-G.degree x) = 3
        have := (hp x (hS hx)).1
        have := hd x
        omega
      _ = _ := by simp
  have lowSide (S : Finset V) (hS : S ⊆ U G u) : S.filter (fun x => G.degree x = 4) = S ∩ {v} := by
    ext x
    simp only [mem_filter,mem_inter,mem_singleton]
    constructor
    · rintro ⟨h1,h2⟩; exact ⟨h1,mem_singleton.mp (hv ▸ mem_filter.mpr ⟨hS h1,h2⟩)⟩
    · rintro ⟨h1,rfl⟩; exact ⟨h1,hv4⟩
  have dL := lowCount G hd hmin L ((filter_subset _ _).trans (outer_live G u))
  have dR := lowCount G hd hmin Rg ((filter_subset _ _).trans (outer_live G u))
  rw [lowSide L (filter_subset _ _),inter_singleton_of_mem hL,card_singleton] at dL
  rw [lowSide Rg (filter_subset _ _),inter_singleton_of_notMem hR,card_empty] at dR
  have := sumSide L (filter_subset _ _)
  have := sumSide Rg (filter_subset _ _)
  omega

theorem noInner129 (hf : Admissible G) (hd : ∀ x, G.degree x ≤ 5) (hm : G.edgeFinset.card=129)
    (hn : (live G).card=52) {u : V} (hu : G.degree u=4) : arcs G (B G u) (B G u) = 0 := by
  have R := clean52 G hf hd (by omega) hn hu
  have hb := fourBudget G hf hd (by omega) hu
  dsimp only at hb
  have hdB := lowSecondZero G hf hd (by omega) hn hu
  have hA : (A G u).card=4 := hu
  have hC : arcs G (B G u) (A G u)=16 := by
    change (∑ x ∈ B G u, _) = _
    rw [sum_congr rfl (fun x hx => R.parent x hx)]
    simp [R.secondCard]
  have ht := handshake G hd
  have hs := firstSlots G hd u
  have hN := H35c.count_active G ((H35c.active_mem G).mpr (by omega : 0 < G.degree u))
  change (live G).card = 1+(A G u).card+(B G u).card+(U G u).card at hN
  have hD := deficitPartition G ((H35c.active_mem G).mpr (by omega : 0 < G.degree u))
  have he := secondDegreeSums G hd u
  have h16 := R.secondCard
  by_contra! h
  have htwo : 2 ≤ arcs G (B G u) (B G u) := by
    obtain ⟨x,hx,hpos⟩ := Finset.sum_pos_iff.mp (show 0 < ∑ x ∈ B G u, (nb G (B G u) x).card by
      change 0 < arcs G (B G u) (B G u); omega)
    obtain ⟨y,hy⟩ := card_pos.mp hpos
    obtain ⟨hy,hxy⟩ := (H35c.mem_nbr G).mp hy
    have hypos : 0 < (nb G (B G u) y).card := card_pos.mpr ⟨x,(H35c.mem_nbr G).mpr ⟨hx,hxy.symm⟩⟩
    exact (by omega : 2 ≤ (nb G (B G u) x).card+(nb G (B G u) y).card).trans
      (twinSum (fun z => (nb G (B G u) z).card) hx hy hxy.ne)
  exact loneLowImpossible G hf hd (minDegree127 G hf hd (by omega)) R (by omega) (by omega)

end H127
#print axioms H127.noInner129
