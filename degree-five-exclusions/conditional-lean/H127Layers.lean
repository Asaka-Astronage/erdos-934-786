import H35_131c

open Finset SimpleGraph
open scoped BigOperators
open private H35c.active H35c.active_mem H35c.adj_active H35c.active_sum
  H35c.firstLayer H35c.secondLayer H35c.outer H35c.outer_spec H35c.layers_cover
  H35c.nbr H35c.mem_nbr H35c.nbr_subset H35c.cross H35c.cross_swap
  H35c.deficit H35c.deficit_mono H35c.degree_deficit_sum H35c.count_active
  H35c.second_parent H35c.second_card_le_cross H35c.second_count
  H35c.second_degree_eq H35c.outer_degree H35c.weighted_swap
  H35c.directions H35c.directions_cover H35c.first_of_full_cross
  H35c.min_degree_of_large H35c.root_bound H35c.exists_degree_four
  from H35_131c
namespace H127
open H35c
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev live := H35c.active G
abbrev A := H35c.firstLayer G
abbrev B := H35c.secondLayer G
noncomputable abbrev U := H35c.outer G
abbrev nb := H35c.nbr G
abbrev arcs := H35c.cross G
abbrev deficitOn := H35c.deficit G
noncomputable abbrev dirs := H35c.directions G
abbrev Admissible := ¬ Erdos934.HasFarEdges G 3

lemma firstBalance {u i : V} (hi : i ∈ A G u) :
    (nb G (A G u) i).card + (nb G (B G u) i).card + 1 = G.degree i := by
  have hui : G.Adj u i := by simpa [A,H35c.firstLayer] using hi
  have hn : u ∉ (nb G (A G u) i ∪ nb G (B G u) i) := by
    intro hm
    rcases mem_union.mp hm with hm | hm
    · exact (by simpa [A,H35c.firstLayer] using ((H35c.mem_nbr G).mp hm).1 : False)
    · exact (mem_filter.mp ((H35c.mem_nbr G).mp hm).1).2.1 rfl
  have hdis : Disjoint (nb G (A G u) i) (nb G (B G u) i) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    exact (mem_filter.mp ((H35c.mem_nbr G).mp hy).1).2.2.1
      (by simpa [A,H35c.firstLayer] using ((H35c.mem_nbr G).mp hx).1)
  have he : insert u (nb G (A G u) i ∪ nb G (B G u) i) = G.neighborFinset i := by
    ext x
    simp only [mem_insert,mem_union,mem_neighborFinset,nb,H35c.mem_nbr]
    constructor
    · rintro (rfl | ⟨_,h⟩ | ⟨_,h⟩)
      exacts [hui.symm,h,h]
    · intro hix
      by_cases h : x = u
      · exact Or.inl h
      by_cases ha : G.Adj u x
      · exact Or.inr (Or.inl ⟨by simpa [A, H35c.firstLayer] using ha,hix⟩)
      · exact Or.inr (Or.inr ⟨mem_filter.mpr ⟨H35c.adj_active G hix.symm,h,ha,⟨i,hui,hix⟩⟩,hix⟩)
  simpa only [card_insert_of_notMem hn,card_union_of_disjoint hdis,
    card_neighborFinset_eq_degree] using congrArg Finset.card he

lemma firstSlots (hd : ∀ v, G.degree v ≤ 5) (u : V) :
    arcs G (B G u) (A G u) + arcs G (A G u) (A G u) + deficitOn G (A G u) =
    4 * (A G u).card := by
  change (∑ _ ∈ _, _) + _ + _ = _
  rw [H35c.cross_swap G]
  change (∑ i ∈ A G u, (nb G (B G u) i).card) +
    (∑ i ∈ A G u, (nb G (A G u) i).card) + (∑ i ∈ A G u, (5-G.degree i)) = _
  rw [← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ _i ∈ A G u, 4 := sum_congr rfl fun i hi => by
      have := firstBalance G hi
      have := hd i
      omega
    _ = _ := by simp [Nat.mul_comm]

lemma layerDisjoint (u : V) : Disjoint (A G u) (U G u) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  exact (H35c.outer_spec G hy).2.1 (by simpa [A,H35c.firstLayer] using hx)

lemma deficitAU (u : V) : deficitOn G (A G u) + deficitOn G (U G u) ≤ deficitOn G (live G) := by
  have h : A G u ∪ U G u ⊆ live G := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact H35c.adj_active G (show G.Adj u x by simpa [A,H35c.firstLayer] using h).symm
    · exact (mem_filter.mp h).1
  have := H35c.deficit_mono G h
  simpa only [deficitOn,H35c.deficit,sum_union (layerDisjoint G u)] using this

lemma handshake (hd : ∀ v, G.degree v ≤ 5) :
    2 * G.edgeFinset.card + deficitOn G (live G) = 5 * (live G).card := by
  simpa only [H35c.active_sum] using H35c.degree_deficit_sum G hd (H35c.active G)

lemma internalDegreeSums (hd : ∀ v, G.degree v ≤ 5) (u : V) :
    arcs G (U G u) (B G u) + arcs G (U G u) (U G u) + deficitOn G (U G u)
      = 5 * (U G u).card := by
  change (∑ _ ∈ _, _) + (∑ _ ∈ _, _) + _ = _
  rw [← sum_add_distrib, sum_congr rfl (fun x hx => H35c.outer_degree G hx)]
  exact H35c.degree_deficit_sum G hd _

lemma secondDegreeSums (hd : ∀ v, G.degree v ≤ 5) (u : V) :
    arcs G (B G u) (A G u) + arcs G (U G u) (B G u) + arcs G (B G u) (B G u) +
      deficitOn G (B G u) = 5 * (B G u).card := by
  change _ + (∑ _ ∈ _, _) + _ + _ = _
  rw [H35c.cross_swap G (U G u) (B G u)]
  change (∑ _ ∈ _, _) + (∑ _ ∈ _, _) + (∑ _ ∈ _, _) + _ = _
  rw [← sum_add_distrib, ← sum_add_distrib, sum_congr rfl (fun x hx => H35c.second_degree_eq G hx)]
  exact H35c.degree_deficit_sum G hd _

/-- Twice the number of H35c.outer edges is bounded by twice the incidence sum
on any set meeting them all. -/
lemma outerCover (u : V) (T : Finset V) (hT : T ⊆ U G u)
    (hit : ∀ x ∈ U G u, ∀ y ∈ nb G (U G u) x, x ∈ T ∨ y ∈ T) :
    arcs G (U G u) (U G u) ≤ 2 * arcs G T (U G u) := by
  let w := fun x : V => if x ∈ T then 1 else 0
  have cover (x : V) (hx : x ∈ U G u) (y : V) (hy : y ∈ nb G (U G u) x) :
      1 ≤ w x + w y := by rcases hit x hx y hy with h | h <;> simp [w,h]
  have bound := sum_le_sum (fun x hx => sum_le_sum (cover x hx))
  have collapse : (∑ x ∈ U G u, (nb G (U G u) x).card * w x) = arcs G T (U G u) := by
    simp only [w,mul_ite,Nat.mul_one,Nat.mul_zero,← sum_filter,arcs,H35c.cross]
    congr 1
    exact filter_mem_eq_inter.trans (inter_eq_right.mpr hT)
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one,sum_add_distrib,
    H35c.weighted_swap G] at bound
  change arcs G (U G u) (U G u) ≤ _ + _ at bound
  rwa [collapse, ← two_mul] at bound

/-- A degree-three vertex would use all the slack at a neighboring degree-five root.
The children of that one direction then cannot cover the H35c.outer edges. -/
theorem minDegree127 (hf : Admissible G) (hd : ∀ v, G.degree v ≤ 5)
    (hm : 127 ≤ G.edgeFinset.card) : ∀ v ∈ live G, 4 ≤ G.degree v := by
  have hmin := H35c.min_degree_of_large G hf hd (k:=1) (by omega)
  intro v hv
  by_contra! h
  have hv3 : G.degree v = 3 := by have := hmin v hv; omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (G.neighborFinset v).card by change 0 < G.degree v; omega)
  have hvu : G.Adj v u := by simpa using hu
  have hub := H35c.root_bound G hf hvu 4 hd
  have hu5 : G.degree u = 5 := by have := hd u; rw [hv3] at hub; norm_num at hub; omega
  have hvA : v ∈ A G u := by simpa [A,H35c.firstLayer] using hvu.symm
  have hDA : 2 ≤ deficitOn G (A G u) := by
    have := single_le_sum (f:=fun x => 5-G.degree x) (fun _ _ => Nat.zero_le _) hvA
    rw [hv3] at this
    exact this
  have htotal := handshake G hd
  have hDAU := deficitAU G u
  have hA : (A G u).card = 5 := hu5
  have hh := H35c.count_active G (H35c.adj_active G hvu.symm)
  change (live G).card = 1 + (A G u).card + (B G u).card + (U G u).card at hh
  have hcap := firstSlots G hd u
  have hBC : (B G u).card ≤ arcs G (B G u) (A G u) := H35c.second_card_le_cross G u
  have hb := refined_budget G hf hu5 hd hmin
  change 5*(5*(U G u).card) + 5*(arcs G (B G u) (A G u) + arcs G (B G u) (B G u) +
    deficitOn G (B G u)) + 4*deficitOn G (U G u) + 18*(B G u).card +
    2*(∑ x ∈ U G u, shortfall G u x) ≤ 12*(U G u).card + 18*arcs G (B G u) (A G u)
    + 5*(5*(B G u).card) + 5*deficitOn G (U G u) at hb
  have hN : (live G).card = 52 := by omega
  have hc : arcs G (B G u) (A G u) = 18 := by omega
  have hB : (B G u).card = 18 := by omega
  have hU : (U G u).card = 28 := by omega
  have hs : (∑ x ∈ U G u, shortfall G u x) = 0 := by omega
  have hp (z : V) (hz : z ∈ B G u) : (nb G (A G u) z).card = 1 := by
    have := tight_at (S:=B G u) (f:=fun _ => 1) (g:=fun z => (nb G (A G u) z).card)
      (fun z hz => H35c.second_parent G hz) (by change _ = arcs G (B G u) (A G u); simp [hB,hc]) z hz
    exact this.symm
  have hb3 (x : V) (hx : x ∈ U G u) : (nb G (U G u) x).card ≤ 3 := by
    have ho := H35c.outer_degree G hx
    change (nb G (B G u) x).card + (nb G (U G u) x).card = _ at ho
    by_contra! hn
    have hx5 := hd x
    have q : (∑ z ∈ nb G (B G u) x, ((nb G (A G u) z).card - 1)) = 0 :=
      sum_eq_zero (fun z hz => by simp [hp z ((H35c.mem_nbr G).mp hz).1])
    have short : shortfall G u x = 1 := ite_eq_left ⟨by omega,by change (nb G (B G u) x).card < 2; omega,q⟩
    have := single_le_sum (f:=shortfall G u) (fun _ _ => Nat.zero_le _) hx
    omega
  let S := nb G (B G u) v
  let T := S.biUnion (nb G (U G u))
  have htU : T ⊆ U G u := by
    intro x hx
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hx
    exact ((H35c.mem_nbr G).mp hz).1
  have ht (x : V) (hx : x ∈ U G u) (hi : v ∈ dirs G u x) : x ∈ T := by
    obtain ⟨z,hz,hzi⟩ := mem_biUnion.mp hi
    obtain ⟨hz,hxz⟩ := (H35c.mem_nbr G).mp hz
    exact mem_biUnion.mpr ⟨z,(H35c.mem_nbr G).mpr ⟨hz,((H35c.mem_nbr G).mp hzi).2.symm⟩,
      (H35c.mem_nbr G).mpr ⟨hx,hxz.symm⟩⟩
  have hit (x : V) (hx : x ∈ U G u) (y : V) (hy : y ∈ nb G (U G u) x) :
      x ∈ T ∨ y ∈ T := by
    obtain ⟨hy,hxy⟩ := (H35c.mem_nbr G).mp hy
    have hc' := H35c.directions_cover G hf hx hy hxy
    exact (mem_union.mp (hc'.symm ▸ hvA)).imp (ht x hx) (ht y hy)
  have hS : S.card ≤ 2 := by have := firstBalance G hvA; change (nb G (B G u) v).card ≤ 2; omega
  have htcard : T.card ≤ 8 := calc
    _ ≤ ∑ z ∈ S, (nb G (U G u) z).card := card_biUnion_le
    _ ≤ ∑ _z ∈ S, 4 := sum_le_sum fun z hz => by
      have h := H35c.second_degree_eq G ((H35c.mem_nbr G).mp hz).1
      change (nb G (A G u) z).card + (nb G (U G u) z).card + _ = _ at h
      have := hp z ((H35c.mem_nbr G).mp hz).1
      have := hd z
      omega
    _ ≤ 8 := by simpa using (by omega : S.card * 4 ≤ 8)
  have htSum : arcs G T (U G u) ≤ 24 := calc
    _ ≤ ∑ _x ∈ T, 3 := sum_le_sum fun x hx => hb3 x (htU hx)
    _ ≤ 24 := by simpa using (by omega : T.card * 3 ≤ 24)
  have hcov := outerCover G u T htU hit
  have hsec := secondDegreeSums G hd u
  have hout := internalDegreeSums G hd u
  omega

end H127
#print axioms H127.minDegree127
