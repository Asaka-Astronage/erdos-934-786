import H127AGeometry
open Finset SimpleGraph
open scoped BigOperators
open private H35c.mem_nbr H35c.outer_spec H35c.outer_degree H35c.second_degree_eq
 H35c.count_active H35c.active_mem H35c.cross_swap H35c.nbr H35c.cross H35c.deficit from H35_131c
namespace H127A
open H127 H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (C : Context G u) (D : Naming G u)
include C

lemma high_out {x : V} (h : x∈U G u) : G.degree x=5 := C.high x (outer_live G u h) (H35c.outer_spec G h).1
lemma high_kid {x : V} (h : x∈B G u) : G.degree x=5 := C.high x (second_live G u h) ((mem_B G).mp h).1.symm
lemma outer_size : (U G u).card=30 := by
  have hu : u∈live G := (H35c.active_mem G).mpr (by change 0<G.degree u; rw [C.deg]; decide)
  have cnt := H35c.count_active G hu
  change (live G).card=1+(A G u).card+(B G u).card+(U G u).card at cnt
  have ha : (A G u).card=4 := C.deg
  have hn := C.candidate.size
  change (live G).card=51 at hn
  rw [hn,ha,C.secondCard] at cnt; omega

lemma totals : arcs G (U G u) (B G u)+arcs G (B G u) (B G u)=64 := by
  have hd : deficitOn G (B G u)=0 := sum_eq_zero fun x hx => by rw [high_kid C hx]; decide
  have h1 : arcs G (B G u) (A G u)=(B G u).card := by
    change (∑ z∈B G u,(common G u z).card)=_
    simp [sum_congr rfl (fun z hz => C.parent z hz)]
  have hs := secondDegreeSums G C.candidate.deg u
  rw [h1,hd,C.secondCard] at hs
  omega

lemma census_loss : (∑ x∈U G u,loss G u x)+2*arcs G (B G u) (B G u)≤8 := by
  have h := lossBudget G C.candidate.far C.candidate.deg
      (minDegree127 G C.candidate.far C.candidate.deg C.candidate.edges.ge) C.toCleanRoot
  have ht := totals C
  rw [outer_size C] at h
  omega

lemma outer_degree {x : V} (hx : x∈U G u) : parents G u x+inside G u x=5 :=
  (H35c.outer_degree G hx).trans (high_out C hx)

lemma loss_vector {x : V} (hx : x∈U G u) :
    loss G u x=6-(List.finRange 4).countP (fun i => decide (0<counts D x i))*
        (5-((List.finRange 4).map (counts D x)).sum) := by
  rw [present_count,parent_sum C D]
  have hd := outer_degree C hx
  have hi : 5-parents G u x=inside G u x := by omega
  simp [loss,high_out C hx,hi]

lemma branch_degrees (i : Fin 4) :
    arcs G (kids D i) (U G u)+arcs G (kids D i) (B G u)=16 := by
  have hd := sum_congr (s₁:=kids D i) rfl (fun x hx => H35c.second_degree_eq G ((H35c.mem_nbr G).mp hx).1)
  change (∑ x∈kids D i, ((common G u x).card+inside G u x+(nb G (B G u) x).card)) =
    ∑ x∈kids D i,G.degree x at hd
  have hp : (∑ x∈kids D i,(common G u x).card)=(kids D i).card := by
    simp [sum_congr rfl (fun x hx => C.parent x ((H35c.mem_nbr G).mp hx).1)]
  have hg : (∑ x∈kids D i,G.degree x)=(kids D i).card*5 := by
    simp [sum_congr rfl (fun x hx => high_kid C ((H35c.mem_nbr G).mp hx).1)]
  rw [sum_add_distrib,sum_add_distrib,hp,hg,kids_size C D] at hd
  change 4+arcs G (kids D i) (U G u)+arcs G (kids D i) (B G u)=4*5 at hd
  omega

lemma branch_debt (i : Fin 4) : 2*arcs G (kids D i) (B G u)≤arcs G (B G u) (B G u) := by
  let S := kids D i
  let T := B G u \ S
  have sub : S⊆B G u := fun _ h => ((H35c.mem_nbr G).mp h).1
  have ind := ((budgets51 G C.candidate.far C.candidate.deg C.candidate.edges C.candidate.size C.deg).2
    _ (first_live G u (D i).property) ((mem_A G).mp (D i).property).ne.symm).2.2 ((mem_A G).mp (D i).property).symm
  have hzero : arcs G S (B G u)=arcs G S T := by
    apply sum_congr rfl
    intro x hx
    apply congrArg Finset.card
    ext y
    simp only [H35c.mem_nbr,T,mem_sdiff]
    have hh : G.Adj x y → y∉S := by
      intro ha hy
      exact independent ind.1 ((mem_A G).mpr ((H35c.mem_nbr G).mp hx).2)
        ((mem_A G).mpr ((H35c.mem_nbr G).mp hy).2) ha
    tauto
  rw [hzero]
  exact two_arcs sub sdiff_subset disjoint_sdiff

omit C in
lemma branch_total (i : Fin 4) : (∑ x∈U G u,counts D x i)=arcs G (kids D i) (U G u) :=
  H35c.cross_swap G _ _

lemma repeated_dir (i : Fin 4) :
    (∑ x∈U G u,(counts D x i-1))≤2 := by
  let z := (D i).val
  have hstep (x : V) (hx : x∈U G u) : counts D x i=(common G z x).card := by
    apply congrArg Finset.card
    ext y
    simp only [counts,branchSize,H35c.mem_nbr]
    have he : y∈A G z ↔ y=u ∨ y∈kids D i := by
      change y∈G.neighborFinset z ↔ _
      rw [show G.neighborFinset z=insert u (kids D i) from kids_near C D i,mem_insert]
    constructor
    · exact fun h => ⟨he.mpr (.inr ((H35c.mem_nbr G).mpr h.1)),h.2⟩
    · rintro ⟨hm,ha⟩
      rcases he.mp hm with rfl|hy
      · exact ((H35c.outer_spec G hx).2.1 ha.symm).elim
      · exact ⟨(H35c.mem_nbr G).mp hy,ha⟩
  have sup : (∑ x∈U G u,(counts D x i-1))≤repeatsAt G z := by
    rw [←repeatSum G,←sum_filter_add_sum_filter_not (U G u) (fun x => x∈B G z)]
    have no : (∑ x∈(U G u).filter (fun x => x∉B G z),(counts D x i-1))=0 := by
      apply sum_eq_zero
      intro x hx
      obtain ⟨ho,hn⟩ := mem_filter.mp hx
      rw [hstep x ho]
      have hne : z≠x := fun he => (H35c.outer_spec G ho).2.1 (he ▸ ((mem_A G).mp (D i).property))
      have hna : ¬G.Adj z x := (H35c.outer_spec G ho).2.2 z ((mem_A G).mp (D i).property)
      have hem : ¬(common G z x).Nonempty := fun hp => hn ((mem_B G).mpr ⟨hne,hna,hp⟩)
      simp [not_nonempty_iff_eq_empty.mp hem]
    rw [no,add_zero]
    calc
      _ = ∑ x∈(U G u).filter (fun x => x∈B G z),((common G z x).card-1) :=
        sum_congr rfl fun x hx => by rw [hstep x (mem_filter.mp hx).1]
      _ ≤ _ := sum_le_sum_of_subset (fun x h => (mem_filter.mp h).2)
  have had := (mem_A G).mp (D i).property
  have hv := (((budgets51 G C.candidate.far C.candidate.deg C.candidate.edges C.candidate.size C.deg).2 z
    (first_live G u (D i).property) had.ne.symm).2.2 had.symm).2
  omega

end H127A
