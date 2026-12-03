import H35SquarePop
namespace H35SquareGraph.Root
open H35 H35Chart H35Enum H35Sq H35Label Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (R : Root G u)

theorem five_inc (H : Hyp G u) : R.inc 0+R.inc 1+R.inc 2+R.inc 3+R.inc 4=2 := by
  have he : (∑ v : Fin 5,R.inc v)=∑ q∈firstLayer G u,incidence G u q := by
    rw [← Finset.sum_attach (firstLayer G u) (incidence G u)]
    exact R.equiv.sum_comp (fun q => incidence G u q.val)
  have hi := he.trans (incidence_sum G H.near H.max_degree H.edges u)
  simpa [Fin.sum_univ_succ,Nat.add_assoc,H.pentagon] using hi

theorem inc_one (H : Hyp G u) (v : Fin 5) : R.inc v≤1 := by
  let T := secondLayer G u
  let D := nbr G T (R.coord v)
  have he := edgesIn_sum G T (fun _ _ => 1) (fun _ _ => rfl)
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at he
  change 2*(edgesIn G T).card=cross G T T at he
  rw [internal_handshake] at he
  change 2*(edgesIn G T).card=2*I G u at he
  rw [H.pentagon] at he
  let f := fun (x _ : V) => if x∈D then 1 else 0
  have hh := edgesIn_both G T f
  have ht : (∑ x∈T,∑ y∈nbr G T x,f x y)=R.inc v := by
    change _=cross G D T
    simp only [f,sum_ite_irrel,sum_const,Nat.nsmul_eq_mul,mul_one,mul_zero]
    rw [← sum_filter]
    have h : T.filter (·∈D)=D := by ext x; simp only [mem_filter]; exact ⟨And.right,fun hx => ⟨(mem_nbr G).mp hx |>.1,hx⟩⟩
    rw [h]; rfl
  rw [← ht,← hh]
  calc
    _ ≤ ∑ _e∈edgesIn G T,1 := by
      apply sum_le_sum; intro e he
      have ha := ((mem_edgesIn G).mp he).2.2.1
      have hn : ¬(e.1∈D ∧ e.2∈D) := fun ⟨hx,hy⟩ => no_triangle G H.near H.max_degree H.edges.ge ((mem_nbr G).mp hx).2 ((mem_nbr G).mp hy).2 ha
      by_cases h1 : e.1∈D <;> by_cases h2 : e.2∈D <;> simp_all [f]
    _ ≤ _ := by simp; omega

theorem cap_corner (H : Hyp G u) (v : Fin 5) (hv : v.val<2) : I G (R.coord v)≤1 := by
  let w : Fin 5 := if v=0 then 1 else 0
  have hw : w.val<2 := by unfold w; split <;> decide
  have hne : R.coord w≠R.coord v := by intro he; have hh := R.toFrame.coord_injective he; unfold w at hh; split at hh <;> omega
  have hsq : SquareAt G (R.coord v) (R.coord w) {u,R.opp} := by
    refine ⟨hne,card_pair R.square.1.symm,?_⟩
    intro y hy; rcases mem_insert.mp hy with h|h
    · subst y; exact ⟨(R.corners v hv).1.symm,(R.corners w hw).1.symm⟩
    · obtain rfl := mem_singleton.mp h; exact ⟨(R.corners v hv).2.symm,(R.corners w hw).2.symm⟩
  have hb := (square_iff_B G H.near H.max_degree H.edges _).mp ⟨_,_,hsq⟩
  have hr := regular_of_large G H.near H.max_degree H.edges.ge _ (endpoint_active G (R.corners v hv).1.symm)
  have := root_budget_135 G H.near H.max_degree H.edges hr
  omega

theorem cap_repeat (H : Hyp G u) (v : Fin 5) {d : Nat} (hd : d∈(R.base.ab::R.base.sp)) (hn : d≠0)
    (hr : repDir d=v.val) : I G (R.coord v)≤1 := by
  have hex : ∃ x∈outer G u, R.desc x=d := by
    rcases List.mem_cons.mp hd with ha|hs
    · by_cases h : R.abnormal.Nonempty
      · exact ⟨h.choose,R.ab_outer h.choose_spec,(R.ab_desc H h.choose_spec).symm.trans ha.symm⟩
      · exact (hn (by simpa [base,abCode,h] using ha)).elim
    · obtain ⟨x,hx,he⟩ := List.mem_map.mp hs
      exact ⟨x,R.x_outer ((R.mem_specialList _).mp hx),he⟩
  obtain ⟨x,hx,hx'⟩ := hex
  have hh := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp sums_checked _ (R.base_mem H))).2 _ (R.tag_info H hx).1) _ (List.mem_range.mpr v.isLt)
  have hpath := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh).2)
  rw [(R.tag_info H hx).2.1,hx',hr] at hpath
  exact R.toFrame.repeated_incidence_le H.near H.max_degree H.edges v hx (by
    rw [R.paths_at H hx v,(R.tag_info H hx).2.1,hx']; simpa using hpath)

theorem overlaps (H : Hyp G u) (v : Fin 5) :
    R.inc v+H35Sq.overlap R.cfg v.val≤capI R.base v.val := by
  let f := fun t => pathVec (description R.base t) v.val
  let haveDir := fun t => has (mask (description R.base t)) v.val
  have hp (x : V) (hx : x∈outer G u) : (decide (0<f (R.tag x)))=haveDir (R.tag x) := by
    have hh := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp sums_checked _ (R.base_mem H))).2 _ (R.tag_info H hx).1) _ (List.mem_range.mpr v.isLt)
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hh).1
  have hshare := shared_from_bag R.toFrame R.tag (R.edgeList.map decode) (fun t v => pathVec (description R.base t) v) v (R.bag H) (fun _ hx => R.paths_at H hx v)
  have he : H35Sq.overlap R.cfg v.val=(R.edgeList.map decode).countP (fun e => decide (0<f e.1 ∧ 0<f e.2)) := by
    rw [List.countP_map]; apply List.countP_congr; intro e he
    obtain ⟨⟨x,y⟩,hxy,he'⟩ := List.mem_map.mp (R.edge_perm.mem_iff.mp he)
    obtain ⟨hx,hy,_,_⟩ := (mem_edgesIn G).mp (mem_filter.mp (mem_toList.mp hxy)).1
    have hl := R.bound H hx; have hr := R.bound H hy
    have hmin : e/24=min (R.tag x) (R.tag y) := by rw [← he']; unfold code edgeCode; dsimp; omega
    have hmax : e%24=max (R.tag x) (R.tag y) := by rw [← he']; unfold code edgeCode; dsimp; omega
    change ((haveDir (e/24) && haveDir (e%24))=true) ↔ (decide (0 < f (e/24) ∧ 0 < f (e%24))=true)
    rw [hmin,hmax]
    rcases le_total (R.tag x) (R.tag y) with h|h <;>
      simp [min_eq_left h,max_eq_right h,min_eq_right h,max_eq_left h,← hp _ hx,← hp _ hy]
  have hbase := R.toFrame.incidence_le H.near H.max_degree H.edges v
  have hi : I G (R.coord v)≤capI R.base v.val := by
    unfold capI; split
    · next hh =>
      rcases Bool.or_eq_true_iff.mp hh with h|h
      · exact R.cap_corner H v (of_decide_eq_true h)
      · obtain ⟨d,hd,hr⟩ := List.any_eq_true.mp h
        exact R.cap_repeat H v hd (bne_iff_ne.mp (Bool.and_eq_true_iff.mp hr).1) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hr).2)
    · exact H.maxI _
  rw [he]
  exact (Nat.add_le_add_left hshare _).trans (hbase.trans hi)
end
end H35SquareGraph.Root
