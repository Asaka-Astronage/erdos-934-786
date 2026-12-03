import H35Arithmetic
import H35RemainingRecipes
import H35Chart

namespace H35Free
open H35 H35Chart H35Arithmetic Finset SimpleGraph
open H35Enum hiding Shape Rep row ell sumK positiveL positiveR extra overlap
open scoped BigOperators

structure Counts (s : Shape) (k l i : Nat → Nat) : Prop where
  population : (numbers.map k).sum=sumK s
  group : ∀ q<10, k q≤16 ∧ positiveL s q<3 ∧ positiveR s q<10 ∧
    2*l q+positiveL s q=3*k q+positiveR s q ∧ (k q=0 → positiveL s q=0) ∧
    (positiveL s q<k q → 3≤l q) ∧ 3*k q-positiveL s q≤l q+k q*(k q-1)/2 ∧
    3*k q-positiveL s q≤k q*l q
  direction : ∀ v : Fin 5, (numbers.map (fun q => if hasDir q v then k q else l q)).sum+i v+extra s v=16
  incident : i 0+i 1+i 2+i 3+i 4 = 2*s.j
  overlap : ∀ v : Fin 5, i v+H35Free.overlap s v ≤ s.j

set_option maxHeartbeats 1000000000 in
theorem free_digits : cert.reps.all (fun r => H35Enum.cert.perms.all fun p =>
    (H35Recipe.digits p r.counts).all (· < 32) && H35Free.mapWord p r==word (H35Recipe.digits p r.counts))=true := by decide +kernel

theorem counts_covered {j : Nat} (hj : j=1 ∨ j=2) {s : Shape} (hs : s ∈ shapes j)
    {k l i : Nat → Nat} (H : Counts s k l i) :
    ∃ r : Fin 8, ∃ p∈H35Enum.cert.perms, permOK p=true ∧ transform p cert.reps[r.val]!.cfg=s ∧
      H35Recipe.digits p cert.reps[r.val]!.counts=numbers.map k := by
  let c := fun q => Choice.mk (k q) (gain q (k q) (l q))
  have hrows : List.Forall₂ (fun r x => x∈r) (rows s) (numbers.map c) := by
    apply aligned_map
    intro q hq
    have hq' := List.mem_range.mp hq
    obtain ⟨hk,ho,hr,hbal,hzero,h3,hpair,hcap⟩ := H.group q hq'
    have he : ell (k q) (positiveL s q) (positiveR s q)=l q := by unfold ell; omega
    have hac : accepts (k q) (positiveL s q) (positiveR s q)=true := by
      simp only [accepts,he,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq]
      exact ⟨⟨⟨⟨hbal,or_iff_not_imp_left.mpr (by simpa using hzero)⟩,by omega⟩,hpair⟩,hcap⟩
    rw [cached_at hq' ho hr]
    apply List.mem_filterMap.mpr
    exact ⟨k q,List.mem_range.mpr (by omega),by simp [hac,he,gain,c]⟩
  have hD : (totalGain (numbers.map c)).plus (Five.tab i) = cap s := by
    apply five_ext
    intro v
    rw [plus_val,totalGain_at,tab_val]
    simp only [List.map_map,Function.comp_def,c,gain_val,cap,tab_val]
    have hh := H.direction v
    omega
  have hI : incOK s (Five.tab i)=true := by
    refine Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr H.incident,List.all_eq_true.mpr ?_⟩
    intro v hv
    let t : Fin 5 := ⟨v,List.mem_range.mp hv⟩
    change decide ((Five.tab i).val t.val + H35Free.overlap s t.val ≤ s.j)=true
    rw [tab_val i t]
    exact decide_eq_true (H.overlap t)
  obtain ⟨r,p,hp,hpOK,he,hw⟩ := free_coverage hj hs hrows (by simpa [c,List.map_map,Function.comp_def] using H.population) hD hI
  refine ⟨r,p,hp,hpOK,he,?_⟩
  have hr : r.val<cert.reps.size := by rw [rep_count]; exact r.isLt
  have h := Array.all_eq_true_iff_forall_mem.mp (Array.all_eq_true_iff_forall_mem.mp free_digits _
    (show cert.reps[r.val]!∈cert.reps by simp [getElem!_pos,hr])) _ hp
  obtain ⟨ht,hword⟩ := Bool.and_eq_true_iff.mp h
  apply H35Recipe.word_inj
  · simp [H35Recipe.digits]
  · exact fun t h => of_decide_eq_true (List.all_eq_true.mp ht t h)
  · intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    have := (H.group q (List.mem_range.mp hq)).1; omega
  · simpa [List.map_map,c,Function.comp_def] using (beq_iff_eq.mp hword).symm.trans hw

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

theorem free_group (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135)
    (hB : ∀v,B G v=0) (L R : Finset V) (hl : L ⊆ level G u 2) (hr : R ⊆ level G u 3) :
    let o := escaping G (outer G u) L R
    let z := 3*L.card-o
    z = cross G L R ∧ (L.card=0 → o=0) ∧ (o<L.card → 3≤R.card) ∧
    z≤R.card+L.card*(L.card-1)/2 ∧ z≤L.card*R.card := by
  have hR : R ⊆ outer G u := hr.trans (filter_subset _ _)
  have hx (x : V) (h : x∈L) : (nbr G R x).card+(nbr G (outer G u \ R) x).card=3 := by
    have hh := ab_eq G hf hd hm (mem_filter.mp (hl h)).1
    have h2 := (mem_filter.mp (hl h)).2
    have he : nbr G (outer G u) x=nbr G R x ∪ nbr G (outer G u\R) x := by
      ext y; simp only [mem_nbr,mem_sdiff,mem_union]; by_cases hy : y∈R
      · simp [hy,hR hy]
      · simp [hy]
    have hdis : Disjoint (nbr G R x) (nbr G (outer G u\R) x) := disjoint_left.mpr
      (fun y hy hy' => (mem_sdiff.mp ((mem_nbr G).mp hy').1).2 ((mem_nbr G).mp hy).1)
    have hsum := card_union_of_disjoint hdis
    rw [← he] at hsum
    change b G u x=_ at hsum
    omega
  have hsum := sum_congr rfl hx
  rw [sum_add_distrib] at hsum
  simp only [sum_const,Nat.nsmul_eq_mul] at hsum
  change cross G L R+escaping G (outer G u) L R=L.card*3 at hsum
  have hz : 3*L.card-escaping G (outer G u) L R=cross G L R := by omega
  refine ⟨hz,?_,?_,?_,?_⟩
  · intro he
    have := card_eq_zero.mp he
    simp [this,escaping]
  · intro ho
    by_contra! hn
    have hh := sum_le_sum (s:=L) (fun x h => card_le_card (filter_subset (G.Adj x) R))
    change cross G L R≤_ at hh
    simp only [sum_const,Nat.nsmul_eq_mul] at hh
    have ht : L.card*R.card≤L.card*2 := Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [hz,← Nat.choose_two_right]
    exact group_pairs_free G hf hd hm hB L R
  · rw [hz]
    have h := sum_le_sum (s:=L) (fun x _ => card_le_card (filter_subset (G.Adj x) R))
    simpa [cross,nbr] using h
end
end H35Free
