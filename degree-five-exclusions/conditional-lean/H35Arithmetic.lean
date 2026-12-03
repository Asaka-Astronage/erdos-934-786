import H35Recipes

namespace H35Arithmetic
open H35Enum
def gain (j k l : Nat) := Five.tab fun v => if hasDir j v then k else l

theorem totalGain_at (xs : List Choice) (v : Fin 5) :
    (totalGain xs).val v = (xs.map fun c => c.gain.val v).sum := by
  induction xs with
  | nil => fin_cases v <;> rfl
  | cons a xs ih =>
    simp only [totalGain,List.map_cons,List.sum_cons,← ih]
    fin_cases v <;> rfl

theorem gain_val (j k l : Nat) (v : Fin 5) : (gain j k l).val v=if hasDir j v then k else l := by
  fin_cases v <;> rfl

theorem tab_val (f : Nat → Nat) (v : Fin 5) : (Five.tab f).val v=f v := by fin_cases v <;> rfl

theorem five_ext (a b : Five) (h : ∀ v : Fin 5, a.val v=b.val v) : a=b := by
  obtain ⟨v0,v1,v2,v3,v4⟩ := a
  obtain ⟨w0,w1,w2,w3,w4⟩ := b
  exact Five.mk.injEq .. |>.mpr ⟨h 0,h 1,h 2,h 3,h 4⟩

theorem plus_val (a b : Five) (v : Fin 5) : (a.plus b).val v=a.val v+b.val v := by fin_cases v <;> rfl

theorem aligned_map {α β γ : Type} (xs : List α) (f : α → β) (g : α → γ) (R : β → γ → Prop)
    (h : ∀ i ∈ xs, R (f i) (g i)) : List.Forall₂ R (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons i xs ih => exact .cons (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem i hj))

/-- Direct numerical hypotheses at an `I=3` root, before the recursive search
and its packed representation. The positive left and right endpoints occur
on opposite sides of the integer balance. -/
structure I3Counts (d : Shape) (k l i : Nat → Nat) : Prop where
  population : (numbers.map k).sum=sumK d
  balance : ∀ q < 10, 2*l q+positiveL d q=3*k q+positiveR d q
  three_neighbors : ∀ q < 10, positiveL d q=0 → 0<k q → 3≤l q
  forbidden : ∀ q < 10, positiveL d q=0 → k q=2 → l q≠3
  repeated_neighbors : d.kind=1 → 2≤l d.pair
  direction : ∀ v : Fin 5, (numbers.map (fun q => if hasDir q v then k q else l q)).sum +
    i v+extra d v=16
  overlap : ∀ v : Fin 5, i v+H35Enum.overlap d v ≤
    (if (d.kind == 1 || d.kind == 3) && d.mark == v.val then 1 else 3)

theorem i3_from_counts {d : Shape} (hd : d ∈ shapes) {k l i : Nat → Nat} (h : I3Counts d k l i) :
    ∃ r : Fin 37, ∃ p ∈ H35Enum.cert.perms, permOK p=true ∧ mapShape p H35Enum.cert.reps[r.val]!.cfg=d ∧
      H35Recipe.digits p H35Enum.cert.reps[r.val]!.counts=numbers.map k ∧
      (H35Recipe.i3 H35Enum.cert.reps[r.val]!).profile=H35SAT.profile (H35Recipe.i3Index r) := by
  let c := fun q => Choice.mk (k q) (gain q (k q) (l q))
  have hrows : List.Forall₂ (fun r x => x ∈ r) (numbers.map (row d)) (numbers.map c) := by
    apply aligned_map
    intro q hq
    have hq' := List.mem_range.mp hq
    have he := h.balance q hq'
    have hel : ell d q (k q)=l q := by unfold ell; omega
    have hk := List.single_le_sum (fun x (_ : x ∈ numbers.map k) => Nat.zero_le x)
      (k q) (List.mem_map.mpr ⟨q,hq,rfl⟩)
    have hp := h.population
    have hOK : localOK d q (k q)=true := by
      simp only [localOK,hel,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
        decide_eq_true_eq,Bool.not_eq_true',Bool.and_eq_false_iff,beq_eq_false_iff_ne]
      refine ⟨⟨he,?_⟩,?_⟩
      · by_cases ha : positiveL d q=0
        · by_cases hb : k q=0
          · exact Or.inl (Or.inr hb)
          · exact Or.inr ⟨h.three_neighbors q hq' ha (Nat.pos_of_ne_zero hb),by
              by_cases he : k q=2
              · exact Or.inr (h.forbidden q hq' ha he)
              · exact Or.inl he⟩
        · exact Or.inl (Or.inl ha)
      · by_cases h1 : d.kind=1
        · by_cases h2 : d.pair=q
          · exact Or.inr (h2 ▸ h.repeated_neighbors h1)
          · exact Or.inl (Or.inr h2)
        · exact Or.inl (Or.inl h1)
    apply List.mem_filterMap.mpr
    exact ⟨k q,List.mem_range.mpr (by omega),by simp [hOK,hel,c,gain]⟩
  have htotal : (totalGain (numbers.map c)).plus (Five.tab i)=capacity d := by
    apply five_ext
    intro v
    rw [plus_val,totalGain_at,tab_val]
    simp only [List.map_map,Function.comp_def,c,gain_val,capacity,tab_val]
    have := h.direction v
    omega
  have hlimit : incOK d (Five.tab i)=true := by
    apply List.all_eq_true.mpr
    intro v hv
    let t : Fin 5 := ⟨v,List.mem_range.mp hv⟩
    simpa [t,tab_val i t] using (decide_eq_true (h.overlap t))
  simpa [c,List.map_map,Function.comp_def] using H35Recipe.i3_lists hd hrows
    (by simpa [c,List.map_map,Function.comp_def] using h.population) htotal hlimit

end H35Arithmetic
#print axioms H35Arithmetic.i3_from_counts
