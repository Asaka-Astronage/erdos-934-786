import Mathlib

namespace T2Blowup

/-- A nonzero slack contributes at least (D+2) when the part is nonempty. -/
private theorem slackTerm (D a δ : ℤ) (hD : 4 ≤ D) (ha : 1 ≤ a) (hδ : 0 ≤ δ) :
    0 ≤ δ * (D + 2 * a) ∧ (δ = 0 ∨ D + 2 ≤ δ * (D + 2 * a)) := by
  have hw : 0 ≤ D + 2 * a := by omega
  refine ⟨mul_nonneg hδ hw, ?_⟩
  by_cases hz : δ = 0
  · exact Or.inl hz
  · right
    have hm := mul_le_mul_of_nonneg_right (show 1 ≤ δ by omega) hw
    rw [one_mul] at hm
    omega

/-- With total slack contribution at most (2D+3), each slack is zero or one. -/
private theorem smallSlackTerm (D a δ : ℤ) (hD : 4 ≤ D) (ha : 1 ≤ a)
    (hδ : 0 ≤ δ) (hcap : δ * (D + 2 * a) ≤ 2 * D + 3) :
    (δ = 0 ∧ δ * (D + 2 * a) = 0) ∨
      (δ = 1 ∧ δ * (D + 2 * a) = D + 2 * a) := by
  have hw : 0 ≤ D + 2 * a := by omega
  have hsmall : δ ≤ 1 := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_right (show 2 ≤ δ by omega) hw
    rw [two_mul] at hm
    omega
  have hcases : δ = 0 ∨ δ = 1 := by omega
  rcases hcases with rfl | rfl <;> simp

private theorem gap (D a₀ a₁ a₂ a₃ a₄ : ℤ)
    (hD : 4 ≤ D)
    (ha₀ : 1 ≤ a₀) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (ha₃ : 1 ≤ a₃) (ha₄ : 1 ≤ a₄)
    (hd₀ : a₄ + a₁ ≤ D) (hd₁ : a₀ + a₂ ≤ D) (hd₂ : a₁ + a₃ ≤ D)
    (hd₃ : a₂ + a₄ ≤ D) (hd₄ : a₃ + a₀ ≤ D) :
    let E := a₀ * a₁ + a₁ * a₂ + a₂ * a₃ + a₃ * a₄ + a₄ * a₀
    4 * E + 4 ≠ 5 * D ^ 2 ∧ 4 * E + 4 + 2 * D ≠ 5 * D ^ 2 + 1 := by
  intro E
  let δ₀ := D - a₄ - a₁
  let δ₁ := D - a₀ - a₂
  let δ₂ := D - a₁ - a₃
  let δ₃ := D - a₂ - a₄
  let δ₄ := D - a₃ - a₀
  let t₀ := δ₀ * (D + 2 * a₀)
  let t₁ := δ₁ * (D + 2 * a₁)
  let t₂ := δ₂ * (D + 2 * a₂)
  let t₃ := δ₃ * (D + 2 * a₃)
  let t₄ := δ₄ * (D + 2 * a₄)
  have hsum : 5 * D ^ 2 - 4 * E = t₀ + t₁ + t₂ + t₃ + t₄ := by
    dsimp [E, t₀, t₁, t₂, t₃, t₄, δ₀, δ₁, δ₂, δ₃, δ₄]
    ring
  have hδ₀ : 0 ≤ δ₀ := by dsimp [δ₀]; omega
  have hδ₁ : 0 ≤ δ₁ := by dsimp [δ₁]; omega
  have hδ₂ : 0 ≤ δ₂ := by dsimp [δ₂]; omega
  have hδ₃ : 0 ≤ δ₃ := by dsimp [δ₃]; omega
  have hδ₄ : 0 ≤ δ₄ := by dsimp [δ₄]; omega
  obtain ⟨hn₀, hl₀⟩ := slackTerm D a₀ δ₀ hD ha₀ hδ₀
  obtain ⟨hn₁, hl₁⟩ := slackTerm D a₁ δ₁ hD ha₁ hδ₁
  obtain ⟨hn₂, hl₂⟩ := slackTerm D a₂ δ₂ hD ha₂ hδ₂
  obtain ⟨hn₃, hl₃⟩ := slackTerm D a₃ δ₃ hD ha₃ hδ₃
  obtain ⟨hn₄, hl₄⟩ := slackTerm D a₄ δ₄ hD ha₄ hδ₄
  change 0 ≤ t₀ at hn₀
  change 0 ≤ t₁ at hn₁
  change 0 ≤ t₂ at hn₂
  change 0 ≤ t₃ at hn₃
  change 0 ≤ t₄ at hn₄
  change δ₀ = 0 ∨ D + 2 ≤ t₀ at hl₀
  change δ₁ = 0 ∨ D + 2 ≤ t₁ at hl₁
  change δ₂ = 0 ∨ D + 2 ≤ t₂ at hl₂
  change δ₃ = 0 ∨ D + 2 ≤ t₃ at hl₃
  change δ₄ = 0 ∨ D + 2 ≤ t₄ at hl₄
  constructor
  · intro he
    have ht : t₀ + t₁ + t₂ + t₃ + t₄ = 4 := by omega
    have hz₀ : δ₀ = 0 := by omega
    have hz₁ : δ₁ = 0 := by omega
    have hz₂ : δ₂ = 0 := by omega
    have hz₃ : δ₃ = 0 := by omega
    have hz₄ : δ₄ = 0 := by omega
    simp [t₀, t₁, t₂, t₃, t₄, hz₀, hz₁, hz₂, hz₃, hz₄] at ht
  · intro he
    have ht : t₀ + t₁ + t₂ + t₃ + t₄ = 2 * D + 3 := by omega
    have hc₀ : t₀ ≤ 2 * D + 3 := by omega
    have hc₁ : t₁ ≤ 2 * D + 3 := by omega
    have hc₂ : t₂ ≤ 2 * D + 3 := by omega
    have hc₃ : t₃ ≤ 2 * D + 3 := by omega
    have hc₄ : t₄ ≤ 2 * D + 3 := by omega
    have hs₀ : (δ₀ = 0 ∧ t₀ = 0) ∨ (δ₀ = 1 ∧ t₀ = D + 2 * a₀) :=
      smallSlackTerm D a₀ δ₀ hD ha₀ hδ₀ hc₀
    have hs₁ : (δ₁ = 0 ∧ t₁ = 0) ∨ (δ₁ = 1 ∧ t₁ = D + 2 * a₁) :=
      smallSlackTerm D a₁ δ₁ hD ha₁ hδ₁ hc₁
    have hs₂ : (δ₂ = 0 ∧ t₂ = 0) ∨ (δ₂ = 1 ∧ t₂ = D + 2 * a₂) :=
      smallSlackTerm D a₂ δ₂ hD ha₂ hδ₂ hc₂
    have hs₃ : (δ₃ = 0 ∧ t₃ = 0) ∨ (δ₃ = 1 ∧ t₃ = D + 2 * a₃) :=
      smallSlackTerm D a₃ δ₃ hD ha₃ hδ₃ hc₃
    have hs₄ : (δ₄ = 0 ∧ t₄ = 0) ∨ (δ₄ = 1 ∧ t₄ = D + 2 * a₄) :=
      smallSlackTerm D a₄ δ₄ hD ha₄ hδ₄ hc₄
    -- The sum forces exactly one nonzero term. In each of the five cases,
    -- the other four slack equations determine the size of that part.
    dsimp [δ₀, δ₁, δ₂, δ₃, δ₄] at hs₀ hs₁ hs₂ hs₃ hs₄
    clear hl₀ hl₁ hl₂ hl₃ hl₄
    omega

/-- The edge count of the five consecutive part pairs of a (C_5) blow-up. -/
def edges (a₀ a₁ a₂ a₃ a₄ : ℕ) : ℕ :=
  a₀ * a₁ + a₁ * a₂ + a₂ * a₃ + a₃ * a₄ + a₄ * a₀

/-- The two exclusions, with the odd bound written using addition. -/
theorem no_edgesAtBoundMinusOne_add (D a₀ a₁ a₂ a₃ a₄ : ℕ)
    (hD : 4 ≤ D)
    (ha₀ : 1 ≤ a₀) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (ha₃ : 1 ≤ a₃) (ha₄ : 1 ≤ a₄)
    (hd₀ : a₄ + a₁ ≤ D) (hd₁ : a₀ + a₂ ≤ D) (hd₂ : a₁ + a₃ ≤ D)
    (hd₃ : a₂ + a₄ ≤ D) (hd₄ : a₃ + a₀ ≤ D) :
    (Even D → 4 * edges a₀ a₁ a₂ a₃ a₄ + 4 ≠ 5 * D ^ 2) ∧
    (Odd D → 4 * edges a₀ a₁ a₂ a₃ a₄ + 4 + 2 * D ≠ 5 * D ^ 2 + 1) := by
  have hg := gap (D : ℤ) (a₀ : ℤ) (a₁ : ℤ) (a₂ : ℤ) (a₃ : ℤ) (a₄ : ℤ)
    (by exact_mod_cast hD)
    (by exact_mod_cast ha₀) (by exact_mod_cast ha₁) (by exact_mod_cast ha₂)
    (by exact_mod_cast ha₃) (by exact_mod_cast ha₄)
    (by exact_mod_cast hd₀) (by exact_mod_cast hd₁) (by exact_mod_cast hd₂)
    (by exact_mod_cast hd₃) (by exact_mod_cast hd₄)
  dsimp only at hg
  constructor
  · intro _ he
    apply hg.1
    unfold edges at he
    exact_mod_cast he
  · intro _ he
    apply hg.2
    unfold edges at he
    exact_mod_cast he

/-- The two exclusions in the original form over natural numbers. -/
theorem no_edgesAtBoundMinusOne (D a₀ a₁ a₂ a₃ a₄ : ℕ)
    (hD : 4 ≤ D)
    (ha₀ : 1 ≤ a₀) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (ha₃ : 1 ≤ a₃) (ha₄ : 1 ≤ a₄)
    (hd₀ : a₄ + a₁ ≤ D) (hd₁ : a₀ + a₂ ≤ D) (hd₂ : a₁ + a₃ ≤ D)
    (hd₃ : a₂ + a₄ ≤ D) (hd₄ : a₃ + a₀ ≤ D) :
    (Even D → 4 * edges a₀ a₁ a₂ a₃ a₄ + 4 ≠ 5 * D ^ 2) ∧
    (Odd D → 4 * edges a₀ a₁ a₂ a₃ a₄ + 4 ≠ 5 * D ^ 2 - 2 * D + 1) := by
  have hg := no_edgesAtBoundMinusOne_add D a₀ a₁ a₂ a₃ a₄
    hD ha₀ ha₁ ha₂ ha₃ ha₄ hd₀ hd₁ hd₂ hd₃ hd₄
  refine ⟨hg.1, ?_⟩
  intro ho he
  have hb : 2 * D ≤ 5 * D ^ 2 := by
    calc
      2 * D ≤ D * D := Nat.mul_le_mul_right D (by omega)
      _ ≤ 5 * D ^ 2 := by rw [pow_two]; omega
  exact hg.2 ho (by omega)

#print axioms no_edgesAtBoundMinusOne
#print axioms no_edgesAtBoundMinusOne_add

end T2Blowup
