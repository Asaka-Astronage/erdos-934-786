import H127BestStats
open Finset SimpleGraph
open scoped BigOperators
open private H35c.weighted_swap H35c.mem_nbr H35c.adj_active from H35_131c
namespace H127
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma two_repeats_le_incident (u : V) :
    2*repeatsAt G u ≤ ∑ v∈A G u,rootCross G v u := by
  have sub {v : V} (_ : v∈A G u) : nb G (B G u) v ⊆ (A G v).erase u := by
    intro z hz
    have ⟨hb,ha⟩ := (H35c.mem_nbr G).mp hz
    exact mem_erase.mpr ⟨((mem_B G).mp hb).1.symm,(mem_A G).mpr ha⟩
  calc
    _ ≤ ∑ z∈B G u,(common G u z).card*((common G u z).card-1) := by
      rw [←repeatSum,mul_sum]
      apply sum_le_sum
      intro z _
      by_cases h : (common G u z).card≤1
      · simp [Nat.sub_eq_zero_of_le h]
      · exact Nat.mul_le_mul_right _ (by omega)
    _ = ∑ v∈A G u,∑ z∈nb G (B G u) v, ((common G u z).card-1) := (H35c.weighted_swap ..).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro v hv
      rw [rootCross_sum G ((mem_A G).mp hv).symm]
      exact sum_le_sum_of_subset (sub hv)

theorem local_square_caps (hd : ∀ x,G.degree x≤5) {t : Nat}
    (cap : ∀ x y,G.Adj x y → rootCross G x y≤t) :
    (∀ u, 2*repeatsAt G u≤5*t) ∧ (∀ u z,u≠z → (common G u z).card≤t+1) := by
  constructor
  · intro u
    apply (two_repeats_le_incident u).trans
    calc
      _ ≤ ∑ _v∈A G u,t := sum_le_sum fun v hv => cap v u ((mem_A G).mp hv).symm
      _ ≤ _ := by simpa [Nat.nsmul_eq_mul] using Nat.mul_le_mul_right t (show (A G u).card≤5 from hd u)
  · intro u z hn
    by_cases empty : (common G u z).Nonempty
    · obtain ⟨v,hv⟩ := empty
      have ⟨hu,hz⟩ := (H35c.mem_nbr G).mp hv
      have adj := ((mem_A G).mp hu).symm
      have hc := cap v u adj
      rw [rootCross_sum G adj] at hc
      have hz' : z∈(A G v).erase u := mem_erase.mpr ⟨hn.symm,(mem_A G).mpr hz.symm⟩
      have hh := single_le_sum (f:=fun a => (common G u a).card-1) (fun a _ => Nat.zero_le _) hz'
      omega
    · rw [not_nonempty_iff_eq_empty.mp empty]; simp

end H127
#print axioms H127.local_square_caps
