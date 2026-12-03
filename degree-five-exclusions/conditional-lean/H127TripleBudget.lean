import H127RegularAccount
import H127EdgeTransport
open Finset SimpleGraph
open scoped BigOperators
open private H35c.weighted_swap H35c.second_degree H35c.outer_degree H35c.mem_nbr from H35_131c
namespace H127
open H127Number H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable (C : EdgeCase G true)
include C
lemma path_defect (u : V) : (∑ x∈U G u,extraPaths G u x)+
    (∑ z∈B G u,((common G u z).card-1)*((common G u z).card-2))≤3*repeatsAt G u := by
  simp only [extraPaths,H35c.weighted_swap,←sum_add_distrib,←repeatSum,mul_sum]
  apply sum_le_sum
  intro z hz
  have hh := (H35c.second_degree G (u:=u) (x:=z)).trans (C.deg z)
  change (common G u z).card+(nb G (U G u) z).card≤5 at hh
  change (nb G (U G u) z).card * ((common G u z).card-1) + ((common G u z).card-1)*((common G u z).card-2) ≤ 3*((common G u z).card-1)
  generalize he : (common G u z).card=r at *
  have hb : r≤5 := by omega
  interval_cases r <;> simp_all <;> omega

lemma regular_three {u z : V} (hu : u∈live G) (hz : z∈B G u) : (common G u z).card≤3 := by
  have h := regular_account C hu
  have q := path_defect C u
  have defz := single_le_sum (f:=fun y => ((common G u y).card-1)*((common G u y).card-2))
    (fun _ _ => Nat.zero_le _) hz
  have bz := single_le_sum (f:=fun y => (common G u y).card-1) (fun _ _ => Nat.zero_le _) hz
  rw [repeatSum] at bz
  have bd : (common G u z).card≤5 := (neighbor_bound (A G u) z).trans (C.deg z)
  change (common G u z).card≤5 at bd
  by_contra! bad
  generalize he : (common G u z).card=r at defz bz bd bad
  interval_cases r <;> omega

lemma loss_ge_extra {u x : V} (hu : u∈live G) (hx : x∈U G u) : extraPaths G u x≤pathLoss G u x := by
  have deg := (budgets130 G C.far C.deg C.edges C.size (outer_live G _ hx)).1
  have h := path_loss_eq G C.deg hx deg
  have a := H35c.outer_degree G hx
  change parents G u x+inside G u x=G.degree x at a
  have d : directionCount G u x≤parents G u x+extraPaths G u x := (path_count G u x) ▸ card_biUnion_le
  have sm (ha : parents G u x≤1) : extraPaths G u x≤2 := by
    by_cases empty : nb G (B G u) x=∅
    · simp [extraPaths,empty]
    · obtain ⟨z,hz⟩ := Finset.ne_empty_iff_nonempty.mp empty
      have eq : nb G (B G u) x={z} := eq_singleton_iff_unique_mem.mpr ⟨hz,
        fun y hy => card_le_one.mp ha y hy z hz⟩
      have ht := regular_three C hu ((H35c.mem_nbr G).mp hz).1
      simp only [extraPaths,eq,sum_singleton]; omega
  have hs : inside G u x≥4 → extraPaths G u x≤2 := fun hk => sm (by omega)
  generalize hi : inside G u x=k at *
  have hk : k≤5 := by omega
  interval_cases k <;> simp_all only [Nat.mul_zero,Nat.mul_one] <;> omega

def baseLoss (u x : V) := 6-parents G u x*(5-parents G u x)
lemma base_below {u x : V} (hx : x∈U G u) (hq : extraPaths G u x=0) : baseLoss (G:=G) u x ≤ pathLoss G u x := by
  have deg := (budgets130 G C.far C.deg C.edges C.size (outer_live G _ hx)).1
  have eq := path_loss_eq G C.deg hx deg
  have a := H35c.outer_degree G hx
  change parents G u x+inside G u x=G.degree x at a
  have d : directionCount G u x≤parents G u x+extraPaths G u x := (path_count G u x) ▸ card_biUnion_le
  have mul := Nat.mul_le_mul_right (inside G u x) (show directionCount G u x≤parents G u x by omega)
  unfold baseLoss
  rw [show 5-parents G u x=inside G u x by omega]; omega

theorem triple_budget {u z : V} (hu : u∈live G) (hz : z∈B G u) (tr : 3≤(common G u z).card) :
    repeatsAt G u=2 ∧
    2*(∑ x∈(U G u).filter (fun x => ¬G.Adj x z),baseLoss (G:=G) u x)+5*arcs G (B G u) (B G u)≤10 := by
  have hz3 : (common G u z).card=3 := Nat.le_antisymm (regular_three C hu hz) tr
  have q := path_defect C u
  have defz := single_le_sum (f:=fun y => ((common G u y).card-1)*((common G u y).card-2))
    (fun _ _ => Nat.zero_le _) hz
  have bz := single_le_sum (f:=fun y => (common G u y).card-1) (fun _ _ => Nat.zero_le _) hz
  rw [repeatSum] at bz
  rw [hz3] at defz bz
  have hh := regular_account C hu
  have cost : (∑ x∈U G u,(pathLoss G u x-extraPaths G u x))+(∑ x∈U G u,extraPaths G u x)=
      ∑ x∈U G u,pathLoss G u x := by
    rw [←sum_add_distrib]; exact sum_congr rfl fun _ hx => Nat.sub_add_cancel (loss_ge_extra C hu hx)
  have eq : repeatsAt G u=2 := by omega
  refine ⟨eq,?_⟩
  have per (x : V) (hx : x∈(U G u).filter (fun x => ¬G.Adj x z)) : baseLoss (G:=G) u x≤pathLoss G u x-extraPaths G u x := by
    obtain ⟨hx,na⟩ := mem_filter.mp hx
    have nilq : extraPaths G u x=0 := by
      apply sum_eq_zero
      intro y hy
      obtain ⟨hy,ha⟩ := (H35c.mem_nbr G).mp hy
      have neq : y≠z := fun e => na (e ▸ ha)
      have h := twinSum (fun t => (common G u t).card-1) hy hz neq
      rw [repeatSum,hz3,eq] at h
      omega
    rw [nilq,Nat.sub_zero]; exact base_below C hx nilq
  have le := (sum_le_sum per).trans (sum_le_sum_of_subset (filter_subset _ _))
  omega
end H127
#print axioms H127.triple_budget
