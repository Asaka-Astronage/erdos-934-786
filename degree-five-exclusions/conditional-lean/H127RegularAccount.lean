import H127Diameter
open Finset SimpleGraph
open scoped BigOperators
open private H35c.count_active H35c.second_card_le_cross from H35_131c
namespace H127
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
lemma exact_path_count (hf : Admissible G) (hd : ∀ v,G.degree v≤5) (u : V)
    (h5 : ∀ x∈U G u,G.degree x=5) :
    2*(∑ x∈U G u,pathLoss G u x)+arcOverlap G u+(A G u).card*arcs G (U G u) (U G u)
      = 12*(U G u).card+8*(∑ x∈U G u,extraPaths G u x) := by
  have hs := sum_congr (s₁:=U G u) rfl (fun x hx => path_loss_eq G hd hx (h5 x hx))
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← mul_sum] at hs
  have ho := overlap_identity G hf u
  have hcomm : (∑ x∈U G u,inside G u x * directionCount G u x) = ∑ x∈U G u,directionCount G u x * inside G u x :=
    sum_congr rfl fun _ _ => Nat.mul_comm ..
  rw [hcomm] at ho
  omega

theorem regular_account (C : EdgeCase G true) {u : V} (hu : u∈live G) :
    2*(∑ x∈U G u,pathLoss G u x)+arcOverlap G u+5*arcs G (B G u) (B G u)+38*repeatsAt G u
      =62+8*(∑ x∈U G u,extraPaths G u x) := by
  have deg (v : V) (hv : v∈live G) := (budgets130 G C.far C.deg C.edges C.size hv).1
  have d0 (s : Finset V) (h : s⊆live G) : deficitOn G s=0 := sum_eq_zero fun x hx => by simp [deg x (h hx)]
  have d := budgets130 G C.far C.deg C.edges C.size hu
  have a : (A G u).card=5 := d.1
  have fs := firstSlots G C.deg u
  rw [a,d.2.1,d0 _ (first_live G u)] at fs
  have dh := internalDegreeSums G C.deg u
  have db := secondDegreeSums G C.deg u
  rw [d0 _ (outer_live G u)] at dh
  rw [d0 _ (second_live G u)] at db
  have size := H35c.count_active G hu
  change (live G).card=1+(A G u).card+(B G u).card+(U G u).card at size
  rw [C.size,a] at size
  norm_num at size
  have le : (B G u).card≤arcs G (B G u) (A G u) := H35c.second_card_le_cross G u
  have bound := exact_path_count C.far C.deg u (fun x hx => deg x (outer_live G u hx))
  rw [a] at bound
  unfold repeatsAt at *
  omega

end H127
#print axioms H127.regular_account
