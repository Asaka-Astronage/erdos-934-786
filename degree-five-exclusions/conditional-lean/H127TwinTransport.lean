import H127Shade
import H127TwinModel

open Finset SimpleGraph
open scoped BigOperators
open private H35c.active_mem H35c.adj_active H35c.mem_nbr H35c.nbr H35c.directions
  H35c.directions_cover H35c.outer_degree H35c.degree_product H35c.cross from H35_131c
namespace H127Number
open H127 H127Twin H127SAT H127Fine
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {s0 : Shape} (e0 : Id s0 ≃ ↥(live G))

lemma named_sum (L : List (Id s0)) (hl : L.Nodup) (S : Finset V) (hsub : S ⊆ live G)
    (hm : ∀ x, x∈L ↔ vertex G e0 x∈S) (f : Id s0 → Nat) (g : V → Nat)
    (he : ∀ x ∈ L, f x = g (vertex G e0 x)) : (L.map f).sum=∑ z∈S,g z := by
  classical
  rw [← List.sum_toFinset f hl]
  apply sum_bij (fun x _ => vertex G e0 x)
  · exact fun x hx => (hm x).mp (List.mem_toFinset.mp hx)
  · exact fun _ _ _ _ h => v_inj G e0 h
  · intro z hz
    obtain ⟨x,rfl⟩ := names G e0 (hsub hz)
    exact ⟨x,List.mem_toFinset.mpr ((hm x).mpr hz),rfl⟩
  · exact fun x hx => he x (List.mem_toFinset.mp hx)

lemma named_rep (x : Id s0) : repN (matrix G e0) x ≤ repeatsAt G (vertex G e0 x) := by
  classical
  let z := vertex G e0 x
  let F := fun w => if w∈B G z then (common G z w).card-1 else 0
  have bound (i : Id s0) : rep (matrix G e0) x i ≤ F (vertex G e0 i) := by
    unfold rep
    split
    · exact Nat.zero_le _
    next h =>
      have hn : z≠vertex G e0 i := fun he => h (.inl (v_inj G e0 he))
      have hna : ¬G.Adj z (vertex G e0 i) := fun he => h (.inr ((matrix_true ..).mpr he))
      rw [named_common]
      change min 3 ((common G z (vertex G e0 i)).card-1) ≤ _
      by_cases hb : vertex G e0 i ∈ B G z
      · simpa [F,hb] using min_le_right 3 ((common G z (vertex G e0 i)).card-1)
      · have hc : common G z (vertex G e0 i)=∅ := not_nonempty_iff_eq_empty.mp
          (fun hc => hb ((mem_B G).mpr ⟨hn,hna,hc⟩))
        simp [F,hb,hc]
  calc
    _ ≤ ((sites s0).map fun i => F (vertex G e0 i)).sum := List.sum_le_sum fun i _ => bound i
    _ = ∑ w∈live G,F w := named_sum G e0 _ (List.nodup_finRange _) _ (Subset.rfl)
      (fun i => ⟨fun _ => v_mem G e0 i,fun _ => List.mem_finRange _⟩) _ _ (fun _ _ => rfl)
    _ = _ := by
      unfold F
      rw [← sum_filter]
      have he : (live G).filter (fun v => v∈B G z)=B G z := by
        ext v; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨second_live G z h,h⟩⟩
      rw [he,repeatSum]

variable {G} {R : Roots G} (X : Arms R) {p : Chart} (e : Ix p ≃ ↥(live G))
variable (name : ∀ i, shade X (vertex G e i)=color p i) (hk : p.matched=X.k)
include name hk

lemma named_outer (s : Side) (i : Ix p) : i∈outer p s ↔ vertex G e i∈U G (R.point s) := by
  simp [outer,select,sites,← name,hk,X.outer_shade _ (v_mem G e i)]

lemma named_second (s : Side) (i : Ix p) : i∈H127Twin.second p s ↔ vertex G e i∈B G (R.point s) := by
  simp [H127Twin.second,select,sites,← name,hk,X.second_shade]

lemma named_branch (s : Side) (i : Arm) (x : Ix p) :
    x∈branches p s i ↔ vertex G e x ∈ nb G (B G (R.point s)) (tip X s i) := by
  simp [branches,select,sites,← name,hk,X.branch_shade]

lemma named_parents (s : Side) (x : Ix p) : arity (matrix G e) s x=parents G (R.point s) (vertex G e x) := by
  unfold arity H127Twin.second select
  rw [List.countP_filter]
  apply named_count G e
  · intro v hv; exact H35c.adj_active G ((H35c.mem_nbr G).mp hv).2.symm
  · intro v
    simp only [Bool.and_eq_true,matrix_true,← name,hk,X.second_shade,nb,H35c.mem_nbr,and_comm]

lemma named_dir (s : Side) (x : Ix p) (i : Arm) : vec (matrix G e) s x i=true ↔ tip X s i∈dirs G (R.point s) (vertex G e x) := by
  unfold vec
  rw [List.any_eq_true]
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨hz,hiz⟩ := (H35c.mem_nbr G).mp ((named_branch X e name hk s i z).mp hz)
    exact H35c.in_dir G (X.arm s i).property hz hiz ((matrix_true ..).mp he)
  · intro h
    obtain ⟨z,hz,hi⟩ := mem_biUnion.mp h
    obtain ⟨hz,hxz⟩ := (H35c.mem_nbr G).mp hz
    obtain ⟨j,rfl⟩ := names G e (second_live G _ hz)
    exact ⟨j,(named_branch X e name hk s i j).mpr ((H35c.mem_nbr G).mpr ⟨hz,((H35c.mem_nbr G).mp hi).2.symm⟩),
      (matrix_true ..).mpr hxz⟩

lemma named_dirCount (s : Side) (x : Ix p) : dirCount (matrix G e) s x=directionCount G (R.point s) (vertex G e x) := by
  unfold dirCount
  rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  apply card_bij (fun i _ => tip X s i)
  · intro i hi
    exact (named_dir X e name hk s x i).mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
  · exact fun i _ j _ he => (X.arm s).injective (Subtype.ext he)
  · intro v hv
    obtain ⟨i,hi⟩ := (X.arm s).surjective ⟨v,H35c.dir_subset G _ _ hv⟩
    have he : tip X s i=v := congrArg Subtype.val hi
    exact ⟨i,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _,(named_dir X e name hk s x i).mpr (he ▸ hv)⟩),he⟩

omit name hk in
lemma cost_eq (hd : ∀ v, G.degree v≤5) (hmin : ∀ v∈live G, 4≤G.degree v) {u v : V} (C : CleanRoot G u)
    (hv : v∈U G u) : cost (G.degree v) (parents G u v) (directionCount G u v)=H127.loss G u v := by
  have h4 := hmin v (outer_live G u hv)
  have h5 := hd v
  have hab := H35c.outer_degree G hv
  change parents G u v+inside G u v=G.degree v at hab
  have ht := directions_le G C v
  have hp := H35c.degree_product (by omega : 3≤G.degree v) h5 hab
  have hl := loss_eq G hd hmin C hv
  have hh := congrArg (· * inside G u v) (Nat.sub_add_cancel ht)
  rw [Nat.add_mul] at hh
  unfold cost
  rw [show G.degree v - parents G u v = inside G u v by omega]
  omega

end H127Number
