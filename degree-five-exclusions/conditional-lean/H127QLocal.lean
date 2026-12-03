import H127QGroups
open Finset SimpleGraph
open scoped BigOperators
open private H35c.mem_nbr H35c.nbr H35c.cross H35c.directions_cover from H35_131c
namespace H127Q
open H127 H127A H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (C : Context G u) (D : Naming G u)
lemma group_sum (f : Group→Nat) : (groups.map f).sum=∑ j:Group,f j := by
  unfold groups
  rw [←List.sum_toFinset f (List.nodup_finRange 6)]
  simp [groups]
lemma normal_facts : ∀ j,charge (normal j)=0 ∧ total (normal j)=2 ∧
    (∀ i,coord (normal j) i-1=0) ∧ ∃ i,i∈pairAt j := by decide +kernel
lemma normal_base : ∀ j : Group,baseGroup j=j ∨ baseGroup j=opp j := by decide +kernel
lemma opp_opp : ∀ j : Group,opp (opp j)=j := by decide +kernel
lemma normal_disjoint (j k : Group) (hn : j≠k) : Disjoint (normalSet D j) (normalSet D k) := by
  apply Finset.disjoint_left.mpr
  intro x hj hk
  exact hn (normal_unique (((mem_filter.mp hj).2).symm.trans ((mem_filter.mp hk).2)))
include C
lemma weighted_sum (I : Nat) (f : Code→Nat) :
    (∑ x∈U G u,f (pointCode D x)) =
    ((picks (key D I)).map (fun x => f ((real D).vec x))).sum+
      (groups.map (fun j => (real D).n j*f (normal j))).sum := by
  rw [group_sum,split_sum C D I (fun x => f (pointCode D x))]
  congr 1
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ x∈normalSet D j,f (normal j) := sum_congr rfl (fun x hx => congrArg f (mem_filter.mp hx).2)
    _ = _ := by simp [real]

lemma n_pop (I : Nat) : (groups.map (real D).n).sum=30-(key D I).slots.length := by
  have h := weighted_sum C D I (fun _ => 1)
  have hh : 30=(key D I).slots.length+(groups.map (real D).n).sum := by
    simpa only [sum_const, Nat.nsmul_eq_mul, Nat.mul_one, outer_size C,List.map_const',List.sum_replicate,List.length_range,picks] using h
  omega

lemma n_loss (I : Nat) (hi : 2*I=arcs G (B G u) (B G u)) :
    ((picks (key D I)).map (fun x => charge ((real D).vec x))).sum≤8-4*I := by
  have h := weighted_sum C D I charge
  simp only [(normal_facts _).1,Nat.mul_zero,List.map_const',List.sum_replicate,Nat.mul_zero,Nat.add_zero] at h
  have he := sum_congr (s₁:=U G u) rfl (fun x hx => point_charge C D hx)
  have hd := census_loss C
  omega

lemma n_rep (I : Nat) (i : Axis) : ((picks (key D I)).map (fun x => coord ((real D).vec x) i-1)).sum≤2 := by
  have h := weighted_sum C D I (fun v => coord v i-1)
  have he := sum_congr (s₁:=U G u) rfl (fun x hx =>
    show coord (pointCode D x) i-1=counts D x i-1 by rw [valid_point C D hx])
  have hh := repeated_dir C D i
  omega

lemma n_loads (I : Nat) (i : Axis) : loadEx (key D I) (real D) i+loadNorm (real D) i=arcs G (kids D i) (U G u) := by
  have h := weighted_sum C D I (coord · i)
  have he := sum_congr (s₁:=U G u) rfl (fun x hx => congrFun (valid_point C D hx) i)
  have hn : loadNorm (real D) i=(groups.map (fun j => (real D).n j*coord (normal j) i)).sum := by
    unfold loadNorm
    induction groups with
    | nil => simp
    | cons j js ih =>
      by_cases hj : i∈pairAt j <;> simp only [List.filter_cons,List.map_cons,List.sum_cons,normal_coord] at * <;> simp [hj,ih]
  rw [←branch_total D i,←he,h,hn]; rfl

lemma n_cap (I : Nat) (j : Group) : (real D).n j≤16 := by
  obtain ⟨i,hi⟩ := (normal_facts j).2.2.2
  have hh := n_loads C D I i
  have hb := branch_degrees C D i
  have hl : (real D).n j≤loadNorm (real D) i := by
    unfold loadNorm
    apply List.single_le_sum (fun x _ => Nat.zero_le x)
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,by simpa using hi⟩,rfl⟩
  omega

lemma cross_dirs {x y : V} (hx : x∈U G u) (hy : y∈U G u) (ha : G.Adj x y) (i : Axis) :
    0<coord (pointCode D x) i ∨ 0<coord (pointCode D y) i := by
  rw [valid_point C D hx,valid_point C D hy]
  have hh : dirs G u x∪dirs G u y=A G u := H35c.directions_cover G C.candidate.far hx hy ha
  have hm := mem_union.mp (hh.symm ▸ (D i).property : (D i).val∈dirs G u x∪dirs G u y)
  exact hm.imp (branch_presence (D i).property).mpr (branch_presence (D i).property).mpr

lemma onlyOpp {x y : V} {j k : Group} (hx : x∈normalSet D j) (hy : y∈normalSet D k)
    (ha : G.Adj x y) : k=opp j := by
  apply (pair_complement j k).mp
  intro i
  have h := cross_dirs C D (mem_filter.mp hx).1 (mem_filter.mp hy).1 ha i
  rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2,normal_coord,normal_coord] at h
  by_cases h1 : i∈pairAt j <;> by_cases h2 : i∈pairAt k <;> simp_all

lemma pair_true (j : Group) : (real D).paired (baseGroup j)=arcs G (normalSet D j) (normalSet D (opp j)) := by
  rcases normal_base j with he|he
  · rw [he]; rfl
  · rw [he]; change arcs G _ (normalSet D (opp (opp j)))=_; rw [opp_opp,arcs_flip]

end H127Q
