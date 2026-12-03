import H127QLocal
open Finset SimpleGraph
open scoped BigOperators
open private H35c.mem_nbr H35c.cross H35c.nbr from H35_131c
namespace H127Q
open H127 H127A H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (C : Context G u) (D : Naming G u)

lemma count_neighbors (S : Finset V) (x : V) :
    (∑ z∈S,(decide (G.Adj x z)).toNat)=(nb G S x).card := by
  change _=(S.filter (G.Adj x)).card
  rw [card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro z _; by_cases h : G.Adj x z <;> simp [h]

lemma direct_eq (x y : Nat) : directed (real D) x y=decide (G.Adj (atPoint D x) (atPoint D y)) := by
  rcases le_total x y with h|h
  · simp [directed,real,min_eq_left h,max_eq_right h]
  · simp [directed,real,min_eq_right h,max_eq_left h,adj_comm]

lemma link_cap (x : Nat) (j : Group) : (real D).link x j≤(real D).n j :=
  card_le_card (filter_subset _ _)

include C
lemma special_inside (I x : Nat) (hx : x∈picks (key D I)) : inside G u (atPoint D x)=5-deg (key D I) x := by
  have ho := in_special_out D _ (atPoint_mem D hx)
  have h := outer_degree C ho
  rw [degree_at C D I x hx]
  change _=5-total (pointCode D _)
  rw [point_total C D ho]; omega

lemma each_inside (I x : Nat) (hx : x∈picks (key D I)) : degEx (key D I) (real D) x=5-deg (key D I) x := by
  rw [←special_inside C D I x hx]
  let v := atPoint D x
  have he := split_sum C D I (fun z => (decide (G.Adj v z)).toNat)
  rw [count_neighbors (G:=G)] at he
  unfold degEx
  rw [group_sum]
  have hcount : (((picks (key D I)).filter (· != x)).countP (directed (real D) x))=
      ((picks (key D I)).map (fun y => (decide (G.Adj v (atPoint D y))).toNat)).sum := by
    rw [List.countP_filter]
    have hh : (fun y => directed (real D) x y && (y != x))=(fun y => decide (G.Adj v (atPoint D y))) := by
      funext y; rw [direct_eq]
      by_cases hn : y=x <;> simp [hn,v]
    rw [hh,count_to_sum]
  rw [hcount]
  simpa only [count_neighbors,real,inside,v] using he.symm

lemma normal_inside {j : Group} {z : V} (hz : z∈normalSet D j) : inside G u z=3 := by
  obtain ⟨ho,ht⟩ := mem_filter.mp hz
  have he := point_total C D ho
  rw [ht,(normal_facts j).2.1] at he
  have hd := outer_degree C ho; omega

lemma group_flow (I : Nat) (j : Group) :
    inCount (key D I) (real D) j+(real D).paired (baseGroup j)=3*(real D).n j := by
  have he := split_sum C D I (fun z => (nb G (normalSet D j) z).card)
  have hn : arcs G (U G u) (normalSet D j)=3*(real D).n j := by
    rw [arcs_flip]
    change (∑ z∈normalSet D j,inside G u z)=3*(normalSet D j).card
    rw [sum_congr rfl (fun z hz => normal_inside C D hz)]
    simp [Nat.mul_comm]
  have ht : (∑ k:Group, arcs G (normalSet D k) (normalSet D j))=(real D).paired (baseGroup j) := by
    rw [sum_eq_single (opp j),pair_true C D,arcs_flip]
    · intro k _ hne
      apply sum_eq_zero
      intro z hz
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hw,ha⟩ := (H35c.mem_nbr G).mp hw
      exact hne (onlyOpp C D hw hz ha.symm)
    · simp
  change arcs G (U G u) (normalSet D j)=inCount (key D I) (real D) j+∑ k:Group,arcs G (normalSet D k) (normalSet D j) at he
  rw [←ht,←he,hn]

lemma pair_bound (j : Group) : (real D).paired (baseGroup j)≤(real D).n j*(real D).n (opp j) := by
  rw [pair_true C D]
  exact (sum_le_card_nsmul (normalSet D j) _ (normalSet D (opp j)).card
    (fun _ _ => card_le_card (filter_subset _ _))).trans_eq (by simp [real])

lemma sorts (I : Nat) {x : Nat} (hx : x∈picks (key D I)) (hp : 0<x)
    (hd : deg (key D I) (x-1)=deg (key D I) x) : ((real D).vec (x-1)).val≤((real D).vec x).val := by
  have hprev : x-1∈picks (key D I) := by simp [picks] at hx ⊢; omega
  rw [degree_at C D _ _ hprev,degree_at C D _ _ hx] at hd
  have hh : (specials D).Pairwise (fun a b => total (pointCode D a)=total (pointCode D b) →
      (pointCode D a).val≤(pointCode D b).val) := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro j _
      suffices hs : (part D j).Pairwise (fun a b => decide ((pointCode D a).val≤(pointCode D b).val)=true) by
        exact hs.imp (S:=fun a b => total (pointCode D a)=total (pointCode D b) →
          (pointCode D a).val≤(pointCode D b).val) (fun h _ => of_decide_eq_true h)
      apply List.pairwise_mergeSort
      · intro a b c h1 h2; exact decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2))
      · intro a b; simp only [Bool.or_eq_true,decide_eq_true_eq]; exact le_total _ _
    · apply (List.nodup_finRange 6).imp
      intro j k hne a ha b hb hsame
      obtain ⟨hao,haj⟩ := (part_mem D j a).mp ha
      obtain ⟨hbo,hbk⟩ := (part_mem D k b).mp hb
      have h1 := (class_facts _ (point_bound C D hao)).1
      have h2 := (class_facts _ (point_bound C D hbo)).1
      rw [haj] at h1; rw [hbk] at h2
      have nat_eq (r : Fin 6) : classParents r.castSucc=r.val := by fin_cases r <;> rfl
      rw [nat_eq] at h1 h2
      exact (hne (Fin.ext (h1.trans (hsame.trans h2.symm)))).elim
  have hi : x<(specials D).length := by simpa [picks,size_key] using hx
  have hj : x-1<(specials D).length := by omega
  simpa [real,atPoint,hi,hj] using
    (List.pairwise_iff_getElem.mp hh (x-1) x hj hi (by omega) (by simpa [real,atPoint,hi,hj] using hd))

theorem real_witness (I : Nat) (hi : 2*I=arcs G (B G u) (B G u)) : Witness (key D I) (real D) := by
  refine ⟨?_,n_cap C D I,fun _ hx hp hd => sorts C D I hx hp hd,n_pop C D I,n_loss C D I hi,?_,
    n_rep C D I,?_,each_inside C D I,?_,fun x _ j => link_cap D x j,?_,?_,pair_bound C D,group_flow C D I⟩
  · intro x hx
    obtain ⟨j,ho,hj⟩ := (in_special D _).mp (atPoint_mem D hx)
    have h := (class_facts _ (point_bound C D ho)).2.2.1 j hj
    have he := (class_facts _ (point_bound C D ho)).1
    rw [hj] at he
    have hv : classParents j.castSucc=j.val := by fin_cases j <;> rfl
    unfold eligible
    rw [degree_at C D I x hx]
    change pointCode D _∈vals (total (pointCode D _))
    rw [←he,hv]; exact h
  · intro i; rw [n_loads C D I]
    have h1 := branch_degrees C D i
    have h2 := branch_debt C D i
    change 16-I≤_ ∧ _≤16; constructor <;> omega
  · intro x hx j
    rw [←special_inside C D I x hx]
    apply card_le_card
    exact fun z hz => (H35c.mem_nbr G).mpr ⟨normal_out D j ((H35c.mem_nbr G).mp hz).1,((H35c.mem_nbr G).mp hz).2⟩
  · intro x hx y hy _ ha i
    rw [direct_eq] at ha
    exact cross_dirs C D (in_special_out D _ (atPoint_mem D hx)) (in_special_out D _ (atPoint_mem D hy)) (of_decide_eq_true ha) i
  · intro x hx j hl i hn
    obtain ⟨y,hy⟩ := card_pos.mp hl
    obtain ⟨hy,ha⟩ := (H35c.mem_nbr G).mp hy
    have hh := cross_dirs C D (in_special_out D _ (atPoint_mem D hx)) (normal_out D j hy) ha i
    rw [(mem_filter.mp hy).2,normal_coord] at hh
    simpa [hn,real] using hh
  · intro j
    have hd := group_flow C D I j
    have hn := n_cap C D I j
    omega
end H127Q
#print axioms H127Q.real_witness
