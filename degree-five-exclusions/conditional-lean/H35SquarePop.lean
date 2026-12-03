import H35SquareTags
import H35SquareExtra
namespace H35SquareGraph.Root
open H35 H35Chart H35Enum H35Sq H35Label Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (R : Root G u)

theorem extra_pop (H : Hyp G u) {t : Nat} (ht : 20≤t) (hu : t<24) : R.count t=extraPop R.base t := by
  by_cases h : t<23
  · rw [extraPop,if_pos h,count,show t=20+(t-20) by omega,R.sp_fiber H _ (by omega),card_singleton]
  · obtain rfl : t=23 := by omega
    exact R.ab_count H

theorem sum_parts (H : Hyp G u) (f : Nat → Nat) :
    (∑ x∈outer G u,f (R.tag x))=(numbers.map (fun q => R.count q*f q + R.count (10+q)*f (10+q))).sum+exSum R.base f := by
  rw [Frame.sum_by_tag _ _ 24 (fun _ hx => R.bound H hx)]
  change (∑ t∈range 24,R.count t*f t)=_
  rw [show 24=20+4 by decide,sum_range_add,show 20=10+10 by decide,sum_range_add,← sum_add_distrib]
  unfold numbers exSum
  rw [← List.sum_toFinset _ List.nodup_range,← List.sum_toFinset _ List.nodup_range]
  apply congrArg₂ (·+·) rfl
  apply sum_congr rfl; intro i hi
  change i∈range 4 at hi; have := mem_range.mp hi
  rw [R.extra_pop H (by omega) (by omega)]

theorem regular_values : ∀ (q : Fin 10) (v : Fin 5),
    pa (ordinary q)=2 ∧ pa (ordinary (10+q.val))=3 ∧
    pathVec (ordinary q) v.val=(hasDir q v.val).toNat ∧
    pathVec (ordinary (10+q.val)) v.val=(!hasDir q v.val).toNat := by decide +kernel

theorem pop_total (H : Hyp G u) :
    (numbers.map R.count).sum=H35Sq.sumK R.base ∧ H35Sq.sumK R.base≤12 := by
  let U := outer G u
  let b := R.base
  let k := (numbers.map R.count).sum
  let l := (numbers.map (fun q => R.count (10+q))).sum
  have h := List.all_eq_true.mp sums_checked b (R.base_mem H)
  have hs := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  obtain ⟨he,h12⟩ := Bool.and_eq_true_iff.mp hs
  have he' := beq_iff_eq.mp he
  have ht := root_counts G H.near H.max_degree H.edges H.reg
  have hb := (square_budget G H.near H.max_degree H.edges R.square)
  have hcard : U.card=29 := by have := ht.2.1; rw [hb.excess] at this; exact this
  have hsize := R.sum_parts H (fun _ => 1)
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one,List.sum_map_add] at hsize
  change U.card=k+l+exSum b _ at hsize
  have hw (x : V) (hx : x∈U) := R.weight_at H hx
  have hsum : (∑ x∈U,H35Sq.weight b (R.tag x))=76 := by
    rw [sum_congr rfl (fun x hx => (hw x hx).trans (R.weight_eq H hx)),sum_add_distrib,← card_filter]
    have hfilter : U.filter (·∈R.X)=R.X := by ext x; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨R.x_outer h,h⟩⟩
    rw [hfilter,show R.X.card=3 from hb.special_card]
    have hp := ht.2.2.1
    rw [hb.excess,H.pentagon] at hp
    change cross G U (secondLayer G u)+3=76
    change cross G U (secondLayer G u)+5*1+2*1=80 at hp
    omega
  have hdist := R.sum_parts H (H35Sq.weight b)
  change (∑ x∈U,H35Sq.weight b (R.tag x))=_ at hdist
  rw [hsum] at hdist
  have hsimp (q : Nat) (hq : q∈numbers) : H35Sq.weight b q=2 ∧ H35Sq.weight b (10+q)=3 := by
    have hq' := List.mem_range.mp hq
    have hv := regular_values ⟨q,hq'⟩ 0
    simp [H35Sq.weight,description,show q<20 by omega,show 10+q<20 by omega,
      H35Sq.special,show ¬20≤q by omega,show ¬20≤10+q by omega,hv.1,hv.2.1]
  rw [List.map_congr_left (g:=fun q => R.count q*2+R.count (10+q)*3)
    (fun q hq => by rw [(hsimp q hq).1,(hsimp q hq).2]),List.sum_map_add] at hdist
  have mulsum (f : Nat → Nat) (n : Nat) : (numbers.map (fun q => f q*n)).sum=(numbers.map f).sum*n := by
    unfold numbers
    rw [← List.sum_toFinset _ List.nodup_range,← List.sum_toFinset _ List.nodup_range,sum_mul]
  rw [mulsum,mulsum] at hdist
  change 76=k*2+l*3+exSum b _ at hdist
  exact ⟨by change k=H35Sq.sumK b; omega,of_decide_eq_true h12⟩

theorem path_total (H : Hyp G u) (v : Fin 5) :
    (numbers.map (fun q => if hasDir q v.val then R.count q else R.count (10+q))).sum+R.inc v+
      extras R.base v.val=(if v.val<2 then 15 else 16) := by
  let f := fun t => pathVec (description R.base t) v.val
  have h := R.total_paths H v
  rw [sum_congr rfl (fun x hx => R.paths_at H hx v),R.sum_parts H f] at h
  have hq (q : Nat) (hq : q∈numbers) : R.count q*f q+R.count (10+q)*f (10+q)=(if hasDir q v.val then R.count q else R.count (10+q)) := by
    have hq' := List.mem_range.mp hq
    have hv := (regular_values ⟨q,hq'⟩ v).2.2
    change pathVec (ordinary q) v.val=_ ∧ pathVec (ordinary (10+q)) v.val=_ at hv
    by_cases h : hasDir q v.val=true <;> simp [f,description,show q<20 by omega,show 10+q<20 by omega,hv.1,hv.2,h]
  rw [List.map_congr_left hq] at h
  have hc := List.all_eq_true.mp sums_checked _ (R.base_mem H)
  have he := beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2 v.val (List.mem_range.mpr v.isLt))
  change exSum R.base f=extras R.base v.val at he
  omega
end
end H35SquareGraph.Root
