import H127BalanceEncoding
import H127RegularAccount
import H127D3Bridge
open Finset SimpleGraph
namespace H127Edge
open H127 H127Number H127Circuit H127SAT H127Fine H127Twin H35Gadgets
variable {p : Frame} {m : Matrix p.shape} (P : Fits p m)
include P
lemma charge_value (s : Bool) :
    (actualCharge p (arc p) s).countP (val (assignment m)) =
      (first p s).length*innerN (m:=m) s + ((outer p s).map (rawLoss (m:=m) s)).sum + overlapN (m:=m) s := by
  let a := arc p
  let A := first p s
  let inn := (pairs (second p s)).map fun (x,y) => a x y
  let d := fun x i => any ((branch p s i).map (a x))
  let g := assignment m
  have hi : inn.countP (val g)=innerN (m:=m) s := by simp [inn,a,g,innerN,List.countP_map,Function.comp_def,eval_edge P]
  have hd (x i) : val g (d x i)=rawDir (m:=m) s x i := eval_dir P s x i
  have ha (x y) : val g (a x y)=m x y := eval_edge P x y
  have hp (z : Ix p × Ix p) : (A.map fun i => conj (a z.1 z.2) (conj (d z.1 i) (d z.2 i))).countP (val g) =
      if m z.1 z.2 then A.countP (fun i => rawDir (m:=m) s z.1 i && rawDir (m:=m) s z.2 i) else 0 := by
    rw [List.countP_map]; cases hh : m z.1 z.2 <;> simp [Function.comp_def,ha,hd,hh]
  have hv : ((List.replicate A.length inn).flatten).countP (val g)=A.length * innerN (m:=m) s := by
    induction A.length with
    | zero => simp
    | succ k ih => simp [List.replicate_succ,ih,hi,Nat.succ_mul,Nat.add_comm]
  simp only [actualCharge,read_table_fn,List.countP_append]
  change _ + _ + ((pairs (outer p s)).flatMap (fun z => A.map (fun i => conj (a z.1 z.2) (conj (d z.1 i) (d z.2 i))))).countP (val g)=_
  rw [hv,countP_flat,countP_flat]
  simp only [hp,path_value P]
  rfl

lemma extra_value (s : Bool) :
    (actualExtra p (arc p) s).countP (val (assignment m))=((outer p s).map (rawExtra (m:=m) s)).sum := by
  simp only [actualExtra,countP_flat,List.countP_replicate,eval_edge P,rawExtra]
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit P
lemma balance_sound (C : EdgeCase G true) {R : EdgeRoot G true} (X : EdgeName R) (M : Matches X p)
    (e : Ix p ≃ ↥(live G)) (hn : ∀ i,tint X (vertex G e i)=label p i) (Q : Fits p (matrix G e)) (s : Bool) :
    ∀ c∈balanceRows p s,clauseTrue (Node.read (assignment (matrix G e))) c := by
  let u := R.pt s
  let m := matrix G e
  have qi : ((outer p s).map (rawExtra (m:=m) s)).sum=∑ x∈U G u,extraPaths G u x :=
    named_sum G e _ (select_unique _) _ (outer_live G u) (in_outer X e hn s) _ _ fun x _ => extra_named X C M e hn s x
  have li : ((outer p s).map (rawLoss (m:=m) s)).sum=∑ x∈U G u,pathLoss G u x :=
    named_sum G e _ (select_unique _) _ (outer_live G _) (in_outer X e hn s) _ _ fun x hx =>
      loss_named X C M e hn s x hx (R.high_outer s ((in_outer X e hn ..).mp hx))
  have ii : 2*innerN (m:=m) s=arcs G (B G u) (B G u) :=
    named_inner G e _ (select_unique _) _ (second_live G _) (in_second X e hn s)
  have deg : (first p s).length=5 := (length_first X e hn s).trans (show (A G u).card=5 from R.degree s)
  have eqn := regular_account C (R.pt_live s)
  rw [←qi,←li,←ii,←overlap_named X C M e hn,←M.excess_eq X s] at eqn
  intro c hc
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
  simp only [read_table_fn,row_iff,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,val_neg,
    val_equalCount,extra_value Q,Bool.not_eq_true',decide_eq_false_iff_not]
  by_cases h : ((outer p s).map (rawExtra (m:=m) s)).sum=j
  · right
    have hle : 19*excess p s≤31+4*j := by omega
    simp only [hle,ite_true,val_equalCount,charge_value Q,deg,decide_eq_true_eq]
    omega
  · left; omega

end H127Edge
#print axioms H127Edge.balance_sound
