import H127TripleEncoding
import H127TripleBudget
import H127SigModel
open Finset SimpleGraph
open scoped BigOperators
open private H35c.near H35c.outer_spec H35c.mem_nbr from H35_131c
namespace H127Edge
open H127 H127Number H127Circuit H127SAT H127Twin H127Fine H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {p : Frame} (e : Ix p ≃ ↥(live G)) (P : Fits p (matrix G e))

lemma is_outer_named (u x : Ix p) :
    x≠u ∧ isNear (matrix G e) u x≠true ↔ vertex G e x∈U G (vertex G e u) := by
  constructor
  · rintro ⟨ne,far⟩
    refine mem_filter.mpr ⟨v_mem G e x,le_of_not_gt (fun h => ?_)⟩
    rcases H35c.near G h with eq|ha|⟨w,hw,hx⟩
    · exact ne (v_inj G e eq.symm)
    · exact far ((named_near G e ..).mpr (.inl ha))
    · exact far ((named_near G e ..).mpr (.inr ⟨w,(H35c.mem_nbr G).mpr ⟨(mem_A G).mpr hw,hx.symm⟩⟩))
  · intro h
    obtain ⟨ne,na,nw⟩ := H35c.outer_spec G h
    refine ⟨fun eq => ne (congrArg (vertex G e) eq),fun near => ?_⟩
    rcases (named_near G e ..).mp near with ha|⟨w,hw⟩
    · exact na ha
    · obtain ⟨h1,h2⟩ := (H35c.mem_nbr G).mp hw
      exact nw w ((mem_A G).mp h1) h2.symm
include P
lemma secondBit_val (u y : Ix p) : val (assignment (matrix G e))
    (secondBit (p:=p) (arc p) (nearBit p.shape (arc p)) u y)=atTwo (matrix G e) u y := by
  by_cases h : u=y <;> simp [secondBit,h,atTwo,eval_edge P,eval_near P]
omit P in
lemma val_base_cost (g : Nat→Bool) (bs : List Wire) (n : Nat) (h : bs.countP (val g)=n) (le : n≤5) :
    (baseCost bs).countP (val g)=6-n*(5-n) := by
  interval_cases n <;> simp [baseCost,List.countP_replicate,h]
lemma triple_pay_le (C : EdgeCase G true) (u z : Ix p) (hz : vertex G e z∈B G (vertex G e u))
    (tr : 3≤(common G (vertex G e u) (vertex G e z)).card) :
    (triplePay p (arc p) (nearBit p.shape (arc p)) u z).countP (val (assignment (matrix G e)))≤5 := by
  let m := matrix G e
  let g := assignment m
  let a := arc p
  let b := secondBit (p:=p) a (nearBit p.shape a) u
  let elig := fun x : Ix p => if x=u then Lit.fixed false else conj (nearBit p.shape a u x).neg (a x z).neg
  let bs := fun x => (sites p.shape).map (fun y => conj (a x y) (b y))
  let S := (U G (vertex G e u)).filter (fun x => ¬G.Adj x (vertex G e z))
  have hb (i) : val g (b i)=atTwo m u i := secondBit_val e P u i
  have ha (x y) : val g (a x y)=m x y := eval_edge P x y
  have el (x : Ix p) : val g (elig x)=true ↔ vertex G e x∈S := by
    rw [show vertex G e x∈S ↔ (x≠u ∧ isNear m u x≠true) ∧ ¬G.Adj (vertex G e x) (vertex G e z) by
      simp only [S,mem_filter,is_outer_named e,m]]
    by_cases he : x=u <;> simp [elig,he,g,a,eval_near P,eval_edge P,m,matrix]
  have bc (x) : (bs x).countP (val g)=parents G (vertex G e u) (vertex G e x) := by
    rw [show (bs x).countP (val g)=(sites p.shape).countP (fun y => m x y && atTwo m u y) by
      simp only [bs,List.countP_map,Function.comp_def,val_conj,ha,hb]]
    exact named_count G e _ _ (fun y hy => second_live G _ ((H35c.mem_nbr G).mp hy).1)
      (fun y => by simp [m,Bool.and_eq_true,named_atTwo,H35c.mem_nbr,and_comm])
  let inn := (edgeList p.shape a).map (fun (x,y) => conj (a x y) (conj (b x) (b y)))
  have hi : inn.countP (val g)≤allInner (m:=m) u := by
    simp only [inn,List.countP_map,Function.comp_def,val_conj,ha,hb,Bool.and_assoc,allInner]
    exact List.Sublist.countP_le (edges_sub p.shape a)
  have hi5 : ((List.replicate 5 inn).flatten).countP (val g)=5*inn.countP (val g) := by
    simp [List.replicate_succ]; omega
  have one (x) : ((baseCost (bs x)).map (conj (elig x))).countP (val g)=
      (if vertex G e x∈S then baseLoss (G:=G) (vertex G e u) (vertex G e x) else 0) := by
    rw [List.countP_map]
    by_cases he : vertex G e x∈S
    · simp only [he,ite_true,Function.comp_def,val_conj,(el x).mpr he,Bool.true_and]
      exact val_base_cost g _ _ (bc x) ((neighbor_bound _ _).trans (C.deg _))
    · simp [he,Function.comp_def,Bool.eq_false_iff.mpr (mt (el x).mp he)]
  have su := named_sum G e (sites p.shape) (List.nodup_finRange _) (live G) (Subset.rfl)
    (fun x => ⟨fun _ => v_mem G e x,fun _ => List.mem_finRange _⟩)
    _ (fun x => if x∈S then baseLoss (G:=G) (vertex G e u) x else 0) (fun x _ => one x)
  have sub : S⊆live G := (filter_subset _ _).trans (outer_live G _)
  have hx : ((live G).filter (· ∈ S))=S := by ext x; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  rw [←sum_filter,hx] at su
  have h := (triple_budget C (v_mem G e u) hz tr).2
  have ii := allInner_eq G p e u
  change (((List.replicate 5 inn).flatten) ++ (sites p.shape).flatMap (fun x =>
    (baseCost (bs x)).map (conj (elig x)))).countP (val g)≤5
  rw [List.countP_append,hi5,countP_flat,su]
  change 2*allInner (m:=m) u=_ at ii
  change 2*(∑ x∈S,baseLoss (G:=G) (vertex G e u) x)+5*arcs G _ _≤10 at h
  omega

theorem triple_sound (C : EdgeCase G true) : ∀ c∈tripleRows p,clauseTrue (Node.read (assignment (matrix G e))) c := by
  intro c hc
  simp only [tripleRows,read_table_fn] at hc
  obtain ⟨u,_,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hc
  simp only [upper,row_iff,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,
    exists_eq_or_imp,exists_eq_left,val_neg,val_atLeast,secondBit_val e P,H127Signature.val_common_total e P,
    Bool.not_eq_true',decide_eq_false_iff_not]
  by_cases h : atTwo (matrix G e) u z=true
  · have hu := (named_atTwo G e ..).mp h
    by_cases h3 : 3≤(common G (vertex G e u) (vertex G e z)).card
    · exact .inr (.inr (by have := triple_pay_le e P C u z hu h3; omega))
    · exact .inr (.inl h3)
  · exact .inl (Bool.eq_false_iff.mpr h)

end H127Edge
#print axioms H127Edge.triple_sound
