import H35RootFacts
import H35LocalModel

namespace H35Label
open H35 H35SAT H35Recipe H35Chart Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

def groups (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (tag : V → Nat) (ts : List Nat) :=
  (outer G u).filter (fun x => tag x ∈ ts)

/-- Number-free requirements for a profile. All numerical inputs are
adjacency counts in the three layers of the original graph. -/
structure Realizes (A : Inner G u) (s : Recipe) (tag : V → Nat) : Prop where
  shared_card : A.shared.card=s.square.toNat
  shared_dir : ∀ z∈A.shared, ∀ v : Fin 5, G.Adj (A.toFrame.coord v) z ↔ s.square=true ∧ v.val<2
  shared_outer : ∀ z∈A.shared, ∀ x∈outer G u, G.Adj z x ↔ (bin s (tag x)).shared=true
  child_card : ∀ v : Fin 5, (A.child v).card=if s.square && v.val<2 then 3 else 4
  outer_card : ∀ t, ((outer G u).filter (fun x => tag x=t)).card=(bin s t).size
  inc : ∀ v : Fin 5, A.toFrame.inc v=s.incidence[v.val]!
  parent_count : ∀ x∈outer G u, ∀ v : Fin 5, (nbr G (A.child v) x).card=listed s (tag x) v
  mixing : ∀ x∈outer G u, ∀ y∈outer G u, G.Adj x y → outerMix s (tag x) (tag y)=true
  cross_count : ∀ r∈s.rules, ∀ n, r.count=some n → cross G (groups G u tag r.left) (groups G u tag r.right)=n

namespace Realizes
variable {A : Inner G u} {s : Recipe} {tag : V → Nat} (R : Realizes A s tag)

def Holds (e : Prop) : CellKind → Prop
  | .absent => ¬e | .present => e | .optional => True

private theorem required {e p : Prop} [Decidable p] (h : e ↔ p) : Holds e (if p then .present else .absent) := by
  by_cases hp : p
  · simpa [hp,Holds] using h.mpr hp
  · simpa [hp,Holds] using h.not.mpr hp

private theorem optional {e p : Prop} [Decidable p] (h : e → p) : Holds e (if p then .optional else .absent) := by
  by_cases hp : p
  · simp [hp,Holds]
  · simpa [hp,Holds] using mt h hp

include R
set_option maxHeartbeats 2000000 in
private theorem fixed_cases (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135)
    (hlist : ∀ t (v : Fin 5), ((bin s t).parents.any (fun z => z.1==v.val))=(listed s t v != 0))
    (a b : Site) {x y : V} (hx : x∈A.region tag a) (hy : y∈A.region tag b) (hle : a.code≤b.code) :
    Holds (G.Adj x y) (betweenClass s a.code b.code) := by
  have unfoldCell : betweenClass s a.code b.code =
    (if a.code=0 then if 1≤b.code ∧ b.code≤5 then .present else .absent
    else if a.code≤5 then if b.code=6 then if s.square && a.code≤2 then .present else .absent
      else if b.code=7+(a.code-1) then .present else .absent
    else if a.code=6 then if 12≤b.code && (bin s (b.code-12)).shared then .present else .absent
    else if a.code<12 then if b.code<12 then if a.code≠b.code ∧ s.incidence[a.code-7]!≠0 ∧ s.incidence[b.code-7]!≠0 then .optional else .absent
      else if (bin s (b.code-12)).parents.any (fun z => z.1==a.code-7) then .optional else .absent
    else if outerMix s (a.code-12) (b.code-12) then .optional else .absent) := by
    unfold betweenClass outerMix
    simp only [min_eq_left hle,max_eq_right hle,Id.run,pure]
  rw [unfoldCell]
  clear unfoldCell
  have hssec {z : V} (hz : z∈secondLayer G u) : ¬G.Adj u z := (mem_filter.mp hz).2.2.1
  have hdir {q : Fin 5} {z : V} (hz : z∈outer G u) := (outer_spec G hz).2.2 _ (A.first_adj q)
  have hcc {v w : Fin 5} (h1 : x∈A.child v) (h2 : y∈A.child w) (h : G.Adj x y) :
      v≠w ∧ s.incidence[v.val]!≠0 ∧ s.incidence[w.val]!≠0 := by
    refine ⟨fun he => A.siblings hf hd hm h1 (he ▸ h2) h,?_,?_⟩
    · rw [← R.inc]; exact Nat.ne_of_gt (A.inc_pos h1 (A.mem_child.mp h2).1 h)
    · rw [← R.inc]; exact Nat.ne_of_gt (A.inc_pos h2 (A.mem_child.mp h1).1 h.symm)
  have hco {v : Fin 5} {t : Nat} (h1 : x∈A.child v) (h2 : y∈A.region tag (.outside t)) (he : G.Adj x y) :
      (bin s t).parents.any (fun z => z.1==v.val)=true := by
    obtain ⟨hy,ht⟩ := mem_filter.mp h2
    rw [hlist,bne_iff_ne,← ht,← R.parent_count _ hy]
    exact Nat.ne_of_gt (card_pos.mpr ⟨x,(mem_nbr G).mpr ⟨h1,he.symm⟩⟩)
  cases a <;> cases b <;> simp only [Site.code] at hle ⊢ <;> try omega
  all_goals simp only [Inner.region,mem_singleton] at hx hy
  all_goals try subst x
  all_goals try subst y
  all_goals simp (disch := omega) only [if_pos,if_neg,Bool.and_eq_true,decide_eq_true_eq,
    Nat.add_sub_cancel_left,Nat.add_sub_cancel,Nat.reduceSub,Nat.add_left_cancel_iff,Nat.reduceLT,
    true_and,and_true,false_and,and_false,ite_true,ite_false]
  all_goals try simp (disch := omega) only [if_pos,if_neg,decide_eq_true_eq,true_and,and_true, false_and,and_false,ite_true,ite_false]
  all_goals try first
    | apply required; exact iff_of_true (A.first_adj _) (by omega)
    | apply required; exact iff_of_false (hssec (A.mem_child.mp hy).1) (by omega)
    | apply required; exact iff_of_false (outer_spec G (mem_filter.mp hy).1).2.1 (by omega)
    | apply required; exact iff_of_false (A.clean _ hx _ (A.mem_child.mp hy).1) (by simp only [decide_eq_true_eq]; omega)
    | exact G.loopless.irrefl _
    | exact A.first_adj _
    | exact hssec (A.second (by assumption))
    | exact hssec (A.mem_child.mp (by assumption)).1
    | exact (outer_spec G (mem_filter.mp (by assumption)).1).2.1
    | exact no_triangle G hf hd hm.ge (A.first_adj _) (A.first_adj _)
    | apply required; refine (R.shared_dir _ (by assumption) _).trans ?_; exact and_congr_right (fun _ => by simp only [decide_eq_true_eq]; omega)
    | apply required; refine (A.at_child (by assumption) _).trans ?_; simp [Fin.ext_iff,eq_comm]
    | exact hdir (mem_filter.mp (by assumption)).1
    | exact A.clean _ (by assumption) _ (A.second (by assumption))
    | exact A.clean _ (by assumption) _ (A.mem_child.mp (by assumption)).1
    | apply required; obtain ⟨hy',ht⟩ := mem_filter.mp hy; rw [← ht]; simp only [decide_eq_true_eq]; exact (R.shared_outer _ hx _ hy').trans (by constructor <;> intro h; exact ⟨by omega,h⟩; exact h.2)
    | apply optional; intro he; obtain ⟨hvw,hv,hw⟩ := hcc hx hy he; exact ⟨(fun hh => hvw (Fin.ext (by omega))),hv,hw⟩
    | apply optional; exact hco hx hy
    | apply optional; intro he; obtain ⟨hx',ht⟩ := mem_filter.mp hx; obtain ⟨hy',hz⟩ := mem_filter.mp hy
      exact ht ▸ hz ▸ R.mixing _ hx' _ hy' he
  case dir.shared v =>
    apply required
    rw [R.shared_dir y hy v]
    apply and_congr_right
    intro _
    exact ⟨fun h => decide_eq_true (by omega),fun h => by have := of_decide_eq_true h; omega⟩
  case shared.child w =>
    apply required
    apply iff_of_false (A.clean x hx y (A.mem_child.mp hy).1)
    rintro ⟨hh,_⟩
    have := of_decide_eq_true hh
    omega
  case shared.outside t =>
    apply required
    obtain ⟨hyo,ht⟩ := mem_filter.mp hy
    rw [R.shared_outer x hx y hyo,ht]
    exact ⟨fun h => ⟨decide_eq_true (by omega),h⟩,And.right⟩

theorem fixed (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135)
    (hlist : ∀ t (v : Fin 5), ((bin s t).parents.any (fun z => z.1==v.val))=(listed s t v != 0))
    (hu : G.degree u=5) {x y : V} (hx : x∈active G) (hy : y∈active G) :
    Holds (G.Adj x y) (betweenClass s (A.color hu tag x) (A.color hu tag y)) := by
  by_cases hc : A.color hu tag x≤A.color hu tag y
  · exact R.fixed_cases hf hd hm hlist _ _ (A.site_mem hu tag hx) (A.site_mem hu tag hy) hc
  · have h := R.fixed_cases hf hd hm hlist _ _ (A.site_mem hu tag hy) (A.site_mem hu tag hx) (le_of_not_ge hc)
    have hcomm (x y : Nat) : betweenClass s x y=betweenClass s y x := by simp only [betweenClass,min_comm,max_comm]
    rw [hcomm]
    change Holds (G.Adj y x) (betweenClass s (A.color hu tag y) (A.color hu tag x)) at h
    rwa [show G.Adj x y=G.Adj y x from propext (G.adj_comm x y)]

end Realizes
end
end H35Label
