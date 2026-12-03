import H127EdgeSelect
open Finset SimpleGraph
open scoped BigOperators
open private H35c.count_active H35c.outer_spec H35c.deficit H35c.second_card_le_cross H35c.cross from H35_131c
namespace H127
open H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {reg : Bool} {R : EdgeRoot G reg} {p : Frame} (X : EdgeName R)

lemma Matches.excess_eq (M : Matches X p) (s : Bool) : excess p s=repeatsAt G (R.pt s) := by
  rw [←X.repeat_eq]
  unfold excess
  rw [M.core.length_eq,(M.special.map _).sum_eq]; rfl

lemma EdgeRoot.high_second (R : EdgeRoot G reg) (s : Bool) {x : V} (hx : x∈B G (R.pt s)) : G.degree x=5 := by
  apply R.high _ (second_live G _ hx) (.inr ?_)
  rintro rfl
  cases s
  · exact (mem_B G).mp hx |>.1 rfl
  · exact (mem_B G).mp hx |>.2.1 R.joins.symm
lemma EdgeRoot.high_outer (R : EdgeRoot G reg) (s : Bool) {x : V} (hx : x∈U G (R.pt s)) : G.degree x=5 := by
  apply R.high _ (outer_live G _ hx) (.inr ?_)
  rintro rfl
  cases s
  · exact (H35c.outer_spec G hx).1 rfl
  · exact (H35c.outer_spec G hx).2.1 R.joins.symm

lemma EdgeName.total_cap (C : EdgeCase G reg) (M : Matches X p) (s : Bool) :
    let u := R.pt s
    2*(∑ x∈U G u,pathLoss G u x)+arcOverlap G u+(A G u).card*arcs G (B G u) (B G u)≤2*cap p s := by
  dsimp only
  let u := R.pt s
  have dh := internalDegreeSums G C.deg u
  have db := secondDegreeSums G C.deg u
  have d0 : deficitOn G (U G u)=0 := sum_eq_zero fun x hx => by simp [R.high_outer s hx]
  have d1 : deficitOn G (B G u)=0 := sum_eq_zero fun x hx => by simp [R.high_second s hx]
  rw [d0,Nat.add_zero] at dh; rw [d1,Nat.add_zero] at db
  have nb := H35c.count_active G (R.pt_live s)
  change (live G).card=1+(A G u).card+(B G u).card+(U G u).card at nb
  rw [C.size] at nb
  have ra := R.degree s
  change (A G u).card=(if reg || s then 5 else 4) at ra
  have hcross := R.cross_first s
  rw [R.halfcard,R.halfcard] at hcross
  change arcs G (B G u) (A G u)=_ at hcross
  have hpos : (B G u).card≤arcs G (B G u) (A G u) := H35c.second_card_le_cross G u
  have hb := path_budget G C.far C.deg u (fun _ hx => R.high_outer s hx)
  rw [ra] at hb
  change 2*(∑ x∈U G u,pathLoss G u x)+arcOverlap G u+(A G u).card*arcs G (B G u) (B G u)≤_
  rw [ra,cap,M.reg_eq,M.excess_eq]
  change _ ≤ 2*(if reg then 31-7*repeatsAt G u else if s then 21-7*repeatsAt G u else 8-2*repeatsAt G u)
  unfold repeatsAt at hb ⊢
  cases reg <;> cases s <;> norm_num [tips,List.finRange_succ] at hcross ra hb nb ⊢ <;> omega

lemma EdgeName.local_cap (C : EdgeCase G reg) (M : Matches X p) (s : Bool) (k : Nat)
    (he : 2*k=arcs G (B G (R.pt s)) (B G (R.pt s))) : k ≤ insideCap p s := by
  rw [insideCap,M.reg_eq,M.excess_eq]
  cases reg
  · have hu := budgets51 G C.far C.deg C.edges C.size (show G.degree (R.pt false)=4 from R.degree false)
    cases s
    · have := hu.1.2; simp only [Bool.false_eq_true,ite_false]; omega
    · have := (hu.2 _ (R.pt_live true) R.joins.ne.symm).2.2 R.joins.symm
      simp only [Bool.false_eq_true,ite_false,ite_true]; omega
  · have := (budgets130 G C.far C.deg C.edges C.size (R.pt_live s)).2.2
    simp only [ite_true]; omega

lemma EdgeName.global_cap (C : EdgeCase G reg) (M : Matches X p) {x : V} (hx : x∈live G) (r k : Nat)
    (hr : r≤repeatsAt G x) (hk : 2*k=arcs G (B G x) (B G x)) :
    r≤3 ∧ (p.free=true → r=0) ∧ 2*r+k≤(if p.regular then 6 else 7) ∧
    (p.regular=false → G.Adj x (R.pt false) → 2*r+k≤4) := by
  have free (hf : p.free=true) : r=0 := by
    obtain ⟨hr',he⟩ := Bool.and_eq_true_iff.mp hf
    have h0 : graphCore X=[] := (List.Perm.nil_eq ((List.isEmpty_iff.mp he) ▸ M.core)).symm
    have := X.empty_repeats (M.reg_eq ▸ hr') h0 x hx; omega
  rw [M.reg_eq]
  cases reg
  · have hu := budgets51 G C.far C.deg C.edges C.size (show G.degree (R.pt false)=4 from R.degree false)
    by_cases e : x=R.pt false
    · subst x
      have := hu.1.2
      exact ⟨by omega,free,by simp; omega,fun _ hh => (G.irrefl hh).elim⟩
    · have h := (hu.2 _ hx e).2
      exact ⟨by omega,free,by simp; omega,fun _ he => by have := (h.2 he).2; omega⟩
  · have := (budgets130 G C.far C.deg C.edges C.size hx).2.2
    exact ⟨by omega,free,by simp; omega,by simp⟩
end H127
