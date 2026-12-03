import H35Mix
import H35SketchCounts

namespace H35Label
open H35 H35Chart Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

def tags (tag : V → Nat) (e : V×V) := (min (tag e.1) (tag e.2),max (tag e.1) (tag e.2))
def part (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (tag : V → Nat) (t : Nat) :=
  (outer G u).filter (fun x => tag x=t)

theorem escaping_from_bag (tag : V → Nat) (es : List (Nat×Nat)) (t : Nat)
    (bag : ((positiveEdges G u).toList.map (tags tag)).Perm es)
    (hz : ∀ x∈outer G u, ∀ y∈outer G u,G.Adj x y → orient x y∉positiveEdges G u →
      ¬(tag x=t ∧ tag y≠partner t)) :
    escaping G (outer G u) (part G u tag t) (part G u tag (partner t))=(es.map (escapes t)).sum := by
  let U := outer G u
  let f := fun x y => (decide (tag x=t ∧ tag y≠partner t)).toNat
  have hf : escaping G U (part G u tag t) (part G u tag (partner t)) = ∑ x∈U,∑ y∈nbr G U x,f x y := by
    unfold escaping part
    rw [sum_filter]
    apply sum_congr rfl
    intro x hx
    by_cases hh : tag x=t
    · simp only [hh,ite_true,f,true_and,decided_nat,← card_filter]
      congr 1
      ext y
      simp only [mem_nbr,mem_filter,mem_sdiff,U]
      tauto
    · simp [hh,f]
  rw [hf,← edgesIn_both]
  let P := positiveEdges G u
  have hs (e : V×V) : f e.1 e.2+f e.2 e.1=escapes t (tags tag e) := by
    rcases le_total (tag e.1) (tag e.2) with h|h
    · simp [f,escapes,tags,min_eq_left h,max_eq_right h]
    · simp [f,escapes,tags,min_eq_right h,max_eq_left h,Nat.add_comm]
  have h0 (e : V×V) (he : e∈edgesIn G U) (hn : e∉P) : f e.1 e.2+f e.2 e.1=0 := by
    obtain ⟨hx,hy,he,ho⟩ := (mem_edgesIn G).mp he
    have h1 := hz _ hx _ hy he (by simpa [orient,ho] using hn)
    have h2 := hz _ hy _ hx he.symm (by
      have hn' : ¬rank e.2<rank e.1 := by omega
      simpa [orient,hn'] using hn)
    simp only [f,decide_eq_false h1,decide_eq_false h2,Bool.toNat_false,Nat.add_zero]
  rw [← sum_subset (show P ⊆ edgesIn G U from filter_subset _ _) h0,sum_congr rfl (fun e _ => hs e)]
  have hh := (bag.map (escapes t)).sum_eq
  rw [List.map_map] at hh
  rw [← hh,← List.sum_toFinset _ P.nodup_toList]; simp

theorem shared_from_bag (F : Frame G u) (tag : V → Nat) (es : List (Nat×Nat)) (val : Nat → Nat → Nat) (v : Fin 5)
    (bag : ((positiveEdges G u).toList.map (tags tag)).Perm es)
    (hp : ∀ x∈outer G u,F.paths v x=val (tag x) v.val) :
    es.countP (fun e => decide (0<val e.1 v.val ∧ 0<val e.2 v.val)) ≤
    ((edgesIn G (outer G u)).filter (fun e => v∈F.dirset e.1 ∧ v∈F.dirset e.2)).card := by
  let p := fun (e : Nat×Nat) => decide (0<val e.1 v.val ∧ 0<val e.2 v.val)
  have hc := bag.countP_congr (p:=p) (p':=p) (fun _ _ => rfl)
  rw [List.countP_map,countP_fin] at hc
  change es.countP p≤_
  rw [← hc]
  apply card_le_card
  intro e he
  obtain ⟨he,hh⟩ := mem_filter.mp he
  obtain ⟨hx,hy,_,_⟩ := (mem_edgesIn G).mp (mem_filter.mp he).1
  apply mem_filter.mpr
  refine ⟨(mem_filter.mp he).1,?_⟩
  rw [← F.via_pos,← F.via_pos,hp _ hx,hp _ hy]
  rcases le_total (tag e.1) (tag e.2) with h|h
  · simpa [p,tags,min_eq_left h,max_eq_right h] using hh
  · simpa [p,tags,min_eq_right h,max_eq_left h,and_comm] using hh

theorem normal_no_escape {a b t : Nat} (h : normalMix a b) : ¬(a=t ∧ b≠partner t) := by
  rintro ⟨rfl,hn⟩
  rcases h with ⟨h,he⟩|⟨h,he⟩
  · exact hn (by simp [partner,h,he])
  · exact hn (by unfold partner; split <;> omega)

theorem five_inc_sum (F : Frame G u) (hb : B G u=0) : F.inc 0+F.inc 1+F.inc 2+F.inc 3+F.inc 4=2*I G u := by
  have hh := incidence_sum_free G hb
  have he : (∑ v : Fin 5,F.inc v)=∑ q∈firstLayer G u,incidence G u q := by
    rw [← Finset.sum_attach (firstLayer G u) (incidence G u)]
    exact F.equiv.sum_comp (fun q => incidence G u q.val)
  simpa [Fin.sum_univ_succ,Nat.add_assoc] using he.trans hh

end
end H35Label
