import H35Sketch
import H35Realize

namespace H35Label
open H35 H35SAT H35Recipe H35Chart Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

def twoWays (f : Nat → Nat) (r : Rule) (a b : Nat) :=
  (decide (f a ∈ r.left ∧ f b ∈ r.right)).toNat + (decide (f b ∈ r.left ∧ f a ∈ r.right)).toNat

theorem cross_from_bag (tag f : _ → Nat) (g : Nat → Nat) (r : Rule) (es : List (Nat×Nat))
    (ht : ∀ x∈outer G u, f x=g (tag x))
    (bag : ((positiveEdges G u).toList.map (fun e => (min (tag e.1) (tag e.2),max (tag e.1) (tag e.2)))).Perm es)
    (hz : ∀ x∈outer G u, ∀ y∈outer G u,G.Adj x y → orient x y∉positiveEdges G u → twoWays g r (tag x) (tag y)=0) :
    cross G (groups G u f r.left) (groups G u f r.right)=(es.map (fun e => twoWays g r e.1 e.2)).sum := by
  let U := outer G u
  let a := fun x y => (decide (g (tag x) ∈ r.left ∧ g (tag y) ∈ r.right)).toNat
  have hw : cross G (groups G u f r.left) (groups G u f r.right) = ∑ x∈U, ∑ y∈nbr G U x, a x y := by
    unfold cross groups
    rw [sum_filter]
    apply sum_congr rfl
    intro x hx
    by_cases hxl : f x∈r.left
    · simp only [hxl,ite_true]
      simp only [a,← ht x hx,hxl,true_and,decided_nat,← card_filter]
      congr 1
      ext y
      simp only [mem_nbr,mem_filter]
      exact ⟨fun ⟨⟨hy,hr⟩,he⟩ => ⟨⟨hy,he⟩,ht y hy ▸ hr⟩,fun ⟨⟨hy,he⟩,hr⟩ => ⟨⟨hy,ht y hy ▸ hr⟩,he⟩⟩
    · simp [a,← ht _ hx,hxl]
  rw [hw,← edgesIn_both]
  let P := positiveEdges G u
  let q := fun e : V×V => (min (tag e.1) (tag e.2),max (tag e.1) (tag e.2))
  let w := fun p : Nat×Nat => twoWays g r p.1 p.2
  have hs (e : V×V) : a e.1 e.2+a e.2 e.1=w (q e) := by
    rcases le_total (tag e.1) (tag e.2) with h|h
    · simp [a,w,q,twoWays,min_eq_left h,max_eq_right h]
    · simp [a,w,q,twoWays,min_eq_right h,max_eq_left h,Nat.add_comm]
  have hz' (e : V×V) (he : e∈edgesIn G U) (hn : e∉P) : a e.1 e.2+a e.2 e.1=0 := by
    obtain ⟨hx,hy,he,ho⟩ := (mem_edgesIn G).mp he
    exact hz _ hx _ hy he (by simpa [orient,ho] using hn)
  rw [← sum_subset (show P ⊆ edgesIn G U from filter_subset _ _) hz',sum_congr rfl (fun e _ => hs e)]
  change (P.toList.map q).Perm es at bag
  have hh := (bag.map w).sum_eq
  rw [List.map_map] at hh
  rw [← hh,← List.sum_toFinset _ P.nodup_toList]
  simp

theorem mix_of_sketch (F : Frame G u) {d : H35Enum.Shape} (H : F.Sketch d) (g : Nat → Nat) (s : Recipe)
    (regular : ∀ q<10,outerMix s (g q) (g (10+q))=true)
    (positive : ∀ e∈expected d,outerMix s (g e.1) (g e.2)=true)
    {x y : V} (hx : x∈outer G u) (hy : y∈outer G u) (he : G.Adj x y) :
    outerMix s (g (F.tag x)) (g (F.tag y))=true := by
  by_cases hp : orient x y∈positiveEdges G u
  · have hh := H.positives.mem_iff.mp (List.mem_map.mpr ⟨_,mem_toList.mpr hp,rfl⟩)
    rw [F.tag_orient] at hh
    have ha := positive _ hh
    rcases le_total (F.tag x) (F.tag y) with h|h
    · simpa [Frame.tagEdge,min_eq_left h,max_eq_right h] using ha
    · simpa [Frame.tagEdge,min_eq_right h,max_eq_left h,outerMix_comm] using ha
  · rcases H.regular_edge _ hx _ hy he hp with ⟨h,h'⟩|⟨h,h'⟩
    · rw [h']; exact regular _ h
    · rw [h',outerMix_comm]; exact regular _ h

end
end H35Label
