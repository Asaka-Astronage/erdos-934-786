import H127EdgeFits
open Finset SimpleGraph
open scoped BigOperators
open private H35c.adj_active H35c.mem_nbr from H35_131c
namespace H127
open H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev rootCross (u v : V) := arcs G ((A G u).erase v) ((A G v).erase u)
def rootMarked (u v : V) := ((live G).filter fun z => z≠u ∧ z≠v ∧ ¬G.Adj u z ∧ ¬G.Adj v z ∧
  2≤(common G u z).card+(common G v z).card).card
def score (u v : V) := 100*rootCross G u v+rootMarked G u v

lemma marked_le (u v : V) : rootMarked G u v ≤ (live G).card := card_filter_le ..

lemma cross_pos (q : Bool → V) : 0<rootCross G (q false) (q true) ↔ hasCross G q := by
  unfold rootCross
  rw [←product_count]
  simp [hasCross,sideSet,card_pos,Finset.Nonempty,Prod.exists]
  grind

variable {G} {reg : Bool}
lemma best_edge (C : EdgeCase G reg) : ∃ R : EdgeRoot G reg,
    ∀ u v, G.Adj u v → (reg=true ∨ G.degree u=4) →
      score G u v ≤ score G (R.pt false) (R.pt true) := by
  classical
  have hn : Nonempty (EdgeRoot G reg) := by
    cases reg
    · exact choose_edge51 G C.far C.deg C.edges C.size
    · exact choose_edge130 G C.far C.deg C.edges C.size
  obtain ⟨T⟩ := hn
  let S := (univ : Finset (V×V)).filter fun (u,v) => G.Adj u v ∧ (reg=true ∨ G.degree u=4)
  have ht : (T.pt false,T.pt true)∈S := by
    refine mem_filter.mpr ⟨mem_univ _,T.joins,?_⟩
    cases reg; exact .inr (T.degree false); exact .inl rfl
  obtain ⟨⟨u,v⟩,he,hm⟩ := exists_max_image S (fun (x,y) => score G x y) ⟨_,ht⟩
  have ⟨huv,hd⟩ := (mem_filter.mp he).2
  let q := fun s : Bool => if s then v else u
  have high := T.high
  have hu := H35c.adj_active G huv
  have hv := H35c.adj_active G huv.symm
  have best (x y : V) (hxy : G.Adj x y) (hr : reg=true ∨ G.degree x=4) :
      score G x y ≤ score G u v := hm (x,y) (mem_filter.mpr ⟨mem_univ _,hxy,hr⟩)
  have sq (hreg : reg=true) (hz : ¬hasCross G q) : ∀ x∈live G,repeatsAt G x=0 := by
    have hc : rootCross G u v=0 := Nat.eq_zero_of_not_pos fun h => hz ((cross_pos G q).mp h)
    apply T.square hreg
    intro h
    have hp := (cross_pos G T.pt).mpr h
    have hs := hm _ ht
    have hsize := C.size
    have hbound := marked_le G u v
    change score G (T.pt false) (T.pt true) ≤ score G u v at hs
    simp only [score,hc,hreg,ite_true] at hs hsize
    omega
  have deg (s : Bool) : G.degree (q s)=if reg||s then 5 else 4 := by
    cases reg
    · have h4 : G.degree u=4 := hd.resolve_left (by decide)
      have eq : u=T.pt false := by
        by_contra hne
        have := high u hu (.inr hne); omega
      cases s
      · exact h4
      · exact high v hv (.inr (eq ▸ huv.ne.symm))
    · cases s; exact high _ hu (.inl rfl); exact high _ hv (.inl rfl)
  have ind (s : Bool) : arcs G (A G (q s)) (A G (q s))=0 := by
    cases reg
    · have h := budgets51 G C.far C.deg C.edges C.size (u:=u) (deg false)
      cases s; exact h.1.1; exact ((h.2 v hv huv.ne.symm).2.2 huv.symm).1
    · cases s
      · exact (budgets130 G C.far C.deg C.edges C.size hu).2.1
      · exact (budgets130 G C.far C.deg C.edges C.size hv).2.1
  have hi (x : V) (hx : x∈live G) (h : reg=true ∨ x≠q false) : G.degree x=5 := by
    cases reg
    · have h4 : G.degree u=4 := deg false
      exact (budgets51 G C.far C.deg C.edges C.size h4).2 x hx (h.resolve_left (by decide)) |>.1
    · exact high x hx (.inl rfl)
  exact ⟨⟨q,huv,deg,ind,hi,sq⟩,best⟩

end H127
