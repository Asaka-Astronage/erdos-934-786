import H127SquareCount
import H127Reflect
open Finset SimpleGraph
open scoped BigOperators
open private H35c.mem_nbr H35c.adj_active from H35_131c
namespace H127
open H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def regRoot (C : EdgeCase G true) {u v : V} (uv : G.Adj u v)
    (side : ¬hasCross G (fun s : Bool => if s then v else u) → ∀ x∈live G,repeatsAt G x=0) : EdgeRoot G true :=
  let hu := budgets130 G C.far C.deg C.edges C.size (H35c.adj_active G uv)
  let hv := budgets130 G C.far C.deg C.edges C.size (H35c.adj_active G uv.symm)
  ⟨(fun s => if s then v else u),uv,by intro s; cases s <;> simp [hu.1,hv.1],
    by intro s; cases s; exact hu.2.1; exact hv.2.1,
    fun x hx _ => (budgets130 G C.far C.deg C.edges C.size hx).1,fun _ => side⟩

lemma cross_le_repeats (C : EdgeCase G true) {u v : V} (uv : G.Adj u v) : rootCross G u v≤repeatsAt G u := by
  by_cases hz : 0<rootCross G u v
  · let q := fun s : Bool => if s then v else u
    let R := regRoot C uv (fun hn => (hn ((cross_pos G q).mp hz)).elim)
    obtain ⟨X⟩ := R.name
    change rootCross G (R.pt false) (R.pt true)≤repeatsAt G (R.pt false)
    rw [←X.repeat_eq false]
    change _≤(graphCore X).length+_
    have hh := X.core_size false
    change (graphCore X).length=rootCross G (R.pt false) (R.pt true) at hh
    omega
  · omega

lemma repeated_edge (C : EdgeCase G true) (cap : ∀ x y,G.Adj x y → rootCross G x y≤1)
    {u : V} (hh : 2≤repeatsAt G u) :
    ∃ v,G.Adj u v ∧ 101 ≤ score G u v ∧ 1≤repeatsAt G v := by
  let S := (B G u).filter fun z => 2≤(common G u z).card
  have hb := (local_square_caps C.deg cap).2
  have sz : S.card=repeatsAt G u := by
    rw [←repeatSum]
    rw [card_eq_sum_ones S]
    simp only [S,sum_filter]
    apply sum_congr rfl
    intro z hz
    have hc := hb u z ((mem_B G).mp hz).1
    split <;> omega
  have hn : ¬S.card≤1 := by omega
  rw [card_le_one] at hn; push_neg at hn
  obtain ⟨a,ha,b,hb,ne⟩ := hn
  obtain ⟨ha,aa⟩ := mem_filter.mp ha
  obtain ⟨hb,bb⟩ := mem_filter.mp hb
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0<(common G u a).card)
  obtain ⟨hv,ha'⟩ := (H35c.mem_nbr G).mp hv
  have uv := (mem_A G).mp hv
  have va : a∈(A G v).erase u := mem_erase.mpr ⟨((mem_B G).mp ha).1.symm,(mem_A G).mpr ha'.symm⟩
  have he := rootCross_sum G uv.symm
  have one := single_le_sum (f:=fun z => (common G u z).card-1) (fun z _ => Nat.zero_le _) va
  have cap' := cap v u uv.symm
  have vc : 0<rootCross G v u := by omega
  have non : ¬G.Adj v b := by
    intro h
    have vb : b∈(A G v).erase u := mem_erase.mpr ⟨((mem_B G).mp hb).1.symm,(mem_A G).mpr h⟩
    have := twinSum (fun z => (common G u z).card-1) va vb ne
    omega
  have mr : 0<rootMarked G u v := card_pos.mpr ⟨b,mem_filter.mpr ⟨second_live G u hb,
    ((mem_B G).mp hb).1.symm,fun h => ((mem_B G).mp hb).2.1 (h ▸ uv),((mem_B G).mp hb).2.1,non,by omega⟩⟩
  have cc : rootCross G u v=rootCross G v u := arcs_flip ..
  refine ⟨v,uv,?_,vc.trans_le (cross_le_repeats C uv.symm)⟩
  unfold score; omega

structure Tied (R : EdgeRoot G true) : Prop where
  maxScore : ∀ u v,G.Adj u v → score G u v ≤ score G (R.pt false) (R.pt true)
  maxRepeat : ∀ u v,G.Adj u v → score G u v=score G (R.pt false) (R.pt true) →
    repeatsAt G u+repeatsAt G v≤repeatsAt G (R.pt false)+repeatsAt G (R.pt true)

theorem tied_edge (C : EdgeCase G true) : ∃ R : EdgeRoot G true,Tied R := by
  classical
  obtain ⟨T,hm⟩ := best_edge C
  let s := score G (T.pt false) (T.pt true)
  let S := (univ : Finset (V×V)).filter fun (u,v) => G.Adj u v ∧ score G u v=s
  have non : (T.pt false,T.pt true)∈S := mem_filter.mpr ⟨mem_univ _,T.joins,rfl⟩
  obtain ⟨⟨u,v⟩,hv,high⟩ := exists_max_image S (fun t => repeatsAt G t.1+repeatsAt G t.2) ⟨_,non⟩
  obtain ⟨uv,he⟩ := (mem_filter.mp hv).2
  let q := fun b : Bool => if b then v else u
  have free (hn : ¬hasCross G q) : ∀ z∈live G,repeatsAt G z=0 := by
    apply T.square rfl
    intro h
    have hc := (cross_pos G T.pt).mpr h
    have hz : rootCross G u v=0 := Nat.eq_zero_of_not_pos (mt (cross_pos G q).mp hn)
    have hh : rootMarked G u v≤52 := (marked_le G u v).trans_eq C.size
    change score G u v=score G (T.pt false) (T.pt true) at he
    unfold score at he; omega
  refine ⟨regRoot C uv free,fun x y ha => he ▸ hm x y ha (.inl rfl),?_⟩
  intro x y ha he'
  exact high (x,y) (mem_filter.mpr ⟨mem_univ _,ha,he'.trans he⟩)

end H127
#print axioms H127.tied_edge
#print axioms H127.repeated_edge
