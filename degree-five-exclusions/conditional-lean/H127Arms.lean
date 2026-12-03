import H127Match
import H127Twin

open SimpleGraph Finset
open scoped BigOperators
open private H35c.mem_nbr H35c.nbr from H35_131c
namespace H127
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def linked (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  G.Adj x y ∨ (common G x y).card=2

lemma link_symm {x y : V} : linked G x y ↔ linked G y x := by
  simp only [linked,G.adj_comm x y,common_symm (G:=G) x y]

lemma Roots.link_unique (R : Roots G) {s : Bool} {x y z : V} (hx : x ∈ A G (R.point s))
    (hy : y ∈ A G (R.point (!s))) (hz : z ∈ A G (R.point (!s)))
    (hxy : linked G x y) (hxz : linked G x z) : y=z := by
  rcases hxy with h|h <;> rcases hxz with h'|h'
  · exact card_le_one.mp (R.cross_le hx) y ((H35c.mem_nbr G).mpr ⟨hy,h⟩) z ((H35c.mem_nbr G).mpr ⟨hz,h'⟩)
  · rw [R.cell_empty_of_link hx hz ⟨y,(H35c.mem_nbr G).mpr ⟨hy,h⟩⟩,card_empty] at h'; omega
  · rw [R.cell_empty_of_link hx hy ⟨z,(H35c.mem_nbr G).mpr ⟨hz,h'⟩⟩,card_empty] at h; omega
  · exact R.double_unique hx hy hz h h'

structure Arms (R : Roots G) where
  k : Nat
  r : Nat
  bound : k+r≤4
  arm : (s : Bool) → Fin 4 ≃ ↥(A G (R.point s))
  cross : ∀ i j, G.Adj (arm false i).val (arm true j).val ↔ i=j ∧ i.val<k
  double : ∀ i j, (common G (arm false i).val (arm true j).val).card=2 ↔ i=j ∧ k ≤ i.val ∧ i.val<k+r

lemma Roots.order_arms (R : Roots G) : Nonempty (Arms R) := by
  classical
  let L := ↥(A G (R.point false))
  let D := ↥(A G (R.point true))
  have h4 (s : Bool) : Fintype.card ↥(A G (R.point s))=4 := (Fintype.card_coe _).trans (R.clean s).deg
  obtain ⟨f,hf⟩ := H127Match.fill (A:=L) (B:=D) ((h4 false).trans (h4 true).symm)
    (fun x y => linked G x.val y.val)
    (fun x y z h h' => Subtype.ext (R.link_unique (s:=false) x.property y.property z.property h h'))
    (fun x y z h h' => Subtype.ext (R.link_unique (s:=true) z.property x.property y.property (link_symm.mp h) (link_symm.mp h')))
  let c := fun x : L => if G.Adj x.val (f x).val then (0 : Fin 3) else if (common G x.val (f x).val).card=2 then 1 else 2
  obtain ⟨k,r,hkr,e,he⟩ := H127Match.ordered (h4 false) c
  have hAdj (i : Fin 4) : G.Adj (e i).val (f (e i)).val ↔ i.val<k := by
    have h := he i
    simp only [c,H127Match.band] at h
    split_ifs at h <;> simp_all
  have hDbl (i : Fin 4) : (common G (e i).val (f (e i)).val).card=2 ↔ k ≤ i.val ∧ i.val<k+r := by
    have imp : G.Adj (e i).val (f (e i)).val → (common G (e i).val (f (e i)).val).card≠2 := by
      intro h
      rw [R.cell_empty_of_link (s:=false) (e i).property (f (e i)).property
        ⟨_,(H35c.mem_nbr G).mpr ⟨(f (e i)).property,h⟩⟩,card_empty]
      decide
    have h := he i
    simp only [c,H127Match.band] at h
    split_ifs at h <;> simp_all <;> omega
  let arm (s : Bool) : Fin 4 ≃ ↥(A G (R.point s)) := match s with | false => e | true => e.trans f
  refine ⟨⟨k,r,hkr,arm,?_,?_⟩⟩
  · intro i j
    change G.Adj (e i).val (f (e j)).val ↔ _
    constructor
    · intro h
      have ij := e.injective (f.injective (hf _ _ (.inl h)))
      subst j
      exact ⟨rfl,(hAdj i).mp h⟩
    · rintro ⟨rfl,hi⟩; exact (hAdj _).mpr hi
  · intro i j
    change (common G (e i).val (f (e j)).val).card=2 ↔ _
    constructor
    · intro h
      have ij := e.injective (f.injective (hf _ _ (.inr h)))
      subst j
      exact ⟨rfl,(hDbl i).mp h⟩
    · rintro ⟨rfl,hi⟩; exact (hDbl _).mpr hi

def cells (k r : Nat) (i j : Fin 4) :=
  if i.val<k ∨ j.val<k then 0 else 1+(decide (i=j ∧ i.val<k+r)).toNat

variable {R : Roots G} (X : Arms R)
abbrev tip (s : Bool) (i : Fin 4) : V := (X.arm s i).val

lemma Arms.crossPos (s : Bool) (i : Fin 4) :
    (nb G (A G (R.point (!s))) (tip X s i)).Nonempty ↔ i.val<X.k := by
  cases s
  · constructor
    · rintro ⟨v,hv⟩
      obtain ⟨hv,he⟩ := (H35c.mem_nbr G).mp hv
      obtain ⟨j,hj⟩ := (X.arm true).surjective ⟨v,hv⟩
      have h := congrArg Subtype.val hj
      exact ((X.cross i j).mp (h ▸ he)).2
    · intro h; exact ⟨_,(H35c.mem_nbr G).mpr ⟨(X.arm true i).property,(X.cross i i).mpr ⟨rfl,h⟩⟩⟩
  · constructor
    · rintro ⟨v,hv⟩
      obtain ⟨hv,he⟩ := (H35c.mem_nbr G).mp hv
      obtain ⟨j,hj⟩ := (X.arm false).surjective ⟨v,hv⟩
      have h := congrArg Subtype.val hj
      obtain ⟨heq,hk⟩ := (X.cross j i).mp (h ▸ he.symm)
      exact heq ▸ hk
    · intro h; exact ⟨_,(H35c.mem_nbr G).mpr ⟨(X.arm false i).property,((X.cross i i).mpr ⟨rfl,h⟩).symm⟩⟩

lemma Arms.cells_eq (hf : Admissible G) (i j : Fin 4) :
    (common G (tip X false i) (tip X true j)).card=cells X.k X.r i j := by
  have hi := (X.arm false i).property
  have hj := (X.arm true j).property
  unfold cells
  split
  next h =>
    rcases h with h|h
    · rw [R.cell_empty_of_link (s:=false) hi hj ((X.crossPos false i).mpr h),card_empty]
    · rw [common_symm (G:=G),R.cell_empty_of_link (s:=true) hj hi ((X.crossPos true j).mpr h),card_empty]
  next h =>
    have hpos := card_pos.mpr (R.cell_nonempty hf (s:=false) hi hj (fun hz => h (.inl ((X.crossPos false i).mp hz)))
      (fun hz => h (.inr ((X.crossPos true j).mp hz))))
    have hcap := R.cell_cap (s:=false) hi hj
    have heq := X.double i j
    change (common G (tip X false i) (tip X true j)).card=2 ↔ _ at heq
    let n := (common G (tip X false i) (tip X true j)).card
    change 0<n at hpos
    change n≤2 at hcap
    change n=2 ↔ _ at heq
    by_cases hh : i=j ∧ i.val<X.k+X.r
    · rw [decide_eq_true hh]; change n=2; exact heq.mpr ⟨hh.1,by omega,hh.2⟩
    · rw [decide_eq_false hh]; change n=1
      have hne : n≠2 := fun hn => hh ⟨(heq.mp hn).1,(heq.mp hn).2.2⟩
      omega

end H127
#print axioms H127.Roots.order_arms
