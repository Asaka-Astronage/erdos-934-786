import H127Arms

open Finset SimpleGraph
open private H35c.active_mem H35c.adj_active H35c.mem_nbr H35c.nbr H35c.outer_spec from H35_131c
namespace H127Twin
deriving instance Fintype for Color
end H127Twin
namespace H127
open H127Twin
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {R : Roots G} (X : Arms R)

noncomputable def par (s : Bool) (x : V) : Option (Fin 4) :=
  if h : ∃ i, x ∈ B G (R.point s) ∧ G.Adj (tip X s i) x then some (Classical.choose h) else none

lemma Arms.par_eq (s : Bool) (x : V) (i : Fin 4) : par X s x=some i ↔ x ∈ B G (R.point s) ∧ G.Adj (tip X s i) x := by
  unfold par
  split
  next h =>
    have hc := Classical.choose_spec h
    constructor
    · intro he; exact Option.some.inj he ▸ hc
    · intro hi
      apply congrArg some
      apply (X.arm s).injective
      apply Subtype.ext
      exact card_le_one.mp ((R.clean s).parent x hi.1).le _
        ((H35c.mem_nbr G).mpr ⟨(X.arm s _).property,hc.2.symm⟩) _
        ((H35c.mem_nbr G).mpr ⟨(X.arm s _).property,hi.2.symm⟩)
  next h => exact ⟨(fun he => by cases he),fun hi => (h ⟨i,hi⟩).elim⟩

lemma Arms.par_some (s : Bool) (x : V) : (par X s x).isSome=true ↔ x ∈ B G (R.point s) := by
  constructor
  · cases h : par X s x with
    | none => simp
    | some i => exact fun _ => ((X.par_eq s x i).mp h).1
  · intro hx
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [(R.clean s).parent x hx]; decide)
    obtain ⟨hv,he⟩ := (H35c.mem_nbr G).mp hv
    obtain ⟨i,hi⟩ := (X.arm s).surjective ⟨v,hv⟩
    rw [(X.par_eq s x i).mpr ⟨hx,(by change G.Adj (X.arm s i).val x; rw [hi]; exact he.symm)⟩]; rfl

def off (R : Roots G) (x : V) :=
  x≠R.point false ∧ x≠R.point true ∧ x∉A G (R.point false) ∧ x∉A G (R.point true)

noncomputable def shade (x : V) : Color :=
  if x=R.point false then .root false else if x=R.point true then .root true else
  if h : x ∈ A G (R.point false) then .spoke false ((X.arm false).symm ⟨x,h⟩) else
  if h : x ∈ A G (R.point true) then .spoke true ((X.arm true).symm ⟨x,h⟩) else
  .rest (par X false x) (par X true x) (decide (G.degree x=4))

lemma Roots.distinct (R : Roots G) : R.point false ≠ R.point true := (H35c.outer_spec G (R.far false)).1.symm
lemma Roots.disjoint_arms (R : Roots G) {x : V} (hx : x ∈ A G (R.point false)) : x ∉ A G (R.point true) :=
  fun h => (R.opposite_arm hx).2 ((mem_A G).mp h)
lemma Roots.root_no_arm (R : Roots G) (s d : Bool) : R.point s ∉ A G (R.point d) := by
  rw [mem_A]
  cases s <;> cases d
  · exact G.irrefl
  · exact (H35c.outer_spec G (R.far true)).2.1
  · exact (H35c.outer_spec G (R.far false)).2.1
  · exact G.irrefl

lemma Arms.at_root (s : Bool) : shade X (R.point s)=.root s := by
  cases s <;> simp [shade,R.distinct.symm]
lemma Arms.at_tip (s : Bool) (i : Fin 4) : shade X (tip X s i)=.spoke s i := by
  have hx := (X.arm s i).property
  change tip X s i ∈ A G (R.point s) at hx
  have h1 : tip X s i≠R.point false := fun h => R.root_no_arm false s (h ▸ hx)
  have h2 : tip X s i≠R.point true := fun h => R.root_no_arm true s (h ▸ hx)
  cases s
  · simp [shade,h1,h2,hx,tip]
  · have hh : tip X true i∉A G (R.point false) := fun h => R.disjoint_arms h hx
    simp [shade,h1,h2,hh,hx,tip]

lemma Arms.shade_root (x : V) (s : Bool) : shade X x=.root s ↔ x=R.point s := by
  refine ⟨?_,fun h => h ▸ X.at_root s⟩
  unfold shade
  split_ifs <;> simp_all

lemma Arms.shade_spoke (x : V) (s : Bool) (i : Fin 4) : shade X x=.spoke s i ↔ x=tip X s i := by
  refine ⟨?_,fun h => h ▸ X.at_tip s i⟩
  unfold shade
  split_ifs <;> intro he <;> try contradiction
  all_goals
    obtain ⟨rfl,rfl⟩ := Color.spoke.inj he
    simp [tip]

lemma Arms.shade_rest (x : V) (a b : Option (Fin 4)) (l : Bool) : shade X x=.rest a b l ↔
    off R x ∧ par X false x=a ∧ par X true x=b ∧ decide (G.degree x=4)=l := by
  unfold shade off
  split_ifs <;> simp_all

lemma Arms.first_shade (x : V) (s : Bool) : first (shade X x) s=true ↔ x ∈ A G (R.point s) := by
  constructor
  · intro h
    cases he : shade X x with
    | root d | rest a b l => simp [he,first] at h
    | spoke d i =>
      have hd : d=s := by simpa [he,first] using h
      subst d
      rw [(X.shade_spoke x s i).mp he]; exact (X.arm s i).property
  · intro h
    obtain ⟨i,hi⟩ := (X.arm s).surjective ⟨x,h⟩
    have he : x=tip X s i := (congrArg Subtype.val hi).symm
    simp [(X.shade_spoke x s i).mpr he,first]

lemma Arms.rest_adj {x : V} (hx : off R x) (s : Bool) (i : Fin 4) : par X s x=some i ↔ G.Adj (tip X s i) x := by
  rw [X.par_eq]
  refine ⟨And.right,fun he => ⟨?_,he⟩⟩
  have h : x ∈ G.neighborFinset (tip X s i) := by simpa using he
  rw [((R.clean s).children _ (X.arm s i).property).2.2] at h
  rcases mem_insert.mp h with h|h
  · cases s
    · exact (hx.1 h).elim
    · exact (hx.2.1 h).elim
  · exact ((H35c.mem_nbr G).mp h).1

lemma Arms.rest_of_cell {i j : Fin 4} {x : V} (hc : x ∈ common G (tip X false i) (tip X true j)) : off R x := by
  have a := R.cell_second (s:=false) (X.arm false i).property (X.arm true j).property hc
  have b := R.cell_second (s:=true) (X.arm true j).property (X.arm false i).property ((common_symm (G:=G) _ _) ▸ hc)
  have ha := (mem_B G).mp a
  have hb := (mem_B G).mp b
  exact ⟨ha.1.symm,hb.1.symm,fun h => ha.2.1 ((mem_A G).mp h),fun h => hb.2.1 ((mem_A G).mp h)⟩

end H127
