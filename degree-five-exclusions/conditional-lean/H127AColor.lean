import H127AFineRoot
open Finset SimpleGraph
open scoped BigOperators
open private H35c.mem_nbr H35c.active_mem H35c.outer_spec H35c.layers_cover H35c.outer_second_disjoint
  H35c.directions_cover H35c.adj_active from H35_131c
namespace H127A
open H127 H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (C : Context G u) (D : Naming G u)

inductive Ink where
  | root
  | arm (i : Fin 4)
  | child (i : Fin 4)
  | outer (v : Vector4)
  deriving DecidableEq

noncomputable def uniqueParent (z : V) (hz : z∈B G u) := (card_eq_one.mp (C.parent z hz)).choose
lemma unique_parent_set (z : V) (hz : z∈B G u) : common G u z={uniqueParent C z hz} :=
  (card_eq_one.mp (C.parent z hz)).choose_spec
lemma unique_parent_adj (z : V) (hz : z∈B G u) : uniqueParent C z hz∈A G u ∧ G.Adj z (uniqueParent C z hz) := by
  apply (H35c.mem_nbr G).mp
  change uniqueParent C z hz∈common G u z
  rw [unique_parent_set C z hz]
  simp
noncomputable def childDir (z : V) (hz : z∈B G u) : Fin 4 :=
  D.symm ⟨uniqueParent C z hz,(unique_parent_adj C z hz).1⟩

lemma child_iff {z : V} (hz : z∈B G u) (i : Fin 4) :
    childDir C D z hz=i ↔ z∈kids D i := by
  constructor
  · rintro rfl
    have h : (D (childDir C D z hz)).val=uniqueParent C z hz := congrArg Subtype.val (D.apply_symm_apply _)
    exact (H35c.mem_nbr G).mpr ⟨hz,h ▸ (unique_parent_adj C z hz).2.symm⟩
  · intro h
    have hm : (D i).val∈common G u z := (H35c.mem_nbr G).mpr ⟨(D i).property,((H35c.mem_nbr G).mp h).2.symm⟩
    rw [unique_parent_set C z hz,mem_singleton] at hm
    exact D.symm_apply_eq.mpr (Subtype.ext hm.symm)

noncomputable def ink (z : V) : Ink :=
  if z=u then .root else if h : z∈A G u then .arm (D.symm ⟨z,h⟩)
  else if h : z∈B G u then .child (childDir C D z h) else .outer (counts D z)

lemma ink_root (z : V) : ink C D z=.root ↔ z=u := by
  unfold ink; split_ifs <;> simp_all
lemma ink_arm (z : V) (i : Fin 4) : ink C D z=.arm i ↔ z=(D i).val := by
  unfold ink; split_ifs with h0 h1 h2
  · simp [h0,show u≠(D i).val from ((mem_A G).mp (D i).property).ne]
  · simp only [Ink.arm.injEq]
    exact ⟨fun h => congrArg Subtype.val (D.symm_apply_eq.mp h),fun h => D.symm_apply_eq.mpr (Subtype.ext h)⟩
  all_goals have hn : z≠(D i).val := fun eq => h1 (eq ▸ (D i).property)
            simp [hn]

lemma ink_child (z : V) (i : Fin 4) : ink C D z=.child i ↔ z∈kids D i := by
  have hb : z∈kids D i → z∈B G u := fun h => ((H35c.mem_nbr G).mp h).1
  have hnb (h : z∈B G u) : z≠u ∧ z∉A G u := ⟨(mem_B G).mp h |>.1.symm,fun hA => (mem_B G).mp h |>.2.1 ((mem_A G).mp hA)⟩
  by_cases h : z∈B G u
  · simp [ink,(hnb h).1,(hnb h).2,h,child_iff C D h]
  · have hh := mt hb h
    unfold ink; split_ifs <;> simp_all

lemma ink_outer (z : V) (hz : z∈live G) (v : Vector4) :
    ink C D z=.outer v ↔ z∈U G u ∧ counts D z=v := by
  have h0 : u∈live G := (H35c.active_mem G).mpr (by change 0<G.degree u; rw [C.deg]; decide)
  have cover := H35c.layers_cover G h0
  change live G = insert u (A G u ∪ B G u ∪ U G u) at cover
  have need : z∈U G u → z≠u ∧ z∉A G u ∧ z∉B G u := by
    intro ho
    refine ⟨(H35c.outer_spec G ho).1,fun h => (H35c.outer_spec G ho).2.1 ((mem_A G).mp h),
       fun h => (Finset.disjoint_left.mp (H35c.outer_second_disjoint G u)) h ho⟩
  unfold ink
  split_ifs with hr ha hb
  · simp [show z∉U G u from fun h => (need h).1 hr]
  · simp [show z∉U G u from fun h => (need h).2.1 ha]
  · simp [show z∉U G u from fun h => (need h).2.2 hb]
  · have h : z∈U G u := by
      rw [cover,mem_insert,mem_union,mem_union] at hz
      tauto
    simp [h]

include C in
lemma outer_spoke {x : V} (hx : x∈U G u) (i : Fin 4) :
    (G.Adj (D i).val x ∨ (common G (D i).val x).Nonempty) ↔ 0<counts D x i := by
  have hn : ¬G.Adj (D i).val x := fun h => (H35c.outer_spec G hx).2.2 (D i).val ((mem_A G).mp (D i).property) h
  rw [or_iff_right hn,←card_pos]
  have h : common G (D i).val x=nb G (kids D i) x := by
    ext z
    simp only [H35c.mem_nbr]
    change (z∈G.neighborFinset (D i).val ∧ _) ↔ _
    rw [kids_near C D,mem_insert]
    constructor
    · rintro ⟨h0|hz,hz'⟩
      · exact ((H35c.outer_spec G hx).2.1 (h0 ▸ hz'.symm)).elim
      · exact ⟨(H35c.mem_nbr G).mp hz,hz'⟩
    · exact fun h => ⟨Or.inr ((H35c.mem_nbr G).mpr h.1),h.2⟩
  rw [h]; rfl

end H127A
