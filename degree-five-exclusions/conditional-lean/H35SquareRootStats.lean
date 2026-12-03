import H35SquareGroups
import H35SquareInc
import H35SquareCounts
import H35SquareSkeleton
namespace H35SquareGraph.Root
open H35 H35Chart H35Enum H35Sq H35Label Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (R : Root G u)

theorem in_positive (H : Hyp G u) : R.cfg∈positive R.base := by
  apply positive_of_edges (R.base_mem H) (List.pairwise_mergeSort' ..) (fun _ h => R.in_alphabet H h)
  have hc := R.cost_eq H
  unfold auxOK
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hc,List.all_eq_true.mpr ?_⟩,?_⟩
  · intro t ht
    have hh : 20≤t ∧ t<23 := by simp at ht; omega
    have hm : t∈vertices R.base := List.mem_range.mpr (by split <;> omega)
    have hd := R.degree_le H t
    rw [R.single_count H hh.1 hm,one_mul] at hd
    exact decide_eq_true hd
  · cases he : forced R.base with
    | none => rfl
    | some f =>
      have hh := R.forced_degree H he
      exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hh.1,decide_eq_true hh.2⟩

def incidenceAt (v : Nat) := R.inc ⟨v%5,Nat.mod_lt _ (by decide)⟩
theorem counts (H : Hyp G u) : H35Sq.Counts R.cfg R.count (fun q => R.count (10+q)) R.incidenceAt := by
  have hpop := R.pop_total H
  have hi (v : Fin 5) : R.incidenceAt v.val=R.inc v := by unfold incidenceAt; congr 1; exact Fin.ext (Nat.mod_eq_of_lt v.isLt)
  constructor
  · exact hpop.1
  · intro q hq
    have h := List.single_le_sum (fun _ (_ : _∈numbers.map R.count) => Nat.zero_le _) (R.count q)
      (List.mem_map.mpr ⟨q,List.mem_range.mpr hq,rfl⟩)
    exact ⟨by omega,R.group_fits H hq⟩
  · intro v; rw [hi]; exact R.path_total H v
  · exact R.five_inc H
  · intro v; rw [hi]; exact ⟨R.inc_one H v,R.overlaps H v⟩

def HasOrbit : Prop :=
    ∃ r : Fin 5, ∃ w : Rename, validRename w=true ∧
      let p := H35Enum.cert.perms[w.1]!
      p∈H35Enum.cert.perms ∧ mapped p H35Sq.cert.orders[w.2]! H35Sq.cert.reps[r.val]!.cfg=R.cfg ∧
      H35Recipe.digits p H35Sq.cert.reps[r.val]!.counts=numbers.map R.count
end
end H35SquareGraph.Root
#print axioms H35SquareGraph.Root.counts
