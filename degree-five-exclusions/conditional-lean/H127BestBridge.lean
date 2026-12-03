import H127BestCNF
import H127BestStats
open Finset SimpleGraph
open private H35c.adj_active H35c.mem_nbr from H35_131c
namespace H127Edge
open H127 H127Circuit H35Gadgets H127SAT H127Fine H127Twin H127Number
namespace Compatible
variable {p : Frame} {m : Matrix p.shape} (P : Compatible p m)
include P
lemma best_rows_sound (bd : ∀ x y,commonN m x y≤5)
    (best : ∀ u v, (p.regular=true ∨ label p u=.root false) → m u v=true →
      matrixCross m u v ≤ p.edges.length ∧
      (p.edges.length ≤ matrixCross m u v → (sites p.shape).countP (admissibleMark m u v) ≤ p.special.length)) :
    ∀ c∈bestRows p (read (table (arc p))),clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  simp only [bestRows,read_table_fn,List.map_map,Function.comp_def] at hc
  obtain ⟨⟨u,v⟩,_,hc⟩ := List.mem_flatMap.mp hc
  split at hc
  next => contradiction
  next hab =>
    have hel : p.regular=true ∨ label p u=.root false := by
      by_cases hr : p.regular=true
      · exact .inl hr
      · exact .inr (by simpa [hr] using hab)
    let g := assignment m
    let cs := if p.free then ([] : List Wire) else bestCross p (arc p)
      (fun x y j => atLeast j (commonBits p.shape (arc p) x y)) u v
    let ms := bestMarks p (arc p) (nearBit p.shape (arc p)) (fun x y =>
      atLeast 2 (commonBits p.shape (arc p) x y)) u v
    change c∈[(arc p u v).neg :: upper p.edges.length cs,
      [(arc p u v).neg,(atLeast p.edges.length cs).neg,(atLeast (p.special.length+1) ms).neg]] at hc
    have hcross : cs.countP (val g) ≤ matrixCross m u v := by
      dsimp only [cs,g]
      split
      · simp
      · exact (cross_le P u v bd).le
    have hmarks := marks_le P u v
    change ms.countP (val g)≤_ at hmarks
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    have ha : val g (arc p u v)=m u v := eval_edge P u v
    rcases hc with rfl|rfl
    · simp only [upper,row_iff,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,
        val_neg,val_atLeast,Bool.not_eq_true',decide_eq_false_iff_not]
      change val g (arc p u v) = false ∨ ¬ p.edges.length+1 ≤ cs.countP (val g)
      rw [ha]
      cases hv : m u v
      · exact .inl rfl
      · have h := hcross.trans (best u v hel hv).1
        exact .inr (by omega)
    · simp only [row_iff,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,
        val_neg,val_atLeast,Bool.not_eq_true',decide_eq_false_iff_not]
      change val g (arc p u v) = false ∨ ¬ p.edges.length ≤ cs.countP (val g) ∨
        ¬ p.special.length+1 ≤ ms.countP (val g)
      rw [ha]
      cases hv : m u v
      · exact .inl rfl
      · by_cases ht : p.edges.length ≤ cs.countP (val g)
        · have h := (best u v hel hv).2 (ht.trans hcross)
          exact .inr (.inr (by omega))
        · exact .inr (.inl ht)

end Compatible
variable {p : Frame} {m : Matrix p.shape} (P : Fits p m)
include P
lemma best_rows_sound (bd : ∀ x y,commonN m x y≤5)
    (best : ∀ u v, (p.regular=true ∨ label p u=.root false) → m u v=true →
      matrixCross m u v ≤ p.edges.length ∧
      (p.edges.length ≤ matrixCross m u v → (sites p.shape).countP (admissibleMark m u v) ≤ p.special.length)) :
    ∀ c∈bestRows p (read (table (arc p))),clauseTrue (Node.read (assignment m)) c := Compatible.best_rows_sound P.compatible bd best

lemma best_model (bd : ∀ x y,commonN m x y≤5)
    (best : ∀ u v, (p.regular=true ∨ label p u=.root false) → m u v=true →
      matrixCross m u v ≤ p.edges.length ∧
      (p.edges.length ≤ matrixCross m u v → (sites p.shape).countP (admissibleMark m u v) ≤ p.special.length)) :
    ∃ σ,Satisfies (optimized p) σ := by
  apply H127Circuit.model _ (assignment m)
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · exact rows_sound P c h
  · exact best_rows_sound P bd best c h

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit P
lemma cross_transport (e : Ix p ≃ ↥(live G)) (u v : Ix p) (had : G.Adj (vertex G e u) (vertex G e v)) :
    matrixCross (matrix G e) u v = rootCross G (vertex G e u) (vertex G e v) := by
  rw [rootCross_sum G had]
  apply named_sum G e _ ((List.nodup_finRange _).filter _) _ (fun z h => first_live G _ (mem_erase.mp h).2)
  · intro i
    simp [mem_A,(v_inj G e).eq_iff]
  · intro i _
    rw [named_common]

lemma marks_transport (e : Ix p ≃ ↥(live G)) (u v : Ix p) :
    (sites p.shape).countP (admissibleMark (matrix G e) u v) = rootMarked G (vertex G e u) (vertex G e v) := by
  apply named_count G e _ _ (filter_subset _ _)
  intro i
  simp [admissibleMark,named_common,(v_inj G e).eq_iff,v_mem,matrix]

end H127Edge
