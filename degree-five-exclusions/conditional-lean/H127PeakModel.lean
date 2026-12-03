import H127PeakEncoding
import H127PeakRoot
import H127BestBridge
open Finset SimpleGraph
namespace H127Edge
open H127 H127Circuit H127SAT H127Fine H127Twin H35Gadgets H127Number
variable {p : Frame} {m : Matrix p.shape} (P : Fits p m)
include P
lemma peak_local_sound (bd : ∀ x y,commonN m x y ≤ 5)
    (best : ∀ u v,label p u=.root false → m u v=true → matrixCross m u v ≤ p.edges.length ∧
      (p.edges.length ≤ matrixCross m u v → (sites p.shape).countP (admissibleMark m u v) ≤ p.special.length)) :
    ∀ c∈peakLocal p (arc p),clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  simp only [peakLocal,read_table_fn,List.map_map,Function.comp_def] at hc
  obtain ⟨⟨u,v⟩,_,hc⟩ := List.mem_flatMap.mp hc
  split at hc
  next => contradiction
  next hab =>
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
    change ms.countP (val g) ≤ _ at hmarks
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    have ha : val g (arc p u v)=m u v := eval_edge P u v
    rcases hc with rfl|rfl
    · simp only [upper,row_iff,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,
        val_neg,val_atLeast,Bool.not_eq_true',decide_eq_false_iff_not]
      change val g (arc p u v) = false ∨ ¬ p.edges.length+1 ≤ cs.countP (val g)
      rw [ha]
      cases hv : m u v
      · exact .inl rfl
      · have h := hcross.trans (best u v (by simpa using hab) hv).1
        exact .inr (by omega)
    · simp only [row_iff,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,
        val_neg,val_atLeast,Bool.not_eq_true',decide_eq_false_iff_not]
      change val g (arc p u v) = false ∨ ¬ p.edges.length ≤ cs.countP (val g) ∨
        ¬ p.special.length+1 ≤ ms.countP (val g)
      rw [ha]
      cases hv : m u v
      · exact .inl rfl
      · by_cases ht : p.edges.length ≤ cs.countP (val g)
        · have h := (best u v (by simpa using hab) hv).2 (ht.trans hcross)
          exact .inr (.inr (by omega))
        · exact .inr (.inl ht)

lemma peak_counts_sound (hm : ∀ x,repN m x ≤ excess p false ∧
    (excess p false ≤ repN m x → allInner (m:=m) x ≤ innerN (m:=m) false)) :
    ∀ c∈peakCounts p (arc p) (nearBit p.shape (arc p)),clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  simp only [peakCounts,read_table_fn] at hc
  obtain ⟨x,_,hc⟩ := List.mem_flatMap.mp hc
  let g := assignment m
  let a := arc p
  let near := nearBit p.shape a
  let bb := fun y => if x=y then Lit.fixed false else conj (near x y) (a x y).neg
  let inner := (edgeList p.shape a).map fun (y,z) => conj (a y z) (conj (bb y) (bb z))
  let rr := (sites p.shape).flatMap (repeats p.shape a x)
  let base := (pairs (second p false)).map (fun (y,z) => a y z)
  have hr : rr.countP (val g)=repN m x := by simp [rr,g,a,countP_flat,count_reps _ _ (eval_edge P),repN]
  have hb (i) : val g (bb i)=atTwo m x i := by
    by_cases he : x=i <;> simp [bb,he,atTwo,g,a,near,eval_near P,eval_edge P,Ne.symm]
  have hi : inner.countP (val g) ≤ allInner (m:=m) x := by
    unfold inner allInner
    rw [List.countP_map]
    simp only [Function.comp_def,val_conj,hb,show ∀ y z, val g (a y z)=m y z from eval_edge P,Bool.and_assoc]
    exact List.Sublist.countP_le (edges_sub p.shape a)
  have hu : base.countP (val g)=innerN (m:=m) false := by
    simp [base,g,a,innerN,List.countP_map,Function.comp_def,eval_edge P]
  rcases List.mem_cons.mp hc with rfl|hc
  · exact upper_sound (hr.trans_le (hm x).1)
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    change clauseTrue (Node.read g) [(atLeast (excess p false) rr).neg,(atLeast (j+1) inner).neg,atLeast (j+1) base]
    simp only [row_iff,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,val_neg,val_atLeast,
      Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,hr,hu]
    have := (hm x).2; omega

lemma peak_model (bd : ∀ x y,commonN m x y ≤ 5)
    (hm : ∀ x,repN m x ≤ excess p false ∧ (excess p false ≤ repN m x → allInner (m:=m) x ≤ innerN (m:=m) false))
    (best : ∀ u v,label p u=.root false → m u v=true → matrixCross m u v ≤ p.edges.length ∧
      (p.edges.length ≤ matrixCross m u v → (sites p.shape).countP (admissibleMark m u v) ≤ p.special.length)) :
    ∃ σ,Satisfies (peakCNF p) σ := by
  apply H127Circuit.model _ (assignment m)
  simp only [List.mem_append,read_table_fn]
  intro c hc
  rcases hc with (h|h)|h
  · exact rows_sound P c h
  · exact peak_counts_sound P hm c h
  · exact peak_local_sound P bd best c h
end H127Edge
#print axioms H127Edge.peak_model
