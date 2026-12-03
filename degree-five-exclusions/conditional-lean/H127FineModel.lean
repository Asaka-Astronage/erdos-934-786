import H127Fine
import H127Model

namespace H127Fine
open H127SAT H127Circuit H35Gadgets

@[simp] lemma read_table_fn {n k : Nat} (f : Fin n → Fin k → α) : read (table f) = f := by
  funext x y; exact read_table f x y

def atTwo {s : Shape} (m : Matrix s) (u x : Id s) :=
  decide (u ≠ x) && isNear m u x && !(m u x)

def innerMark {s : Shape} (m : Matrix s) (u : Id s) (xy : Id s × Id s) :=
  m xy.1 xy.2 && (atTwo m u xy.1 && atTwo m u xy.2)

structure FitsFine (f : Spec) (m : Matrix f.base) : Prop extends Basic f.base m where
  permitted : ∀ x y, permits f.base (get f) x y = false → m x y = false
  spokeNear : ∀ x y i, tag f.base x = .spoke i → (tag f.base y).outer = true →
    isNear m x y = decide (get f y i > 0)
  directions : ∀ x ∈ outside f.base, ∀ i,
    (children f.base i).countP (m x) = get f x i
  internal : ∀ x ∈ outside f.base, (outside f.base).countP (m x) =
    (degreeRange f.base (tag f.base x)).1 - ((List.finRange 4).map (get f x)).sum
  childOut : f.base.innerArcs=0 → f.base.lowSecond=0 → ∀ x ∈ second f.base,
    (outside f.base).countP (m x)=4
  reps : ∀ x, repN m x ≤ 3 ∧ (isLow f.base x=true → repN m x=0) ∧
    (∀ u, isLow f.base u=true → m x u=true → repN m x ≤ if f.base.labels.size=51 then 2 else 1) ∧
    (f.base.labels.size=52 → f.base.triangleFree=true → f.base.lowSecond=0 →
       f.base.labels.toList.count .low=1 → ∀ u, isLow f.base u=true → isNear m x u=true → repN m x ≤ 2)
  inner : f.base.labels.size=52 → ∀ u ∈ outside f.base, tag f.base u = .low →
    (((sites f.base).product (sites f.base)).countP fun xy => decide (xy.1 < xy.2) && innerMark m u xy) ≤ 1

lemma isNear_symm {s : Shape} {m : Matrix s} (P : Basic s m) (x y : Id s) : isNear m x y = isNear m y x := by
  simp only [isNear,commonN,P.symm x y,Bool.and_comm (m x _) (m y _)] <;> rfl

theorem eval_arc {f : Spec} {m : Matrix f.base} (P : FitsFine f m) (x y) :
    val (assignment m) (arc f.base (get f) x y) = m x y := by
  unfold arc
  split
  · exact eval_edge P.toBasic x y
  next h => simpa using (P.permitted x y (by simpa using h)).symm

theorem eval_projected {f : Spec} {m : Matrix f.base} (P : FitsFine f m) (x y) :
    val (assignment m) (projectedNear f.base (get f) (arc f.base (get f)) x y) = isNear m x y := by
  have hn : val (assignment m) (nearBit f.base (arc f.base (get f)) x y) = isNear m x y := by
    simp [nearBit,commonBits,List.any_map,Function.comp_def,eval_arc P,isNear,commonN,any_iff_count]
  unfold projectedNear
  split
  · split
    · exact (P.spokeNear x y _ (by assumption) (by assumption)).symm
    · exact hn
  · split
    · exact ((isNear_symm P.toBasic x y).trans (P.spokeNear y x _ (by assumption) (by assumption))).symm
    · exact hn
  next => exact hn

lemma countP_flat {α β : Type} (p : β → Bool) (g : α → List β) (xs : List α) :
    (xs.flatMap g).countP p = (xs.map (fun x => (g x).countP p)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

lemma count_reps {s : Shape} {m : Matrix s} (g : Nat → Bool) (a : Id s → Id s → Wire)
    (ha : ∀ x y, val g (a x y)=m x y) (x y) :
    (repeats s a x y).countP (val g)=rep m x y := by
  by_cases h : x=y
  · simp [repeats,rep,h]
  · have hc : (commonBits s a x y).countP (val g) = commonN m x y := by
      simp [commonBits,countP_map_val,Function.comp_def,ha,commonN]
    cases hm : m x y <;> simp [repeats,rep,h,hm,List.countP_cons,ha,hc] <;> split_ifs <;> omega

lemma upper_sound {g : Nat → Bool} {n : Nat} {xs : List Wire} (h : xs.countP (val g) ≤ n) :
    clauseTrue (Node.read g) (upper n xs) := by simp [upper,row_iff]; omega

theorem reps_sound {f : Spec} {m : Matrix f.base} (P : FitsFine f m) :
    ∀ c ∈ repRows f.base (arc f.base (get f)) (projectedNear f.base (get f) (arc f.base (get f))),
      clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  obtain ⟨x,_,hc⟩ := List.mem_flatMap.mp hc
  dsimp only at hc
  try simp only [read_table_fn] at hc
  have hr := P.reps x
  have hh : ((sites f.base).flatMap (repeats f.base (arc f.base (get f)) x)).countP (val (assignment m)) = repN m x := by
    simp only [countP_flat,count_reps _ _ (eval_arc P),repN]
  split at hc
  next h => obtain rfl := List.mem_singleton.mp hc; exact upper_sound (by rw [hh,hr.2.1 h])
  next =>
    rcases List.mem_append.mp hc with hc | hc
    · obtain rfl := List.mem_singleton.mp hc; exact upper_sound (hh.trans_le hr.1)
    · obtain ⟨u,hu,hc⟩ := List.mem_flatMap.mp hc
      have hu := (List.mem_filter.mp hu).2
      rcases List.mem_append.mp hc with hc | hc
      · obtain rfl := List.mem_singleton.mp hc
        cases he : m x u
        · simp [row_iff,eval_arc P,he]
        · have hb := hr.2.2.1 u hu he
          simp [row_iff,eval_arc P,he,hh]
          split at hb <;> split <;> simp_all <;> omega
      · split at hc
        next h =>
          obtain rfl := List.mem_singleton.mp hc
          simp only [Bool.and_eq_true,decide_eq_true_eq] at h
          obtain ⟨⟨⟨hN,ht⟩,hc⟩,hl⟩ := h
          cases he : isNear m x u
          · simp [row_iff,eval_projected P,he]
          · have hb := hr.2.2.2 hN ht hc hl u hu he
            simp [row_iff,eval_projected P,he,hh]; omega
        next => contradiction

lemma countP_le {α : Type*} (xs : List α) (p q : α → Bool)
    (h : ∀ x, p x=true → q x=true) : xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x
    cases hp : p x <;> cases hq : q x <;> simp_all [List.countP_cons] <;> omega

lemma selectedPairs (s : Shape) (a : Id s → Id s → Wire) (p : Id s × Id s → Bool) :
    (edgeList s a).countP p ≤ ((sites s).product (sites s)).countP (fun xy => decide (xy.1<xy.2) && p xy) := by
  simp only [edgeList,List.product,countP_flat,List.countP_map,Function.comp_def,List.countP_filter]
  apply List.sum_le_sum
  intro x hx
  apply countP_le
  intro y hy
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hy ⊢
  exact ⟨hy.2.1,hy.1⟩

theorem inner_sound {f : Spec} {m : Matrix f.base} (P : FitsFine f m) :
    ∀ c ∈ lowInner f.base (arc f.base (get f)) (projectedNear f.base (get f) (arc f.base (get f))),
      clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  unfold lowInner at hc
  split at hc
  next hn =>
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
    obtain ⟨hu,hut⟩ := List.mem_filter.mp hu
    apply upper_sound
    have ht (x : Id f.base) : val (assignment m)
        (if u=x then Lit.fixed false else conj (projectedNear f.base (get f) (arc f.base (get f)) u x)
          (arc f.base (get f) u x).neg) = atTwo m u x := by
      by_cases h : u=x <;> simp [h,atTwo,eval_projected P,eval_arc P]
    rw [countP_map_val]
    simp only [val_conj,ht,eval_arc P]
    exact (selectedPairs _ _ (innerMark m u)).trans (P.inner hn u hu (by simpa using hut))
  next => contradiction

theorem demands_sound {f : Spec} {m : Matrix f.base} (P : FitsFine f m) :
    ∀ c ∈ demands f.base (get f) (arc f.base (get f)), clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  obtain ⟨x,hx,hc⟩ := List.mem_flatMap.mp hc
  rcases List.mem_append.mp hc with hc | hc
  · have he := P.internal x hx
    apply bounds_sound _ _ c hc <;> simp only [countP_map_val,eval_arc P,he,le_refl]
  · obtain ⟨i,_,hc⟩ := List.mem_flatMap.mp hc
    apply bounds_sound _ _ c hc <;> simp only [countP_map_val,eval_arc P,P.directions x hx,le_refl]

theorem child_sound {f : Spec} {m : Matrix f.base} (P : FitsFine f m) :
    ∀ c ∈ childDegrees f.base (arc f.base (get f)), clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  unfold childDegrees at hc
  split at hc
  next h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨x,hx,hc⟩ := List.mem_flatMap.mp hc
    apply bounds_sound _ _ c hc <;> simp only [countP_map_val,eval_arc P,P.childOut h.1 h.2 x hx,le_refl]
  next => contradiction

theorem rows_valid {f : Spec} {m : Matrix f.base} (P : FitsFine f m) :
    ∀ c∈rows f,clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  simp only [rows,read_table_fn,List.mem_append] at hc
  rcases hc with (((((hc|hc)|hc)|hc)|hc)|hc)|hc
  · exact degrees_sound P.toBasic _ (eval_arc P) c hc
  · exact demands_sound P c hc
  · exact child_sound P c hc
  · exact triangle_sound P.toBasic _ (eval_arc P) c hc
  · exact reps_sound P c hc
  · exact inner_sound P c hc
  · exact far_sound P.toBasic _ (eval_arc P) _ (eval_projected P) c hc

/-- A graph labelled with a fixed outer-direction signature yields a satisfying assignment. -/
theorem model {f : Spec} {m : Matrix f.base} (P : FitsFine f m) :
    ∃ σ, Satisfies (cnf f) σ := by
  apply H127Circuit.model _ (assignment m)
  exact rows_valid P

end H127Fine

#print axioms H127Fine.model
