import H127Template
open Finset
namespace H127SAT
open H35Gadgets H127Circuit

abbrev Matrix (s : Shape) := Id s → Id s → Bool
def commonN {s : Shape} (m : Matrix s) (x y : Id s) :=
  (sites s).countP fun z => m x z && m y z
def isNear {s : Shape} (m : Matrix s) (x y : Id s) :=
  m x y || decide (0 < commonN m x y)
def trueDir {s : Shape} (m : Matrix s) (x : Id s) (i : Fin 4) :=
  (children s i).any (m x)
def nParents {s : Shape} (m : Matrix s) (x : Id s) := (second s).countP (m x)
def nDirs {s : Shape} (m : Matrix s) (x : Id s) := (List.finRange 4).countP (trueDir m x)
def rep {s : Shape} (m : Matrix s) (x y : Id s) :=
  if x=y ∨ m x y then 0 else min 3 (commonN m x y - 1)
def repN {s : Shape} (m : Matrix s) (x : Id s) := ((sites s).map (rep m x)).sum

def lossAt {s : Shape} (m : Matrix s) (x : Id s) :=
  let d := if tag s x = .low then 4 else 5
  let k := nParents m x
  (6-2*(5-d)-k*(d-k)) + (k-nDirs m x)*(d-k)

structure Basic (s : Shape) (m : Matrix s) : Prop where
  symm : ∀ x y, m x y = m y x
  diag : ∀ x, m x x = false
  fixed : ∀ x y b, restricted s (tag s x) (tag s y) = some b → m x y = b
  degrees : ∀ x, let k := (sites s).countP (m x); let b := degreeRange s (tag s x); b.1 ≤ k ∧ k ≤ b.2
  ordinary : ∀ x d, tag s x = .ordinary d → ∀ i : Fin 4, (children s i).countP (m x) = (decide (i ∈ d)).toNat
  cover : ∀ x ∈ outside s, ∀ y ∈ outside s, m x y = true → ∀ i, trueDir m x i || trueDir m y i = true
  triangle : s.triangleFree = true → ∀ x y z, m x y = true → m x z = true → m y z = false
  close : ∀ x y v w, x≠v → x≠w → y≠v → y≠w → m x y = true → m v w = true →
    isNear m x v = true ∨ isNear m x w = true ∨ isNear m y v = true ∨ isNear m y w = true

structure Fits (s : Shape) (m : Matrix s)  : Prop extends Basic s m where
  repeatBounds : s.repeatCap ≠ 0 → ∀ x, repN m x ≤ s.repeatCap ∧
    ((tag s x = .root ∨ tag s x = .low) → repN m x = 0) ∧
    (∀ u, (tag s u = .root ∨ tag s u = .low) → m x u = true → repN m x ≤ 1) ∧
    (∀ u, (tag s u = .root ∨ tag s u = .low) → s.repeatCap=3 → s.triangleFree=true →
      s.lowSecond=0 → s.labels.toList.count .low=1 → s.labels.size=52 →
      isNear m x u = true → repN m x ≤ 2)
  loss : (((outside s).filter fun x => tag s x == .special || tag s x == .low).map (lossAt m)).sum ≤ s.lossCap
  special : ∀ x, tag s x = .special → nParents m x = 2 → nDirs m x < 2

private lemma edgeID_inj (s : Shape) (x y v w : Id s) (h : edgeID s x y=edgeID s v w) :
    (x=v ∧ y=w) ∨ (x=w ∧ y=v) := by
  have h1 := x.isLt
  have h2 := y.isLt
  have h3 := v.isLt
  have h4 := w.isLt
  have hn : 0 < s.labels.size := by omega
  have de (a b : Id s) : edgeID s a b / s.labels.size = min a.val b.val := by
    unfold edgeID
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt (max_lt a.isLt b.isLt),Nat.zero_add]
  have mo (a b : Id s) : edgeID s a b % s.labels.size = max a.val b.val := by
    unfold edgeID
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (max_lt a.isLt b.isLt)]
  have hdiv := (de x y).symm.trans ((congrArg (· / s.labels.size) h).trans (de v w))
  have hmod := (mo x y).symm.trans ((congrArg (· % s.labels.size) h).trans (mo v w))
  simp only [Fin.ext_iff]
  omega

noncomputable def assignment {s : Shape} (m : Matrix s) (n : Nat) : Bool :=
  decide (∃ x y, edgeID s x y = n ∧ m x y=true)

theorem eval_edge {s : Shape} {m : Matrix s} (P : Basic s m) (x y : Id s) :
    val (assignment m) (edge s x y) = m x y := by
  classical
  unfold edge
  split
  · subst y; simp [P.diag]
  · cases hh : restricted s (tag s x) (tag s y) with
    | some b => simp [P.fixed x y b hh]
    | none =>
      simp only [val_atom,assignment]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨v,w,h,hv⟩
        rcases edgeID_inj s v w x y h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hv
        · simpa only [P.symm w v] using hv
      · exact fun hv => ⟨_,_,rfl,hv⟩

lemma countP_map_val {α : Type} (g : Nat → Bool) (f : α → Wire) (xs : List α) :
    (xs.map f).countP (val g) = xs.countP (fun x => val g (f x)) := by
  simp [List.countP_map,Function.comp_def]

lemma any_iff_count {α : Type} (xs : List α) (p : α → Bool) :
    xs.any p = decide (0 < xs.countP p) := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : p x <;> simp [h,List.countP_cons,ih]

theorem eval_dir {s : Shape} {m : Matrix s} (P : Basic s m) (x : Id s) (i : Fin 4) :
    val (assignment m) (dirBit s (edge s) x i) = trueDir m x i := by
  unfold dirBit trueDir
  split
  next ds h =>
    rw [any_iff_count,P.ordinary x ds h]
    by_cases h : i ∈ ds <;> simp [h]
  next => simp [List.any_map,Function.comp_def,eval_edge P]

theorem eval_near {s : Shape} {m : Matrix s} (P : Basic s m) (x y : Id s) :
    val (assignment m) (nearBit s (edge s) x y) = isNear m x y := by
  simp [nearBit,commonBits,List.any_map,Function.comp_def,eval_edge P,isNear,commonN,any_iff_count]

lemma row_iff (g : Nat → Bool) (c : Row) :
    clauseTrue (Node.read g) c ↔ ∃ l ∈ c, val g l=true := Iff.rfl

@[simp] theorem raw_eval_wire (g : Nat → Bool) (l : Wire) :
    Lit.eval (Node.read g) l = val g l := rfl

lemma bounds_sound {g : Nat → Bool} {l h : Nat} {xs : List Wire}
    (lo : l ≤ xs.countP (val g)) (hi : xs.countP (val g) ≤ h) :
    ∀ c ∈ bounds l h xs, clauseTrue (Node.read g) c := by
  intro c hc
  simp only [bounds,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> simp [lower,upper,row_iff,lo,hi]

theorem degrees_sound_of {s : Shape} {m : Matrix s} (P : ∀ x, let k := (sites s).countP (m x); let b := degreeRange s (tag s x); b.1 ≤ k ∧ k ≤ b.2)
    (a : Id s → Id s → Wire) (he : ∀ x y, val (assignment m) (a x y) = m x y) :
    ∀ c ∈ degreeRows s a, clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  obtain ⟨x,_,hc⟩ := List.mem_flatMap.mp hc
  have hh := P x
  apply bounds_sound (l:=(degreeRange s (tag s x)).1) (h:=(degreeRange s (tag s x)).2) _ _ c hc
  · simpa only [countP_map_val,he] using hh.1
  · simpa only [countP_map_val,he] using hh.2

theorem degrees_sound {s : Shape} {m : Matrix s} (P : Basic s m)
    (a : Id s → Id s → Wire) (he : ∀ x y, val (assignment m) (a x y) = m x y) :
    ∀ c ∈ degreeRows s a, clauseTrue (Node.read (assignment m)) c := degrees_sound_of P.degrees a he

theorem parents_sound {s : Shape} {m : Matrix s} (P : Basic s m) :
    ∀ c ∈ parentRows s (edge s), clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  obtain ⟨x,_,hc⟩ := List.mem_flatMap.mp hc
  split at hc
  next ds he =>
    obtain ⟨i,_,hc⟩ := List.mem_flatMap.mp hc
    have hh := P.ordinary x ds he i
    apply bounds_sound (l:=(decide (i ∈ ds)).toNat) (h:=(decide (i ∈ ds)).toNat) _ _ c hc
    · simpa only [countP_map_val,eval_edge P] using hh.ge
    · simpa only [countP_map_val,eval_edge P] using hh.le
  next => contradiction

theorem cover_sound {s : Shape} {m : Matrix s} (P : Basic s m) :
    ∀ c ∈ coverRows s (edge s) (dirBit s (edge s)), clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  obtain ⟨x,hx,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨y,hy,hc⟩ := List.mem_flatMap.mp hc
  split at hc
  next =>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    cases hh : m x y
    · simp [row_iff,eval_edge P,hh]
    · have h := P.cover x hx y hy hh i
      simpa [row_iff,eval_edge P,eval_dir P,hh] using h
  next => contradiction

theorem triangle_sound_of {s : Shape} {m : Matrix s} (P : s.triangleFree = true → ∀ x y z, m x y = true → m x z = true → m y z = false)
    (a : Id s → Id s → Wire) (he : ∀ x y, val (assignment m) (a x y) = m x y) :
    ∀ c ∈ triangleRows s a, clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  unfold triangleRows at hc
  split at hc
  next h =>
    obtain ⟨⟨x,y⟩,_,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hc
    have ht := P h x y z
    cases h1 : m x y <;> cases h2 : m x z <;> simp_all [row_iff,he]
  next => contradiction

theorem triangle_sound {s : Shape} {m : Matrix s} (P : Basic s m)
    (a : Id s → Id s → Wire) (he : ∀ x y, val (assignment m) (a x y) = m x y) :
    ∀ c ∈ triangleRows s a, clauseTrue (Node.read (assignment m)) c := triangle_sound_of P.triangle a he

theorem far_sound_of {s : Shape} {m : Matrix s} (P : ∀ x y v w, x≠v → x≠w → y≠v → y≠w → m x y = true → m v w = true → isNear m x v = true ∨ isNear m x w = true ∨ isNear m y v = true ∨ isNear m y w = true)
    (a : Id s → Id s → Wire) (he : ∀ x y, val (assignment m) (a x y) = m x y)
    (dist : Id s → Id s → Wire) (hn : ∀ x y, val (assignment m) (dist x y) = isNear m x y) :
    ∀ c ∈ farRows s a dist, clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  obtain ⟨⟨⟨x,y⟩,i⟩,_,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨⟨v,w⟩,_,hc⟩ := List.mem_filterMap.mp hc
  dsimp only at hc
  by_cases hd : x≠v ∧ x≠w ∧ y≠v ∧ y≠w
  · rw [if_pos hd] at hc
    obtain ⟨h1,h2,h3,h4⟩ := hd
    obtain rfl := Option.some.inj hc
    cases hxy : m x y <;> cases hvw : m v w <;> simp [row_iff,he,hn,hxy,hvw]
    exact P x y v w h1 h2 h3 h4 hxy hvw
  · simp [hd] at hc

theorem far_sound {s : Shape} {m : Matrix s} (P : Basic s m)
    (a : Id s → Id s → Wire) (he : ∀ x y, val (assignment m) (a x y) = m x y)
    (dist : Id s → Id s → Wire) (hn : ∀ x y, val (assignment m) (dist x y) = isNear m x y) :
    ∀ c ∈ farRows s a dist, clauseTrue (Node.read (assignment m)) c := far_sound_of P.close a he dist hn

end H127SAT
