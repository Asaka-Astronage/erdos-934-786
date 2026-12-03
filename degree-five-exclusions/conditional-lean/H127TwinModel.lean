import H127Twin
import H127Numbering

open private H127SAT.edgeID_inj from H127Model
namespace H127Twin
open H127SAT H127Fine H127Circuit H35Gadgets

def rank (p : Chart) (m : Matrix p.shape) := (upperPairs p).map fun (i,j) => (m i j).toNat
def vec {p : Chart} (m : Matrix p.shape) (s : Side) (x : Ix p) (i : Arm) :=
  (branches p s i).any (m x)
def arity {p : Chart} (m : Matrix p.shape) (s : Side) (x : Ix p) := (second p s).countP (m x)
def dirCount {p : Chart} (m : Matrix p.shape) (s : Side) (x : Ix p) := (List.finRange 4).countP (vec m s x)
def cost (d k t : Nat) := (6-2*(5-d)-k*(d-k))+(k-t)*(d-k)

structure Good (p : Chart) (m : Matrix p.shape) : Prop where
  symm : ∀ x y, m x y=m y x
  diag : ∀ x, m x x=false
  fixed : ∀ x y b, allowed p.matched (color p x) (color p y)=some b → m x y=b
  degree : ∀ x, let k := (sites p.shape).countP (m x); let b := degreeRange p.shape (tag p.shape x); b.1 ≤ k ∧ k ≤ b.2
  cover : ∀ s, ∀ x ∈ outer p s, ∀ y ∈ outer p s, m x y=true → ∀ i, vec m s x i || vec m s y i=true
  parents : ∀ s, ∀ x ∈ outer p s, arity m s x ≤ if (color p x).low then 4 else 5
  loss : ∀ s, ((outer p s).map fun x => cost (if (color p x).low then 4 else 5) (arity m s x) (dirCount m s x)).sum≤4
  triangle : p.shape.triangleFree=true → ∀ x y z, m x y=true → m x z=true → m y z=false
  repetition : ∀ x, repN m x ≤ 3 ∧ ((color p x).low=true → repN m x=0) ∧
    (∀ u, (color p u).low=true → m x u=true → repN m x ≤ 1) ∧
    (p.triangularFree=true → ∀ u, (color p u).low=true → isNear m x u=true → repN m x≤2)
  lowFar : p.separated=true → ∀ x y, x<y → (color p x).low=true → (color p y).low=true → isNear m x y=false
  inner : ∀ u, (color p u).low=true → ∀ x y, atTwo m u x=true → atTwo m u y=true → m x y=false
  maximal : ∀ x y, color p x=color p y → rank p (fun i j => m (Equiv.swap x y i) (Equiv.swap x y j)) ≤ rank p m
  close : ∀ x y v w, x≠v → x≠w → y≠v → y≠w → m x y=true → m v w=true →
    isNear m x v=true ∨ isNear m x w=true ∨ isNear m y v=true ∨ isNear m y w=true

variable {p : Chart} {m : Matrix p.shape} (P : Good p m)
include P

theorem eval_arc (x y) : val (assignment m) (arc p x y)=m x y := by
  classical
  unfold arc
  split
  · subst y; simp [P.diag]
  · cases h : allowed p.matched (color p x) (color p y) with
    | some b => simp [P.fixed x y b h]
    | none =>
      simp only [val_atom,assignment]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨u,v,he,hv⟩
        rcases H127SAT.edgeID_inj p.shape u v x y he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hv
        · simpa only [P.symm u v] using hv
      · exact fun h => ⟨_,_,rfl,h⟩

theorem eval_near (x y) : val (assignment m) (nearBit p.shape (arc p) x y)=isNear m x y := by
  simp [nearBit,commonBits,Function.comp_def,eval_arc P,isNear,commonN,any_iff_count]

theorem eval_dir (s x i) : val (assignment m) (dBit p (arc p) s x i) = vec m s x i := by
  simp [dBit,vec,Function.comp_def,eval_arc P]

omit P in
lemma lexBit_true (g : Nat → Bool) (xs : List (Wire × Wire))
    (h : (xs.map fun t => (val g t.2).toNat) ≤ (xs.map fun t => (val g t.1).toNat)) :
    val g (lexBit xs)=true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨l,r⟩ := a
    simp only [List.map_cons] at h
    have tail {a : Nat} {u v : List Nat} (hs : a::u ≤ a::v) : u≤v :=
      le_of_not_gt fun he => (not_lt_of_ge hs) (List.Lex.cons he)
    by_cases he : l=r
    · subst r; simp only [lexBit,ite_true]; exact ih (tail h)
    · cases hl : val g l <;> cases hr : val g r <;> simp [lexBit,he,hl,hr] <;>
        simp only [hl,hr,Bool.toNat_false,Bool.toNat_true] at h
      · exact ih (tail h)
      · exact (not_lt_of_ge h) (List.Lex.rel (by decide : (0:Nat)<1))
      · exact ih (tail h)

theorem order_sound : ∀ c ∈ orderRows p (arc p), clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  obtain ⟨x,_,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨y,_,hc⟩ := List.mem_filterMap.mp hc
  split at hc
  next h =>
    obtain rfl := Option.some.inj hc
    apply (row_iff ..).mpr
    refine ⟨_,List.mem_singleton_self _,lexBit_true _ _ ?_⟩
    simpa [List.map_map,Function.comp_def,eval_arc P,rank] using P.maximal x y h.2
  next => contradiction

theorem cover_sound (s : Side) : ∀ c ∈ cover p (arc p) s (dBit p (arc p) s),
    clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  obtain ⟨x,hx,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨y,hy,hc⟩ := List.mem_flatMap.mp hc
  split at hc
  next =>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    cases hh : m x y
    · simp [row_iff,eval_arc P,hh]
    · simpa [row_iff,eval_arc P,eval_dir P,hh] using P.cover s x hx y hy hh i
  next => contradiction

theorem reps_sound : ∀ c ∈ repeated p (arc p) (nearBit p.shape (arc p)),
    clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  obtain ⟨x,_,hc⟩ := List.mem_flatMap.mp hc
  dsimp only at hc
  simp only [read_table_fn] at hc
  have h := P.repetition x
  have hh : ((sites p.shape).flatMap (repeats p.shape (arc p) x)).countP (val (assignment m)) = repN m x := by
    simp only [countP_flat,count_reps _ _ (eval_arc P),repN]
  split at hc
  next he =>
    obtain rfl := List.mem_singleton.mp hc
    exact upper_sound (by rw [hh,h.2.1 he])
  next =>
    rcases List.mem_append.mp hc with hc|hc
    · obtain rfl := List.mem_singleton.mp hc; exact upper_sound (hh.trans_le h.1)
    · obtain ⟨u,hu,hc⟩ := List.mem_flatMap.mp hc
      have hu := (List.mem_filter.mp hu).2
      rcases List.mem_append.mp hc with hc|hc
      · obtain rfl := List.mem_singleton.mp hc
        cases he : m x u
        · simp [row_iff,eval_arc P,he]
        · have := h.2.2.1 u hu he
          simp [row_iff,eval_arc P,he,hh]; omega
      · split at hc
        next ht =>
          obtain rfl := List.mem_singleton.mp hc
          cases he : isNear m x u
          · simp [row_iff,eval_near P,he]
          · have := h.2.2.2 ht u hu he
            simp [row_iff,eval_near P,he,hh]; omega
        next => contradiction

omit P in
lemma rangeOnly (a n : Nat) (f : Nat → Nat) :
    ((List.range n).map fun j => if a=j then f j else 0).sum = if a<n then f a else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    by_cases he : a=n
    · simp [he]
    · by_cases h : a<n <;> simp [he,h,show (a<n+1) ↔ a<n by omega]

omit P in
lemma missingSum (n t c : Nat) : ((List.range n).map fun j => if t≤j then c else 0).sum = (n-t)*c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    by_cases h : t≤n
    · simp [h,show n+1-t = n-t+1 by omega,Nat.add_mul]
    · simp [h,Nat.sub_eq_zero_of_le (by omega : n≤t),Nat.sub_eq_zero_of_le (by omega : n+1≤t)]

def terms (d : Nat) (pr ds : List Wire) : List Wire :=
  (List.range (d+1)).flatMap fun k =>
    let eq := equalCount k pr
    List.replicate (6-2*(5-d)-k*(d-k)) eq ++
      (List.range k).flatMap fun j => List.replicate (d-k) (conj eq (atLeast (j+1) ds).neg)

omit P in
lemma eval_terms (g : Nat → Bool) (d : Nat) (pr ds : List Wire) (ha : pr.countP (val g)≤d) :
    (terms d pr ds).countP (val g) = cost d (pr.countP (val g)) (ds.countP (val g)) := by
  let a := pr.countP (val g)
  let t := ds.countP (val g)
  unfold terms
  rw [countP_flat]
  calc
    _ = ((List.range (d+1)).map (fun k => if a=k then cost d k t else 0)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro k hk
      simp only [List.countP_append,List.countP_replicate,countP_flat,val_conj,val_neg,val_atLeast,val_equalCount]
      change (if decide (a=k) then _ else _) + ((List.range k).map _).sum = _
      by_cases h : a=k
      · have hak : pr.countP (val g)=k := h
        simp only [h,hak,decide_true,ite_true,Bool.true_and,cost]
        congr 1
        convert missingSum k t (d-k) using 2
        apply List.map_congr_left
        intro j _
        change (if !decide (j+1≤t) then d-k else 0) = if t≤j then d-k else 0
        by_cases ht : t≤j <;> simp [ht,show (j+1≤t) ↔ ¬t≤j by omega]
      · have hak : pr.countP (val g)≠k := h
        simp [h,hak]
    _ = _ := by rw [rangeOnly,if_pos (by change pr.countP (val g)<d+1; omega)]

theorem loss_sound (s : Side) : clauseTrue (Node.read (assignment m)) (loss p (arc p) s (dBit p (arc p) s)) := by
  apply upper_sound
  change (((outer p s).flatMap fun x => terms _ ((second p s).map (arc p x))
    ((List.finRange 4).map (dBit p (arc p) s x)))).countP (val (assignment m)) ≤ 4
  rw [countP_flat]
  apply le_trans _ (P.loss s)
  apply List.sum_le_sum
  intro x hx
  have h1 : ((second p s).map (arc p x)).countP (val (assignment m)) = arity m s x := by
    simp only [countP_map_val,eval_arc P,arity]
  have h2 : ((List.finRange 4).map (dBit p (arc p) s x)).countP (val (assignment m))=dirCount m s x := by
    simp only [countP_map_val,eval_dir P,dirCount]
  rw [eval_terms _ _ _ _ (h1.trans_le (P.parents s x hx)),h1,h2]

theorem low_sound : ∀ c ∈ otherLows p (arc p) (nearBit p.shape (arc p)),
    clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  obtain ⟨u,hu,hc⟩ := List.mem_flatMap.mp hc
  have hu := (List.mem_filter.mp hu).2
  rcases List.mem_append.mp hc with hc|hc
  · split at hc
    next hs =>
      obtain ⟨w,hw,hc⟩ := List.mem_filterMap.mp hc
      split at hc
      next hlt =>
        obtain rfl := Option.some.inj hc
        simp [row_iff,eval_near P,P.lowFar hs u w hlt hu (List.mem_filter.mp hw).2]
      next => contradiction
    next => contradiction
  · split at hc
    next =>
      obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp hc
      have ht (z : Ix p) : val (assignment m)
          (if z=u then Lit.fixed false else conj (nearBit p.shape (arc p) u z) (arc p u z).neg) = atTwo m u z := by
        by_cases h : z=u <;> simp [h,atTwo,Ne.symm,eval_near P,eval_arc P]
      have h := P.inner u hu x y
      simp only [row_iff,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,val_neg,ht,eval_arc P,
        exists_eq_left]
      cases he : m x y <;> cases hx : atTwo m u x <;> cases hy : atTwo m u y <;>
        simp_all
    next => contradiction

theorem model : ∃ σ, Satisfies (cnf p) σ := by
  apply H127Circuit.model _ (assignment m)
  intro c hc
  simp only [rows,read_table_fn,List.mem_append] at hc
  rcases hc with (((((hc|hc)|hc)|hc)|hc)|hc)|hc
  · exact degrees_sound_of P.degree _ (eval_arc P) c hc
  · obtain ⟨s,_,hc⟩ := List.mem_flatMap.mp hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact loss_sound P s
    · exact cover_sound P s c hc
  · exact triangle_sound_of P.triangle _ (eval_arc P) c hc
  · exact reps_sound P c hc
  · exact low_sound P c hc
  · exact order_sound P c hc
  · exact far_sound_of P.close _ (eval_arc P) _ (eval_near P) c hc

end H127Twin
#print axioms H127Twin.model
