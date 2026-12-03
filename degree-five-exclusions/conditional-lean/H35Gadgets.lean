import Mathlib

/-! Local extension proofs for the cardinality and ordering clauses of the
rooted DIMACS encoder. A block has public literals and fresh private cells. -/

namespace H35Gadgets

inductive Lit (α : Type) where
  | fixed (b : Bool)
  | var (id : α) (positive : Bool)
  deriving Inhabited, DecidableEq, Repr

def Lit.neg : Lit α → Lit α
  | .fixed b => .fixed (!b)
  | .var i s => .var i (!s)

def Lit.map (f : α → β) : Lit α → Lit β
  | .fixed b => .fixed b
  | .var i s => .var (f i) s

def Lit.eval (e : α → Bool) : Lit α → Bool
  | .fixed b => b
  | .var i s => e i == s

@[simp] theorem Lit.eval_fixed (e : α → Bool) (b : Bool) : (Lit.fixed b).eval e = b := rfl

@[simp] theorem Lit.eval_neg (e : α → Bool) (l : Lit α) : l.neg.eval e = !l.eval e := by
  cases l with
  | fixed b => rfl
  | var i s => cases h : e i <;> cases s <;> simp [Lit.eval,Lit.neg,h]

@[simp] theorem Lit.eval_map (e : β → Bool) (f : α → β) (l : Lit α) :
    (l.map f).eval e = l.eval (e ∘ f) := by cases l <;> rfl

abbrev Cell := Nat × Nat
abbrev Port (α : Type) := Sum α Cell
abbrev Local (α : Type) := Lit (Port α)

def parent (l : Lit α) : Local α := l.map Sum.inl
def cell (row col : Nat) : Local α := .var (.inr (row,col)) true
def clauseTrue (e : α → Bool) (c : List (Lit α)) := ∃ l ∈ c, l.eval e = true

structure Block (α : Type) where
  cells : List Cell
  clauses : List (List (Local α))
  required : (α → Bool) → Prop
  model : (α → Bool) → Cell → Bool
  sound : ∀ e, required e → ∀ c ∈ clauses, clauseTrue (Sum.elim e (model e)) c

@[simp] theorem eval_parent (e : α → Bool) (t : Cell → Bool) (l : Lit α) :
    (parent l).eval (Sum.elim e t) = l.eval e := by cases l <;> rfl

@[simp] theorem eval_cell (e : α → Bool) (t : Cell → Bool) (r j : Nat) :
    (cell (α := α) r j).eval (Sum.elim e t) = t (r,j) := by simp [cell,Lit.eval]

@[simp] theorem clause_nil (e : α → Bool) : ¬clauseTrue e [] := by simp [clauseTrue]
@[simp] theorem clause_cons (e : α → Bool) (l : Lit α) (xs : List (Lit α)) :
    clauseTrue e (l::xs) ↔ l.eval e = true ∨ clauseTrue e xs := by simp [clauseTrue]

def empty (α : Type) : Block α where
  cells := []
  clauses := []
  required := fun _ => True
  model := fun _ _ => false
  sound := by simp

def guardClause (xs : List (Lit α)) : Block α where
  cells := []
  clauses := [xs.map parent]
  required := fun e => clauseTrue e xs
  model := fun _ _ => false
  sound := by
    intro e he c hc
    obtain rfl := List.mem_singleton.mp hc
    obtain ⟨l,hl,ht⟩ := he
    exact ⟨_,List.mem_map.mpr ⟨l,hl,rfl⟩,(eval_parent ..).trans ht⟩

/-- A convenient split of the input keeps the numbering and the overflow
clauses of the published sequential counter. The overflow literal is false. -/
def countTrue (e : α → Bool) (xs : List (Lit α)) := xs.countP (Lit.eval e)
def prefixCount (e : α → Bool) (xs : List (Lit α)) (n : Nat) := countTrue e (xs.take n)

private theorem prefix_step {xs : List (Lit α)} (e : α → Bool) {r : Nat} {x : Lit α}
    (hx : xs[r]? = some x) :
    prefixCount e xs (r+1) = prefixCount e xs r + (x.eval e).toNat := by
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp hx
  unfold prefixCount countTrue
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.countP_append]
  cases he : Lit.eval e xs[r] <;> simp [he]

private theorem prefix_le (e : α → Bool) (xs : List (Lit α)) (r : Nat) :
    prefixCount e xs r ≤ countTrue e xs := by
  unfold prefixCount countTrue
  have h := List.countP_append (p := Lit.eval e) (l₁ := xs.take r) (l₂ := xs.drop r)
  rw [List.take_append_drop] at h
  omega

def countModel (xs : List (Lit α)) (e : α → Bool) (c : Cell) : Bool :=
  c.2+1 ≤ prefixCount e xs (c.1+1)

def counterClauses (k r : Nat) (x : Lit α) : List (List (Local α)) :=
  [((parent x).neg),cell r 0] ::
  (List.range (min k r)).flatMap (fun j =>
    let prev := (cell (α := α) (r-1) j).neg
    [[prev,cell r j], [prev,(parent x).neg,if j+1<k then cell r (j+1) else .fixed false]])

private theorem counter_row_sound {xs : List (Lit α)} (e : α → Bool) (k r : Nat) {x : Lit α}
    (hx : xs[r]? = some x) (hk : countTrue e xs ≤ k) :
    ∀ c ∈ counterClauses k r x, clauseTrue (Sum.elim e (countModel xs e)) c := by
  have hs := prefix_step e hx
  have hp := prefix_le e xs (r+1)
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · simp [countModel]
    cases h : x.eval e <;> simp_all
  obtain ⟨j,hj,hc⟩ := List.mem_flatMap.mp hc
  have hlt := List.mem_range.mp hj
  have hrow : r-1+1 = r := by omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · simp [countModel,hrow]; omega
  · by_cases hj : j+1<k
    · simp [hj,countModel,hrow]
      cases h : x.eval e <;> simp_all
      omega
    · simp [hj,countModel,hrow]
      cases h : x.eval e <;> simp_all
      omega

def sequential (xs : List (Lit α)) (k : Nat) : Block α where
  cells := (List.range xs.length).flatMap fun r => (List.range (min k (r+1))).map (r,·)
  clauses := xs.zipIdx.flatMap fun (x,r) => counterClauses k r x
  required := fun e => countTrue e xs ≤ k
  model := countModel xs
  sound := by
    intro e he c hc
    obtain ⟨⟨x,r⟩,h,hc⟩ := List.mem_flatMap.mp hc
    exact counter_row_sound e k r (by simpa using (List.mem_zipIdx_iff_getElem?.mp h)) he c hc

def units (xs : List (Lit α)) : Block α where
  cells := []
  clauses := xs.map fun x => [(parent x).neg]
  required := fun e => countTrue e xs = 0
  model := fun _ _ => false
  sound := by
    intro e h c hc
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
    have ht : x.eval e = false := by
      change xs.countP (Lit.eval e) = 0 at h
      simpa using List.countP_eq_zero.mp h x hx
    simp [ht]

def mutex (xs : List (Lit α)) : Block α where
  cells := []
  clauses := xs.zipIdx.flatMap fun (x,r) => (xs.drop (r+1)).map fun y => [(parent x).neg,(parent y).neg]
  required := fun e => countTrue e xs ≤ 1
  model := fun _ _ => false
  sound := by
    intro e he c hc
    obtain ⟨⟨x,r⟩,hx,hr⟩ := List.mem_flatMap.mp hc
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
    have hstep := prefix_step e (by simpa using List.mem_zipIdx_iff_getElem?.mp hx : xs[r]? = some x)
    have hd := List.countP_append (p := Lit.eval e) (l₁ := xs.take (r+1)) (l₂ := xs.drop (r+1))
    rw [List.take_append_drop] at hd
    by_cases h : x.eval e = true
    · have hzero : (xs.drop (r+1)).countP (Lit.eval e) = 0 := by
        change xs.countP (Lit.eval e) ≤ 1 at he
        unfold prefixCount countTrue at hstep
        rw [h, Bool.toNat_true] at hstep
        omega
      have := List.countP_eq_zero.mp hzero y hy
      simp_all
    · simp_all

def Lit.isVar : Lit α → Bool
  | .var .. => true
  | _ => false

def Lit.isTrueConst : Lit α → Bool
  | .fixed true => true
  | _ => false

theorem count_split (xs : List (Lit α)) (e : α → Bool) :
    countTrue e xs = xs.countP Lit.isTrueConst + countTrue e (xs.filter Lit.isVar) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold countTrue at *
    cases a with
    | fixed b => cases b <;> simp [Lit.isVar,Lit.isTrueConst,ih, List.countP_cons,Nat.add_assoc,Nat.add_comm]
    | var x s =>
      cases h : (Lit.var x s).eval e <;> simp [List.filter_cons,Lit.isVar,Lit.isTrueConst,h,ih,Nat.add_assoc]

def atMost (xs : List (Lit α)) (bound : Int) : Block α :=
  let k := bound - xs.countP Lit.isTrueConst
  let ys := xs.filter Lit.isVar
  if k < 0 then guardClause []
  else if k = 0 then units ys
  else if ys.length > k.toNat then
    if k = 1 ∧ ys.length ≤ 7 then mutex ys else sequential ys k.toNat
  else empty α

theorem atMost_required (e : α → Bool) (xs : List (Lit α)) (bound : Int)
    (h : (countTrue e xs : Int) ≤ bound) : (atMost xs bound).required e := by
  have hh := count_split xs e
  simp only [atMost]
  split
  · omega
  · split
    · change countTrue e (xs.filter Lit.isVar) = 0
      omega
    · split
      · split
        · change countTrue e (xs.filter Lit.isVar) ≤ 1
          omega
        · change countTrue e (xs.filter Lit.isVar) ≤ _
          omega
      · trivial

def ordered (e : α → Bool) : List (Lit α × Lit α) → Prop
  | [] => True
  | (x,y)::xs => (y.eval e = true → x.eval e = true) ∧ (x.eval e = y.eval e → ordered e xs)

def prefixEq (e : α → Bool) (ps : List (Lit α × Lit α)) (r : Nat) :=
  (ps.take r).all (fun (x,y) => x.eval e == y.eval e)

private theorem ordered_at (e : α → Bool) {ps : List (Lit α × Lit α)} (h : ordered e ps)
    {r : Nat} {x y : Lit α} (hxy : ps[r]? = some (x,y)) (heq : prefixEq e ps r = true) :
    y.eval e = true → x.eval e = true := by
  induction ps generalizing r with
  | nil => simp at hxy
  | cons s ps ih =>
    obtain ⟨a,b⟩ := s
    cases r with
    | zero =>
      obtain ⟨rfl,rfl⟩ : a=x ∧ b=y := by simpa using hxy
      exact h.1
    | succ r =>
      simp only [prefixEq,List.take_succ_cons,List.all_cons,Bool.and_eq_true,beq_iff_eq] at heq
      exact ih (h.2 heq.1) (by simpa using hxy) heq.2

private theorem ordered_filter [DecidableEq α] (e : α → Bool) {ps : List (Lit α × Lit α)}
    (h : ordered e ps) : ordered e (ps.filter fun (x,y) => decide (x ≠ y)) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    by_cases he : x=y
    · subst y
      simpa using ih (h.2 rfl)
    · simp only [List.filter_cons,he,ne_eq,not_false_eq_true,decide_true,ite_true]
      exact ⟨h.1,fun h' => ih (h.2 h')⟩

def lexRows (r : Nat) (x y : Lit α) : List (List (Local α)) :=
  let prev := if r=0 then .fixed true else cell (r-1) 0
  let next := cell r 0
  [[prev.neg,parent x,(parent y).neg],
    [prev.neg,(parent x).neg,(parent y).neg,next],
    [prev.neg,parent x,parent y,next]]

def lex [DecidableEq α] (xs ys : List (Lit α)) : Block α :=
  let ps := (xs.zip ys).filter fun (x,y) => decide (x ≠ y)
  { cells := (List.range ps.length).map (·,0)
    clauses := ps.zipIdx.flatMap fun ((x,y),r) => lexRows r x y
    required := fun e => ordered e (xs.zip ys)
    model := fun e c => prefixEq e ps (c.1+1)
    sound := by
      intro e he c hc
      let t : Cell → Bool := fun c => prefixEq e ps (c.1+1)
      obtain ⟨⟨⟨x,y⟩,r⟩,hr,hc⟩ := List.mem_flatMap.mp hc
      have hp : ps[r]? = some (x,y) := by simpa using List.mem_zipIdx_iff_getElem?.mp hr
      have hold := ordered_at e (ordered_filter e he) hp
      change prefixEq e ps r = true → y.eval e = true → x.eval e = true at hold
      have hprev : (if r=0 then Lit.fixed true else cell (α := α) (r-1) 0).eval (Sum.elim e t) =
          prefixEq e ps r := by
        cases r <;> simp [prefixEq,t]
      have hn : t (r,0) = (prefixEq e ps r && (x.eval e == y.eval e)) := by
        dsimp only [t,prefixEq]
        rw [List.take_add_one,hp,List.all_append]
        simp
      simp only [lexRows,List.mem_cons,List.not_mem_nil,or_false] at hc
      change clauseTrue (Sum.elim e t) c
      rcases hc with rfl | rfl | rfl <;>
        simp only [clause_cons,clause_nil,or_false,Lit.eval_neg,eval_cell,eval_parent,hprev,hn,
          Bool.not_eq_true'] <;>
        cases hx : x.eval e <;> cases hy : y.eval e <;> cases hh : prefixEq e ps r <;> simp_all }

def andGate (w : α) (xs : List (Lit α)) (exact : Bool) : Block α :=
  let out := Lit.var w true
  { cells := []
    clauses := xs.map (fun l => [parent out.neg, parent l]) ++
      (if exact then [(out :: xs.map Lit.neg).map parent] else [])
    required := fun e => e w = xs.all (Lit.eval e)
    model := fun _ _ => false
    sound := by
      intro e h c hc
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
        by_cases hh : e w = true
        · have := List.all_eq_true.mp (h ▸ hh) l hl
          simp [this]
        · apply (clause_cons ..).mpr (Or.inl ?_)
          rw [eval_parent,Lit.eval_neg]
          simp [out,Lit.eval,hh]
      · split at hc
        · obtain rfl := List.mem_singleton.mp hc
          by_cases hh : e w = true
          · refine ⟨parent out,List.mem_map.mpr ⟨out,List.mem_cons_self,rfl⟩,?_⟩
            rw [eval_parent]
            simp [out,Lit.eval,hh]
          · have hn : ¬xs.all (Lit.eval e) = true := fun h' => hh (h.trans h')
            rw [List.all_eq_true] at hn
            push Not at hn
            obtain ⟨l,hl,hl'⟩ := hn
            exact ⟨parent l.neg,List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l,hl,rfl⟩),rfl⟩,
              by simp_all⟩
        · simp at hc }

def orGate (w : α) (xs : List (Lit α)) : Block α :=
  guardClause ((Lit.var w false) :: xs)

theorem orGate_required (e : α → Bool) (w : α) (xs : List (Lit α))
    (h : e w = true → xs.any (Lit.eval e) = true) : (orGate w xs).required e := by
  change clauseTrue e (_ :: _)
  rw [clause_cons]
  cases hh : e w
  · exact Or.inl (by simp [Lit.eval,hh])
  · exact Or.inr (List.any_eq_true.mp (h hh))

end H35Gadgets

namespace H35Gadgets

inductive Cmd (α : Type) where
  | input (v : α)
  | clause (xs : List (Lit α))
  | upper (xs : List (Lit α)) (k : Int)
  | descending (xs ys : List (Lit α))
  | conjunction (v : α) (xs : List (Lit α)) (exact : Bool)
  | disjunction (v : α) (xs : List (Lit α))
  deriving Inhabited

def Cmd.block [DecidableEq α] : Cmd α → Block α
  | .input _ => empty α
  | .clause xs => guardClause xs
  | .upper xs k => atMost xs k
  | .descending xs ys => lex xs ys
  | .conjunction v xs ex => andGate v xs ex
  | .disjunction v xs => orGate v xs

def Cmd.Holds (e : α → Bool) : Cmd α → Prop
  | .input _ => True
  | .clause xs => clauseTrue e xs
  | .upper xs k => (countTrue e xs : Int) ≤ k
  | .descending xs ys => ordered e (xs.zip ys)
  | .conjunction v xs _ => e v = xs.all (Lit.eval e)
  | .disjunction v xs => e v = true → xs.any (Lit.eval e) = true

theorem Cmd.required_of_holds [DecidableEq α] (e : α → Bool) (cmd : Cmd α) (h : cmd.Holds e) :
    cmd.block.required e := by
  cases cmd with
  | upper xs k => exact atMost_required e xs k h
  | disjunction v xs => exact orGate_required e v xs h
  | _ => exact h

inductive Symbol (α : Type) where
  | publicVar (v : α)
  | privateVar (command : Nat) (index : Cell)
  deriving Inhabited, DecidableEq, Hashable, Repr

def place (n : Nat) : Port α → Symbol α := Sum.elim .publicVar (.privateVar n)

def declarations [DecidableEq α] (cmd : Cmd α) (n : Nat) : List (Symbol α) :=
  match cmd with
  | .input v | .conjunction v .. | .disjunction v .. => [.publicVar v]
  | _ => cmd.block.cells.map (.privateVar n)

def declared [DecidableEq α] (cmds : List (Cmd α)) :=
  cmds.zipIdx.flatMap fun (cmd,n) => declarations cmd n

def raw [DecidableEq α] (cmds : List (Cmd α)) : List (List (Lit (Symbol α))) :=
  cmds.zipIdx.flatMap fun (cmd,n) => cmd.block.clauses.map fun c => c.map (Lit.map (place n))

def extend [DecidableEq α] (cmds : List (Cmd α)) (e : α → Bool) : Symbol α → Bool
  | .publicVar a => e a
  | .privateVar n c => ((cmds[n]?).map fun cmd => cmd.block.model e c).getD false

theorem raw_correct [DecidableEq α] (cmds : List (Cmd α)) (e : α → Bool)
    (h : ∀ cmd ∈ cmds, cmd.Holds e) : ∀ c ∈ raw cmds, clauseTrue (extend cmds e) c := by
  intro c hc
  obtain ⟨⟨cmd,n⟩,hn,hc⟩ := List.mem_flatMap.mp hc
  have hget : cmds[n]? = some cmd := List.mem_zipIdx_iff_getElem?.mp hn
  change c ∈ cmd.block.clauses.map (fun clause => clause.map (Lit.map (place n))) at hc
  obtain ⟨c,hc0,rfl⟩ := List.mem_map.mp hc
  have hcmd : cmd ∈ cmds := List.mem_of_getElem? hget
  obtain ⟨l,hl,ht⟩ := cmd.block.sound e (cmd.required_of_holds e (h cmd hcmd)) c hc0
  refine ⟨_,List.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
  rw [Lit.eval_map]
  have he : extend cmds e ∘ place n = Sum.elim e (cmd.block.model e) := by
    funext a
    cases a <;> simp [place,extend,hget]
  rw [he]
  exact ht

structure Formula where
  numVars : Nat := 0
  clauses : Array (Array Int) := #[]
  deriving Inhabited

def LitTrue (σ : Nat → Bool) (i : Int) : Prop :=
  (0 < i ∧ σ i.natAbs = true) ∨ (i < 0 ∧ σ i.natAbs = false)

def Satisfies (f : Formula) (σ : Nat → Bool) : Prop :=
  ∀ c ∈ f.clauses, ∃ i ∈ c, LitTrue σ i

/-- Declared names retain their allocation order. Any unlisted symbolic name is
numbered from the occurrence list. The lookup table is only an accelerator. -/
structure Numbering (α : Type) [BEq α] [Hashable α] where
  names : Array α
  index : Std.HashMap α Nat
  others : Unit → List α

def numbering [DecidableEq α] [Hashable α] (names : List α) (cs : List (List (Lit α))) :
    Numbering α :=
  { names := names.toArray
    index := names.zipIdx.foldl (fun t (v,i) => t.insert v i) {}
    others := fun _ => cs.flatMap fun c => c.filterMap fun | .var a _ => some a | .fixed _ => none }

def Numbering.id [DecidableEq α] [Hashable α] (t : Numbering α) (a : α) : Nat :=
  let n := t.index.getD a t.names.size
  if t.names[n]? = some a then n else t.names.size + (t.others ()).idxOf a

def Numbering.read [DecidableEq α] [Hashable α] (t : Numbering α) (e : α → Bool) (n : Nat) : Bool :=
  if n < t.names.size then (t.names[n]?.map e).getD false
  else (((t.others ())[n-t.names.size]?).map e).getD false

theorem Numbering.read_id [DecidableEq α] [Hashable α] (t : Numbering α) (e : α → Bool)
    (a : α) (ha : a ∈ t.others ()) : t.read e (t.id a) = e a := by
  simp only [id,read]
  split
  · next h =>
    have hn := (Array.getElem?_eq_some_iff.mp h).1
    rw [if_pos hn,h]
    rfl
  · simp [List.getElem?_idxOf ha]

def encodeLit [DecidableEq α] [Hashable α] (t : Numbering α) : Lit α → Option Int
  | .fixed _ => none
  | .var a true => some (Int.ofNat (t.id a+1))
  | .var a false => some (-Int.ofNat (t.id a+1))

def encodeClause [DecidableEq α] [Hashable α] (t : Numbering α) (c : List (Lit α)) : Option (Array Int) :=
  if c.any Lit.isTrueConst then none else some ((c.filterMap (encodeLit t)).eraseDups.toArray)

def encode [DecidableEq α] [Hashable α] (names : List α) (cs : List (List (Lit α))) : Formula :=
  let t := numbering names cs
  let out := (cs.filterMap (encodeClause t)).toArray
  { numVars := out.foldl (fun n c => c.foldl (fun m i => max m i.natAbs) n) t.names.size
    clauses := out }

def compile [DecidableEq α] [Hashable α] (cmds : List (Cmd α)) : Formula :=
  encode (declared cmds) (raw cmds)

theorem encode_model [DecidableEq α] [Hashable α] (names : List α) (cs : List (List (Lit α)))
    (e : α → Bool) (he : ∀ c ∈ cs, clauseTrue e c) :
    ∃ σ, Satisfies (encode names cs) σ := by
  let t := numbering names cs
  let σ := fun n => t.read e (n-1)
  refine ⟨σ,?_⟩
  intro clause hc
  change clause ∈ (cs.filterMap (encodeClause t)).toArray at hc
  obtain ⟨c,hc0,heq⟩ := List.mem_filterMap.mp (List.mem_toArray.mp hc)
  obtain ⟨l,hl,hltrue⟩ := he c hc0
  unfold encodeClause at heq
  split at heq
  · contradiction
  next hn =>
    obtain rfl := Option.some.inj heq
    cases l with
    | fixed b =>
      have hb : b = true := hltrue
      subst b
      exact (hn (List.any_eq_true.mpr ⟨_,hl,rfl⟩)).elim
    | var a s =>
      have ha : a ∈ t.others () := List.mem_flatMap.mpr ⟨c,hc0,List.mem_filterMap.mpr ⟨_,hl,rfl⟩⟩
      have hread := t.read_id e a ha
      cases s
      · refine ⟨-Int.ofNat (t.id a+1),List.mem_toArray.mpr (List.mem_eraseDups.mpr
          (List.mem_filterMap.mpr ⟨_,hl,rfl⟩)),Or.inr ⟨by change -((t.id a : Int)+1) < 0; omega,?_⟩⟩
        change t.read e (t.id a) = _
        rw [hread]
        simpa [Lit.eval] using hltrue
      · refine ⟨Int.ofNat (t.id a+1),List.mem_toArray.mpr (List.mem_eraseDups.mpr
          (List.mem_filterMap.mpr ⟨_,hl,rfl⟩)),Or.inl ⟨by change 0 < ((t.id a : Int)+1); omega,?_⟩⟩
        change t.read e (t.id a) = _
        rw [hread]
        simpa [Lit.eval] using hltrue

theorem compile_model [DecidableEq α] [Hashable α] (cmds : List (Cmd α)) (e : α → Bool)
    (h : ∀ cmd ∈ cmds, cmd.Holds e) : ∃ σ, Satisfies (compile cmds) σ :=
  encode_model _ _ _ (raw_correct cmds e h)

end H35Gadgets
#print axioms H35Gadgets.compile_model
