import H35Gadgets

/- The variable name of a gate is its expression. The stored hash accelerates interning.
The model theorem is independent of interning, because each added gate clause is a
Boolean identity. The edge variables use natural-number names. -/
namespace H127Circuit
open H35Gadgets

mutual
inductive Node where
  | atom (i : Nat)
  | gate (digest : UInt64) (l : Node) (s : Bool) (r : Node) (t : Bool)
  | count (digest : UInt64) (k : Nat) (bag : Bag)
  deriving Inhabited, DecidableEq
inductive Bag where
  | nil
  | cons (digest : UInt64) (x : Node) (sign : Bool) (tail : Bag)
  deriving Inhabited, DecidableEq
end

mutual
def Node.fastEq (a b : Node) : Decidable (a=b) :=
  withPtrEqDecEq (withPtrEq (α:=Node)) (fun _ _ _ _ => rfl) a b fun _ =>
    match a,b with
    | .atom i,.atom j => decidable_of_iff (i=j) (by simp)
    | .gate h l s r t, .gate h' l' s' r' t' =>
      let _ : Decidable (l=l') := Node.fastEq l l'
      let _ : Decidable (r=r') := Node.fastEq r r'
      decidable_of_iff (h=h' ∧ s=s' ∧ t=t' ∧ l=l' ∧ r=r') (by simp [and_comm,and_left_comm,and_assoc])
    | .count h k b, .count h' k' b' =>
      let _ : Decidable (b=b') := Bag.fastEq b b'
      decidable_of_iff (h=h' ∧ k=k' ∧ b=b') (by simp)
    | .atom _,.gate .. | .gate ..,.atom _ | .atom _,.count .. | .count ..,.atom _ |
      .gate ..,.count .. | .count ..,.gate .. => isFalse (by intro h; cases h)
def Bag.fastEq (a b : Bag) : Decidable (a=b) :=
  withPtrEqDecEq (withPtrEq (α:=Bag)) (fun _ _ _ _ => rfl) a b fun _ =>
    match a,b with
    | .nil,.nil => isTrue rfl
    | .cons h x s r,.cons h' x' s' r' =>
      let _ : Decidable (x=x') := Node.fastEq x x'
      let _ : Decidable (r=r') := Bag.fastEq r r'
      decidable_of_iff (h=h' ∧ s=s' ∧ x=x' ∧ r=r') (by simp [and_comm,and_left_comm,and_assoc])
    | .nil,.cons .. | .cons ..,.nil => isFalse (by intro h; cases h)
end
instance (priority := high) : DecidableEq Node := Node.fastEq

def Node.hash : Node → UInt64
  | .atom n => Hashable.hash n
  | .gate h .. | .count h .. => h
def Bag.hash : Bag → UInt64
  | .nil => 133
  | .cons h .. => h
instance : Hashable Node := ⟨Node.hash⟩
abbrev Wire := Lit Node
abbrev Row := List Wire

mutual
def Node.read (g : Nat → Bool) : Node → Bool
  | .atom i => g i
  | .gate _ l s r t => (l.read g == s) && (r.read g == t)
  | .count _ k b => decide (k ≤ b.total g)
def Bag.total (g : Nat → Bool) : Bag → Nat
  | .nil => 0
  | .cons _ x s t => (x.read g == s).toNat + t.total g
end

def val (g : Nat → Bool) (b : Wire) := b.eval (Node.read g)
@[simp] theorem val_fixed (g : Nat → Bool) (b : Bool) : val g (.fixed b) = b := rfl
@[simp] theorem val_atom (g : Nat → Bool) (i : Nat) : val g (.var (.atom i) true) = g i := by simp [val,Lit.eval,Node.read]
@[simp] theorem val_neg (g : Nat → Bool) (b : Wire) : val g b.neg = !val g b := Lit.eval_neg .. 

def conj : Wire → Wire → Wire
  | .fixed false, _ | _, .fixed false => .fixed false
  | .fixed true, r => r
  | l, .fixed true => l
  | .var l s, .var r t =>
    .var (.gate (mixHash (mixHash l.hash (hash s)) (mixHash r.hash (hash t))) l s r t) true

@[simp] theorem val_conj (g) (a b : Wire) : val g (conj a b) = (val g a && val g b) := by
  cases a with
  | fixed s => cases b with
    | fixed t => cases s <;> cases t <;> rfl
    | var r t => cases s <;> simp [conj,val,Lit.eval]
  | var l s => cases b with
    | fixed t => cases t <;> simp [conj,val,Lit.eval]
    | var r t => simp [conj,val,Lit.eval,Node.read]

def disj (a b : Wire) : Wire := (conj a.neg b.neg).neg
@[simp] theorem val_disj (g) (a b : Wire) : val g (disj a b) = (val g a || val g b) := by
  simp [disj]

def any (xs : List Wire) := xs.foldr disj (.fixed false)
@[simp] theorem val_any (g) (xs : List Wire) : val g (any xs) = xs.any (val g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [any] using congrArg (fun b => val g x || b) ih

def consBag (x : Node) (v : Bool) (b : Bag) :=
  Bag.cons (mixHash (mixHash x.hash (hash v)) b.hash) x v b

def pack : List Wire → Nat × Bag
  | [] => (0,.nil)
  | h::t =>
    let (n,b) := pack t
    match h with
    | .fixed v => (n+v.toNat,b)
    | .var x s => (n,consBag x s b)

theorem pack_spec (g) (xs : List Wire) :
    (pack xs).1 + (pack xs).2.total g = xs.countP (val g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases hx : pack xs with ⟨n,b⟩
    rw [hx] at ih
    cases x with
    | fixed t => cases t <;> simp_all [pack,List.countP_cons] <;> omega
    | var x s =>
      cases ht : x.read g <;> cases s <;>
        simp_all [pack,List.countP_cons,consBag,Bag.total,val,Lit.eval] <;> omega

def countBit (k : Nat) (b : Bag) : Wire :=
  match k,b with
  | 0,_ => .fixed true
  | _+1,.nil => .fixed false
  | _+1,.cons .. => .var (.count (mixHash (hash k) b.hash) k b) true

@[simp] theorem val_countBit (g) (k : Nat) (b : Bag) :
    val g (countBit k b) = decide (k≤b.total g) := by
  cases k <;> cases b <;> simp [countBit,val,Lit.eval,Node.read,Bag.total]

def atLeast (k : Nat) (xs : List Wire) : Wire :=
  let (n,b) := pack xs
  countBit (k-n) b

@[simp] theorem val_atLeast (g) (k) (xs : List Wire) :
    val g (atLeast k xs) = decide (k ≤ xs.countP (val g)) := by
  have h := pack_spec g xs
  unfold atLeast
  rcases hx : pack xs with ⟨n,b⟩
  rw [hx] at h
  change n + b.total g = _ at h
  simp only [val_countBit]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

def equalCount (k : Nat) (xs : List Wire) := conj (atLeast k xs) (atLeast (k+1) xs).neg
@[simp] theorem val_equalCount (g) (k) (xs : List Wire) :
    val g (equalCount k xs) = decide (xs.countP (val g) = k) := by
  apply Bool.eq_iff_iff.mpr
  simp [equalCount]
  omega

def gateClauses (v : Node) : List Row :=
  match v with
  | .atom _ => []
  | .gate _ l s r t => [[.var v false,.var l s],[.var v false,.var r t],
                         [.var v true,.var l (!s),.var r (!t)]]
  | .count _ 0 _ => [[.var v true]]
  | .count _ (_+1) .nil => [[.var v false]]
  | .count _ (k+1) (.cons _ x s b) =>
    let h := countBit (k+1) b
    let l := countBit k b
    [[h.neg,.var v true],[.var x (!s),l.neg,.var v true],
     [.var v false,h,.var x s],[.var v false,h,l]]

theorem gate_sound (g) (v : Node) : ∀ c ∈ gateClauses v, clauseTrue (Node.read g) c := by
  cases v with
  | atom i => simp [gateClauses]
  | gate h l s r t =>
    intro c hc
    simp only [gateClauses,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      simp only [clauseTrue,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp] <;>
      cases hl : l.read g <;> cases hr : r.read g <;> cases s <;> cases t <;>
      simp [Lit.eval,Node.read,hl,hr]
  | count h k b =>
    cases k with
    | zero => simp [gateClauses,clauseTrue,Lit.eval,Node.read]
    | succ k =>
      cases b with
      | nil => simp [gateClauses,clauseTrue,Lit.eval,Node.read,Bag.total]
      | cons hh x s b =>
        have evalCount (n : Nat) : (countBit n b).eval (Node.read g) = decide (n ≤ b.total g) := val_countBit ..
        intro c hc
        simp only [gateClauses,List.mem_cons,List.not_mem_nil,or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;>
          simp only [clauseTrue,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp] <;>
          simp only [Lit.eval_neg,evalCount] <;>
          cases hx : x.read g <;> cases s <;>
          simp [val,Lit.eval,Node.read,Bag.total,hx] <;> first | omega | (change _ ∨ _ ∨ (countBit k b).eval (Node.read g) = true; rw [evalCount]; simp; omega)

def clean (rows : List Row) := rows.filter fun c => !(c.any Lit.isTrueConst)

def varOf : Wire → Option Node | .fixed _ => none | .var n _ => some n

def children : Node → List Node
  | .atom _ => []
  | .gate _ l _ r _ => [l,r]
  | .count _ (k+1) (.cons _ x _ b) =>
    x :: ([countBit k b,countBit (k+1) b].filterMap varOf)
  | .count .. => []

/-- Fuel only bounds the discovery of gate identities. Unvisited gates can only
weaken the formula. Each literal at the top level is retained by encode. -/
def discover : Nat → List Node → Std.HashSet Node → Std.HashSet Node
  | 0,_,seen | _+1,[],seen => seen
  | f+1,x::xs,seen =>
    if seen.contains x then discover f xs seen
    else discover f (children x ++ xs) (seen.insert x)

def nodes (rows : List Row) :=
  (discover 100000000 (rows.flatMap fun c => c.filterMap varOf) {}).toList

def formula (rows : List Row) : Formula :=
  let cs := clean rows
  let ns := nodes cs
  encode ns (cs ++ ns.flatMap gateClauses)

theorem model (rows : List Row) (g : Nat → Bool)
    (h : ∀ c ∈ rows, clauseTrue (Node.read g) c) : ∃ σ, Satisfies (formula rows) σ := by
  apply encode_model _ _ (Node.read g)
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h c (List.mem_filter.mp hc).1
  · obtain ⟨n,_,hn⟩ := List.mem_flatMap.mp hc
    exact gate_sound g n c hn

end H127Circuit
