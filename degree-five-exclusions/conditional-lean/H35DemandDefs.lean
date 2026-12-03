import H35Numbering

/-! The literals for possible edges and all prescribed counts can be recovered
from color classes. Counts with a fixed endpoint constrain each vertex in its
class separately. All comparisons below are on the actual 50 input tables. -/
namespace H35Label
open H35SAT H35Recipe H35Gadgets

inductive CellKind where | absent | present | optional
  deriving Inhabited, DecidableEq, Repr

def bin (s : Recipe) (t : Nat) := (s.bins.find? (fun b => b.tag==t)).getD default

def betweenClass (s : Recipe) (i j : Nat) : CellKind := Id.run do
  let a := min i j
  let b := max i j
  if a=0 then return if 1≤b ∧ b≤5 then .present else .absent
  if a≤5 then
    if b=6 then return if s.square && a≤2 then .present else .absent
    return if b=7+(a-1) then .present else .absent
  if a=6 then
    return if 12≤b && (bin s (b-12)).shared then .present else .absent
  if a<12 then
    if b<12 then return if a≠b ∧ s.incidence[a-7]!≠0 ∧ s.incidence[b-7]!≠0 then .optional else .absent
    return if (bin s (b-12)).parents.any (fun p => p.1==a-7) then .optional else .absent
  let x := a-12
  let y := b-12
  return if s.rules.any (fun r => (r.left.contains x && r.right.contains y) || (r.left.contains y && r.right.contains x))
    then .optional else .absent

def expectBit (r : Recipe) (a b : Nat) : Bit :=
  match betweenClass r (coordName r a) (coordName r b) with
  | .optional => edgeLit (a,b)
  | .present => .fixed true
  | .absent => .fixed false

def cellsCheck (k : Fin 50) : Bool :=
  let s := H35SAT.profile k
  let recp := rootRecipe k
  let m := matrix s
  let ts := table54 (coordName recp)
  let mk := fun a b =>
    match betweenClass recp (lookup ts a) (lookup ts b) with
    | .optional => edgeLit (a,b) | .absent => .fixed false | .present => .fixed true
  all.all (fun a => all.all (fun b => decide (adj m a b=mk a b)))

inductive Side where
  | colors (xs : List Nat)
  | atName (x : Nat)
  deriving DecidableEq, Inhabited, Repr
structure Demand where
  left : Side
  right : Side
  n : Nat
  deriving Inhabited, DecidableEq, Repr

def demands (r : Recipe) : List Demand :=
  let int := (List.range 5).map fun v =>
    let left := if r.incidence[v]! != 0 then [7+v] else []
    let right := ((List.range 5).filter (fun w => w != v && r.incidence[w]! != 0)).map (7+·)
    Demand.mk (.colors left) (.colors right) r.incidence[v]!
  let req := ((named r).flatMap fun (b,ns) => ns.flatMap fun x => b.parents.map fun (v,k) =>
    Demand.mk (.atName x) (.colors [7+v]) k)
  let rule := r.rules.filterMap fun p => p.count.map fun n =>
    Demand.mk (.colors (p.left.map (12+·))) (.colors (p.right.map (12+·))) n
  int ++ req ++ rule

def Side.names (f : Nat → Nat) : Side → List Nat
  | .atName x => [x]
  | .colors ts => all.filter (fun i => ts.contains (f i))

def Demand.pairs (f : Nat → Nat) (d : Demand) := (d.left.names f).product (d.right.names f)

def unordered (p : Edge) : Edge := (min p.1 p.2,max p.1 p.2)
def rawLimits (k : Fin 50) := (parts (H35SAT.profile k)).flatMap Part.limits

def Demand.agrees (f : Nat → Nat) (ell : List Edge × Nat) (d : Demand) : Prop :=
  ell.2=d.n ∧ (ell.1.map unordered).Perm ((d.pairs f).map unordered)

def demandsCheck (k : Fin 50) := Id.run do
  let r := rootRecipe k
  let vals := table54 (coordName r)
  let f := lookup vals
  let ls := rawLimits k
  let ds := demands r
  return ls.length == ds.length && (ls.zip ds).all fun ((xs,n),d) =>
    n == d.n && decide ((xs.map unordered).Perm ((d.pairs f).map unordered))

end H35Label
