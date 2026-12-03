import H127Profiles

/-! A chart around two distance-three-or-more degree-four roots. A remaining
vertex has at most one neighbor among each of the two groups of spokes. -/
namespace H127Twin
open H127Circuit H127SAT H35Gadgets

abbrev Arm := Fin 4
abbrev Side := Bool
inductive Color where
  | root (side : Side)
  | spoke (side : Side) (arm : Arm)
  | rest (left right : Option Arm) (low : Bool)
  deriving Inhabited, DecidableEq, Repr

def Color.low : Color → Bool | .root _ => true | .rest _ _ b => b | _ => false

def Color.parent : Color → Side → Option Arm
  | .rest a b _,s => if s then b else a
  | _,_ => none

structure Chart where
  colors : Array Color
  matched : Nat
  triangularFree : Bool
  separated : Bool
  deriving Inhabited

def Chart.shape (p : Chart) : Shape :=
  {labels := p.colors.map (fun t => if t.low then Site.low else Site.special)
   innerArcs := 0, lowSecond := 0, repeatCap := 3, lossCap := 4, triangleFree := p.triangularFree}

abbrev Ix (p : Chart) := Id p.shape
def color (p : Chart) (x : Ix p) := p.colors[x.val]'(by simpa [Chart.shape] using x.isLt)

def first (t : Color) (s : Side) := match t with | .spoke d _ => d==s | _ => false
def root (t : Color) (s : Side) := t == .root s

def secondAt (k : Nat) (t : Color) (s : Side) :=
  match t with
  | .spoke d i => d != s && i.val<k
  | .rest .. => (t.parent s).isSome
  | _ => false

def outsideAt (k : Nat) (t : Color) (s : Side) :=
  !(root t s || first t s || secondAt k t s)

def inBranch (k : Nat) (t : Color) (s : Side) (i : Arm) :=
  match t with
  | .spoke d j => d != s && i==j && i.val<k
  | .rest .. => t.parent s == some i
  | _ => false

def allowed (k : Nat) : Color → Color → Option Bool
  | .root d,t | t,.root d => some (first t d)
  | .spoke d i,.spoke q j => some (d != q && i==j && i.val<k)
  | .spoke d i,t | t,.spoke d i => some (t.parent d == some i)
  | x,y =>
    if [false,true].any (fun s => secondAt k x s && secondAt k y s) then some false else none

def arc (p : Chart) (x y : Ix p) : Wire :=
  if x=y then .fixed false else match allowed p.matched (color p x) (color p y) with
    | some b => .fixed b
    | none => .var (.atom (edgeID p.shape x y)) true

def select (p : Chart) (q : Color → Bool) := (sites p.shape).filter fun x => q (color p x)

def branches (p : Chart) (s : Side) (i : Arm) := select p (fun t => inBranch p.matched t s i)
def second (p : Chart) (s : Side) := select p (fun t => secondAt p.matched t s)
def outer (p : Chart) (s : Side) := select p (fun t => outsideAt p.matched t s)

def dBit (p : Chart) (a : Ix p → Ix p → Wire) (s : Side) (x : Ix p) (i : Arm) :=
  any ((branches p s i).map (a x))

def cover (p : Chart) (a : Ix p → Ix p → Wire) (s : Side) (d : Ix p → Arm → Wire) :=
  (outer p s).flatMap fun x => (outer p s).flatMap fun y =>
    if x<y && nonzero (a x y) then (List.finRange 4).map fun i => [(a x y).neg,d x i,d y i] else []

def loss (p : Chart) (a : Ix p → Ix p → Wire) (s : Side) (ds : Ix p → Arm → Wire) :=
  upper 4 ((outer p s).flatMap fun x =>
    let d := if (color p x).low then 4 else 5
    let parent := (second p s).map (a x)
    let directions := (List.finRange 4).map (ds x)
    (List.range (d+1)).flatMap fun k =>
      let eq := equalCount k parent
      List.replicate (6-2*(5-d)-k*(d-k)) eq ++
        (List.range k).flatMap (fun j => List.replicate (d-k) (conj eq (atLeast (j+1) directions).neg)))

def repeated (p : Chart) (a near : Ix p → Ix p → Wire) : List Row :=
  let rs := table (repeats p.shape a)
  let lows := select p Color.low
  (sites p.shape).flatMap fun x =>
    let bs := (sites p.shape).flatMap (read rs x)
    if (color p x).low then [upper 0 bs] else [upper 3 bs] ++ lows.flatMap fun u =>
      [[(a x u).neg,(atLeast 2 bs).neg]] ++
      (if p.triangularFree then [[(near x u).neg,(atLeast 3 bs).neg]] else [])

def otherLows (p : Chart) (a near : Ix p → Ix p → Wire) : List Row :=
  let es := edgeList p.shape a
  let lows := select p Color.low
  lows.flatMap fun u =>
    let b := fun x => if x=u then Lit.fixed false else conj (near u x) (a u x).neg
    ((if p.separated then lows.filterMap fun w => if u<w then some [(near u w).neg] else none else []) ++
     (match color p u with
      | .rest .. => es.map fun (x,y) => [(a x y).neg,(b x).neg,(b y).neg]
      | _ => []))

def upperPairs (p : Chart) : List (Ix p × Ix p) :=
  (sites p.shape).flatMap fun i => ((sites p.shape).filter fun j => i<j).map (i,·)

def lexBit : List (Wire × Wire) → Wire
  | [] => .fixed true
  | (a,b)::xs =>
    if a=b then lexBit xs else
      conj (disj a b.neg) (disj (conj a b.neg) (lexBit xs))

def orderRows (p : Chart) (a : Ix p → Ix p → Wire) : List Row :=
  let ps := upperPairs p
  (sites p.shape).flatMap fun x => (sites p.shape).filterMap fun y =>
    if y.val=x.val+1 ∧ color p x=color p y then
      let sw := Equiv.swap x y
      some [lexBit (ps.map (fun (i,j) => (a i j,a (sw i) (sw j))))]
    else none

def rows (p : Chart) : List Row :=
  let a := read (table (arc p))
  let near := read (table (nearBit p.shape a))
  let rooted := [false,true].flatMap fun s =>
    let ds := read (table (dBit p a s))
    (loss p a s ds) :: cover p a s ds
  degreeRows p.shape a ++ rooted ++ triangleRows p.shape a ++ repeated p a near ++
    otherLows p a near ++ orderRows p a ++ farRows p.shape a near

def cnf (p : Chart) := formula (rows p)

/-- The two matching sizes are the number of joined arms and the number of
unused arm pairs having two common children. The remaining low points lie in O
in the 128- and 129-edge cases. -/
def make (k r low : Nat) : Chart :=
  let arms := List.finRange 4
  let cell := fun (i j : Arm) =>
    if i.val<k ∨ j.val<k then 0 else 1+(decide (i=j ∧ i.val<k+r)).toNat
  let roots := [Color.root false,Color.root true]
  let spokes := [false,true].flatMap fun s => arms.map (Color.spoke s)
  let shared := arms.flatMap fun i => arms.flatMap fun j =>
    List.replicate (cell i j) (Color.rest (some i) (some j) false)
  let pure := [false,true].flatMap fun s => arms.flatMap fun i =>
    let n := 4 - (decide (i.val<k)).toNat - (arms.map (cell i)).sum
    List.replicate n (if s then Color.rest none (some i) false else Color.rest (some i) none false)
  let start := roots ++ spokes ++ shared ++ pure
  { colors := (start ++ List.replicate low (Color.rest none none true) ++
        List.replicate (52-start.length-low) (Color.rest none none false)).toArray
    matched := k, triangularFree := decide (low=0), separated := true }

end H127Twin
