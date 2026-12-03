import H127Twin
import H127Model
namespace H127Edge
open H127Circuit H127SAT H35Gadgets H127Twin
abbrev Mask := Fin 16
abbrev Cell := Mask × Mask
abbrev Branch := Fin 4
def bit (m : Mask) (i : Branch) := m.val.testBit i.val
def buildMask (f : Branch → Bool) : Mask := ⟨((List.finRange 4).map fun i => if f i then 2^i.val else 0).sum%16,Nat.mod_lt _ (by decide)⟩
def bits (m : Mask) := (List.finRange 4).countP (bit m)
def single (i : Branch) : Mask := buildMask (· == i)
def Cell.get (m : Cell) (s : Bool) : Mask := if s then m.2 else m.1
def Cell.on (s : Bool) (i : Branch) : Cell := if s then (0,single i) else (single i,0)
def Cell.shared (m : Cell) := m.1 != 0 && m.2 != 0
def Cell.marked (m : Cell) := decide (2≤bits m.1+bits m.2)
structure Frame where
  regular : Bool
  edges : List Cell
  special : List Cell
  deriving Inhabited, DecidableEq, Repr
def Frame.free (p : Frame) := p.regular && p.edges.isEmpty
def tips (reg s : Bool) := (List.finRange 4).filter fun i => reg || s || i.val<3
def Frame.n (p : Frame) := if p.regular then 52 else 51
def Frame.crosses (p : Frame) (i j : Branch) := p.edges.contains (single i,single j)
def load (p : Frame) (s : Bool) (i : Branch) := (p.edges++p.special).countP fun m => bit (m.get s) i
def excess (p : Frame) (s : Bool) := p.edges.length+(p.special.map fun m => bits (m.get s)-1).sum
def forcedInner (p : Frame) (s : Bool) := (p.special.map fun m => if m.shared then bits (m.get (!s)) else 0).sum
inductive Label where
  | root (s : Bool)
  | arm (s : Bool) (i : Branch)
  | rest (m : Cell)
  deriving Inhabited,DecidableEq,Repr,Fintype
def labels (p : Frame) :=
  let start := [Label.root false,.root true] ++ [false,true].flatMap (fun s => (tips p.regular s).map (.arm s)) ++
    p.special.map .rest ++ [false,true].flatMap (fun s => (tips p.regular s).flatMap fun i =>
      List.replicate (4-load p s i) (.rest (.on s i)))
  (start ++ List.replicate (p.n-start.length) (.rest (0,0))).toArray
def Frame.shape (p : Frame) : Shape :=
  { labels := (labels p).map (fun c => if (!p.regular && (c == Label.root false)) then Site.low else Site.special)
    innerArcs:=0, lowSecond:=0, repeatCap:=3, lossCap:=0, triangleFree:=p.regular }
abbrev Ix (p : Frame) := Id p.shape
def label (p : Frame) (i : Ix p) := (labels p)[i.val]'(by simpa [Frame.shape] using i.isLt)

def firstAt : Label → Bool → Bool
  | .root d,s => d != s
  | .arm d _,s => d==s
  | _,_ => false

def secondAt : Label → Bool → Bool
  | .arm d _,s => d != s
  | .rest m,s => m.get s  !=  0
  | _,_ => false

def lastAt : Label → Bool → Bool
  | .rest m,s => m.get s == 0
  | _,_ => false

def armEdge (p : Frame) (s : Bool) (i : Branch) : Label → Bool
  | .root d => s==d
  | .arm d j => s != d && (if s then p.crosses j i else p.crosses i j)
  | .rest m => bit (m.get s) i

def allowed (p : Frame) : Label → Label → Option Bool
  | .root s,t | t,.root s => some (firstAt t s)
  | .arm s i,t => some (armEdge p s i t)
  | t,.arm s i => some (armEdge p s i t)
  | .rest a,.rest b =>
    if (a==(0,0) && b==(0,0)) || (p.regular && [false,true].any (fun s =>
      (List.finRange 4).any fun i => bit (a.get s) i && bit (b.get s) i)) then some false else none

def arc (p : Frame) (x y : Ix p) : Wire :=
  if x=y then .fixed false else match allowed p (label p x) (label p y) with
    | some b => .fixed b
    | none => .var (.atom (edgeID p.shape x y)) true

def select (p : Frame) (q : Label→Bool) := (sites p.shape).filter fun x => q (label p x)
def first (p : Frame) (s : Bool) := select p (firstAt · s)
def second (p : Frame) (s : Bool) := select p (secondAt · s)
def outer (p : Frame) (s : Bool) := select p (lastAt · s)
def branch (p : Frame) (s : Bool) (a : Ix p) := (second p s).filter fun z => (allowed p (label p a) (label p z)).getD false
def parentCount (p : Frame) (s : Bool) (z : Ix p) := (first p s).countP fun a => (allowed p (label p a) (label p z)).getD false
def pairs (xs : List (Fin n)) := xs.flatMap fun x => (xs.filter (fun y => x<y)).map (x,·)
def ranked (p : Frame) (a : Matrix p.shape) := (pairs (sites p.shape)).map fun t => (a t.1 t.2).toNat
def orderRows (p : Frame) (a : Ix p → Ix p → Wire) :=
  let ps := pairs (sites p.shape)
  (sites p.shape).flatMap fun x => (sites p.shape).filterMap fun y =>
    if y.val=x.val+1 ∧ label p x=label p y then
      let sw := Equiv.swap x y
      some [lexBit (ps.map (fun (i,j) => (a i j,a (sw i) (sw j))))]
    else none

def insideCap (p : Frame) (s : Bool) :=
  let b := excess p s
  if p.regular then 6-2*b else if s then (43-20*b)/10 else (8-5*b)/4

def cap (p : Frame) (s : Bool) :=
  let b := excess p s
  if p.regular then 31-7*b else if s then 21-7*b else 8-2*b

def pathTerms (p : Frame) (a : Ix p→Ix p→Wire) (s : Bool) (x : Ix p) :=
  let ps := (second p s).map (a x)
  let lv := fun k => atLeast k ps
  List.replicate 4 (lv 1).neg ++ List.replicate 2 (lv 2).neg ++ List.replicate 2 (lv 4) ++ List.replicate 4 (lv 5) ++
    (second p s).flatMap (fun z => (List.replicate (parentCount p s z-1) z).flatMap fun _ =>
      ([2,3,4,5] : List Nat).map fun j => conj (a x z) (lv j)) ++
    (first p s).flatMap (fun i =>
      let zs := (branch p s i).map (a x)
      ([2,3,4,5] : List Nat).flatMap fun j => ([1,2,3,4,5] : List Nat).map fun k =>
        conj (atLeast j zs) (lv k).neg)

def rooted (p : Frame) (a : Ix p→Ix p→Wire) (s : Bool) : List Row :=
  let U := outer p s
  let A := first p s
  let es := (pairs U).filter fun (x,y) => nonzero (a x y)
  let inn := (pairs (second p s)).map fun (x,y) => a x y
  let dt := table fun x i => any ((branch p s i).map (a x))
  let d := read dt
  let charges := (List.replicate A.length inn).flatten ++ U.flatMap (pathTerms p a s) ++
    es.flatMap fun (x,y) => A.map fun i => conj (a x y) (conj (d x i) (d y i))
  [upper (insideCap p s) inn,upper (cap p s) charges] ++
    es.flatMap fun (x,y) => A.map fun i => [(a x y).neg,d x i,d y i]

def limits (p : Frame) (a near : Ix p→Ix p→Wire) : List Row :=
  let es := edgeList p.shape a
  let rs := read (table (repeats p.shape a))
  (sites p.shape).flatMap fun x =>
    let bb := fun y => if x=y then Lit.fixed false else conj (near x y) (a x y).neg
    let inner := es.map fun (y,z) => conj (a y z) (conj (bb y) (bb z))
    let rr := (sites p.shape).flatMap (rs x)
    let k := if p.regular then 6 else 7
    if p.free then [upper 0 rr,upper k inner] else
      upper 3 rr :: ((List.range 4).map fun j => [(atLeast j rr).neg,(atLeast (k-2*j+1) inner).neg]) ++
      (if p.regular then [] else
        (select p (· == Label.root false)).flatMap fun u =>
          [(upper 2 rr).cons (a x u).neg] ++ (List.range 3).map fun j =>
            [(a x u).neg,(atLeast j rr).neg,(atLeast (4-2*j+1) inner).neg])

def rows (p : Frame) : List Row :=
  let a := read (table (arc p))
  let near := read (table (nearBit p.shape a))
  degreeRows p.shape a ++ rooted p a false ++ rooted p a true ++ triangleRows p.shape a ++
    limits p a near ++ orderRows p a ++ farRows p.shape a near
def cnf (p : Frame) := formula (rows p)
end H127Edge
