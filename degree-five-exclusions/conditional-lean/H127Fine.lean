import H127Profiles

namespace H127Fine
open H127SAT H127Circuit H35Gadgets

structure Spec where
  param : Params
  counts : List Nat
  extra : List (List Nat)
  deriving Inhabited

def Spec.base (f : Spec) := shape f.param f.counts
def Spec.vectors (f : Spec) :=
  (List.replicate 21 ([] : List Nat) ++ f.extra ++ (pairs.zip f.counts).flatMap fun (p,n) =>
    List.replicate n ((List.finRange 4).map fun i => (decide (i ∈ p)).toNat)).toArray
def get (f : Spec) (x : Id f.base) (i : Fin 4) := ((f.vectors[x.val]?).getD [])[i.val]?.getD 0

def permits (s : Shape) (v : Id s → Fin 4 → Nat) (x y : Id s) : Bool :=
  let tx := tag s x
  let ty := tag s y
  if tx.outer && ty.outer then (List.finRange 4).all (fun i => v x i > 0 || v y i > 0)
  else if tx.second && ty.outer then (List.finRange 4).all (fun i => !(tx.branch i) || v y i > 0)
  else if ty.second && tx.outer then (List.finRange 4).all (fun i => !(ty.branch i) || v x i > 0)
  else true

def arc (s : Shape) (v : Id s → Fin 4 → Nat) (x y : Id s) : Wire :=
  if permits s v x y then edge s x y else .fixed false

def projectedNear (s : Shape) (v : Id s → Fin 4 → Nat) (a : Id s → Id s → Wire) (x y : Id s) : Wire :=
  match tag s x, tag s y with
  | .spoke i,t => if t.outer then .fixed (decide (v y i > 0)) else nearBit s a x y
  | t,.spoke i => if t.outer then .fixed (decide (v x i > 0)) else nearBit s a x y
  | _,_ => nearBit s a x y

def demands (s : Shape) (v : Id s → Fin 4 → Nat) (a : Id s → Id s → Wire) : List Row :=
  (outside s).flatMap fun x =>
    let d := (degreeRange s (tag s x)).1
    let k := ((List.finRange 4).map (v x)).sum
    bounds (d-k) (d-k) ((outside s).map (a x)) ++
      (List.finRange 4).flatMap (fun i => bounds (v x i) (v x i) ((children s i).map (a x)))

def childDegrees (s : Shape) (a : Id s → Id s → Wire) : List Row :=
  if s.innerArcs=0 && s.lowSecond=0 then (second s).flatMap fun z => bounds 4 4 ((outside s).map (a z))
  else []

def isLow (s : Shape) (x : Id s) : Bool := tag s x == .low || tag s x == .root

/-- The edge list uses each unordered pair only once, so the 52-vertex four-root
budget bounds the number of selected second-layer pairs by one. -/
def lowInner (s : Shape) (a near : Id s → Id s → Wire) : List Row :=
  if s.labels.size=52 then
    ((outside s).filter fun x => tag s x == .low).map fun u =>
      let b := fun x => if u=x then Lit.fixed false else conj (near u x) (a u x).neg
      upper 1 ((edgeList s a).map fun (x,y) => conj (a x y) (conj (b x) (b y)))
  else []

def repRows (s : Shape) (a near : Id s → Id s → Wire) : List Row :=
  let repTable := table (repeats s a)
  (sites s).flatMap fun x =>
    let bs := (sites s).flatMap (read repTable x)
    if isLow s x then [upper 0 bs] else
      [upper 3 bs] ++ ((sites s).filter (isLow s)).flatMap fun u =>
        [[(a x u).neg,(atLeast (if s.labels.size=51 then 3 else 2) bs).neg]] ++
        (if s.labels.size=52 && s.triangleFree && s.lowSecond=0 &&
            s.labels.toList.count .low=1 then [[(near x u).neg,(atLeast 3 bs).neg]] else [])

def rows (f : Spec) : List Row :=
  let s := f.base
  let vm := table (get f)
  let v := read vm
  let am := table (arc s v)
  let a := read am
  let nm := table (projectedNear s v a)
  let near := read nm
  degreeRows s a ++ demands s v a ++ childDegrees s a ++ triangleRows s a ++ repRows s a near ++
    lowInner s a near ++ farRows s a near

def cnf (f : Spec) := formula (rows f)
end H127Fine
