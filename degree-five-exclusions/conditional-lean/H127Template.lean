import H127Circuit

namespace H127SAT
open H35Gadgets H127Circuit

abbrev Dirs := Finset (Fin 4)
inductive Site where
  | root
  | spoke (i : Fin 4)
  | child (parents : Dirs)
  | low
  | special
  | ordinary (parents : Dirs)
  deriving DecidableEq, Inhabited

def Site.outer : Site → Bool
  | .low | .special | .ordinary _ => true
  | _ => false
def Site.second : Site → Bool
  | .child _ => true
  | _ => false
def Site.branch (d : Fin 4) : Site → Bool
  | .child ds => decide (d ∈ ds)
  | _ => false

structure Shape where
  labels : Array Site
  innerArcs : Nat
  lowSecond : Nat
  -- Global cap on repeated two-step destinations in triangle-free graphs.
  -- 0 disables these extra constraints.
  repeatCap : Nat
  lossCap : Nat
  triangleFree : Bool
  deriving Inhabited

abbrev Id (s : Shape) := Fin s.labels.size
def sites (s : Shape) : List (Id s) := List.finRange _
def tag (s : Shape) (x : Id s) := s.labels[x.val]
def second (s : Shape) := (sites s).filter (fun x => (tag s x).second)
def outside (s : Shape) := (sites s).filter (fun x => (tag s x).outer)
def children (s : Shape) (d : Fin 4) := (sites s).filter (fun x => (tag s x).branch d)

def restricted (s : Shape) : Site → Site → Option Bool
  | .root,.spoke _ | .spoke _,.root => some true
  | .root,_ | _,.root => some false
  | .spoke d,.child ds | .child ds,.spoke d => some (decide (d ∈ ds))
  | .spoke _,_ | _,.spoke _ => some false
  | .child _,.child _ => if s.innerArcs = 0 then some false else none
  | .child ds,.ordinary p | .ordinary p,.child ds =>
    if ds ⊆ p then none else some false
  | .ordinary p,.ordinary q =>
    if p ∪ q = Finset.univ then none else some false
  | _,_ => none

def edgeID (s : Shape) (x y : Id s) := min x.val y.val * s.labels.size + max x.val y.val
def edge (s : Shape) (x y : Id s) : Wire :=
  if x=y then .fixed false else match restricted s (tag s x) (tag s y) with
    | some b => .fixed b
    | none => .var (.atom (edgeID s x y)) true

def table {n m : Nat} (f : Fin n → Fin m → α) : Vector (Vector α m) n :=
  Vector.ofFn fun i => Vector.ofFn (f i)
def read {n m : Nat} (t : Vector (Vector α m) n) (i : Fin n) (j : Fin m) := (t.get i).get j
@[simp] theorem read_table {n m} (f : Fin n → Fin m → α) (i j) : read (table f) i j = f i j := by
  simp [read,table,Vector.get]; rfl

def nonzero : Wire → Bool
  | .fixed false => false
  | _ => true

def edgeList (s : Shape) (a : Id s → Id s → Wire) :=
  (sites s).flatMap fun x => ((sites s).filter (fun y => x<y && nonzero (a x y))).map (x,·)

def degreeRange (s : Shape) : Site → Nat × Nat
  | .root | .low => (4,4)
  | .child _ => (if s.lowSecond=0 then 5 else 4,5)
  | _ => (5,5)

def upper (n : Nat) (xs : List Wire) : Row := [(atLeast (n+1) xs).neg]
def lower (n : Nat) (xs : List Wire) : Row := [atLeast n xs]
def bounds (l h : Nat) (xs : List Wire) : List Row := [lower l xs,upper h xs]

def degreeRows (s : Shape) (a : Id s → Id s → Wire) : List Row :=
  (sites s).flatMap fun x =>
    let (l,h) := degreeRange s (tag s x)
    bounds l h ((sites s).map (a x))

def parentRows (s : Shape) (a : Id s → Id s → Wire) : List Row :=
  (outside s).flatMap fun x => match tag s x with
    | .ordinary ds => (List.finRange 4).flatMap fun i =>
        let n := (decide (i ∈ ds)).toNat
        bounds n n ((children s i).map (a x))
    | _ => []

def dirBit (s : Shape) (a : Id s → Id s → Wire) (x : Id s) (d : Fin 4) :=
  match tag s x with
  | .ordinary p => Lit.fixed (decide (d ∈ p))
  | _ => any ((children s d).map (a x))

def coverRows (s : Shape) (a : Id s → Id s → Wire) (dir : Id s → Fin 4 → Wire) : List Row :=
  (outside s).flatMap fun x => (outside s).flatMap fun y =>
    if x<y && nonzero (a x y) then (List.finRange 4).map fun i =>
      [(a x y).neg,dir x i,dir y i] else []

def commonBits (s : Shape) (a : Id s → Id s → Wire) (x y : Id s) :=
  (sites s).map fun z => conj (a x z) (a y z)

def nearBit (s : Shape) (a : Id s → Id s → Wire) (x y : Id s) :=
  disj (a x y) (any (commonBits s a x y))

def triangleRows (s : Shape) (a : Id s → Id s → Wire) : List Row :=
  if s.triangleFree then
    (edgeList s a).flatMap fun (x,y) => ((sites s).filter (fun z => y<z)).map fun z =>
      [(a x y).neg,(a x z).neg,(a y z).neg]
  else []

def farRows (s : Shape) (a dist : Id s → Id s → Wire) : List Row :=
  let es := edgeList s a
  es.zipIdx.flatMap fun ((x,y),i) => (es.drop (i+1)).filterMap fun (v,w) =>
    if x≠v ∧ x≠w ∧ y≠v ∧ y≠w then
      some [(a x y).neg,(a v w).neg,dist x v,dist x w,dist y v,dist y w] else none

/-- Sum of the first three excess thresholds at nonadjacent destinations. 
Adjacent destinations are omitted, so this budget also applies in graphs with triangles. -/
def repeats (s : Shape) (a : Id s → Id s → Wire) (x y : Id s) : List Wire :=
  if x=y then [] else
    let ps := commonBits s a x y
    ([2,3,4] : List Nat).map fun k => conj (a x y).neg (atLeast k ps)

def budgetRows (s : Shape) (a dist : Id s → Id s → Wire) : List Row :=
  if s.repeatCap=0 then [] else
    let repTable := table (repeats s a)
    let rep := read repTable
    (sites s).flatMap fun x =>
      let bs := (sites s).flatMap (rep x)
      let threshold := fun k => atLeast k bs
      match tag s x with
      | .root | .low => [upper 0 bs]
      | _ => [upper s.repeatCap bs] ++ ((sites s).filter (fun u =>
          tag s u == .root || tag s u == .low)).flatMap fun u =>
            [[(a x u).neg,(threshold 2).neg]] ++
            (if s.repeatCap=3 && s.triangleFree && s.lowSecond=0 &&
                (s.labels.toList.count .low)=1 && s.labels.size=52
             then [[(dist x u).neg,(threshold 3).neg]] else [])

def level (k : Nat) (xs : List Wire) := atLeast k xs
def exactLevel (k : Nat) (xs : List Wire) := equalCount k xs

/-- Cost 6-2(5-d)-t(d-a), where t counts distinct directions.
The split below is the ordinary parent-count loss plus the cost of repeats. -/
def lossTerms (s : Shape) (a : Id s → Id s → Wire) (dir : Id s → Fin 4 → Wire) (x : Id s) :=
  let parent := (second s).map (a x)
  let directions := (List.finRange 4).map (dir x)
  let d := if tag s x = .low then 4 else 5
  (List.range (d+1)).flatMap fun k =>
    let eq := exactLevel k parent
    List.replicate (6-2*(5-d)-k*(d-k)) eq ++
      (List.range k).flatMap (fun j => List.replicate (d-k) (conj eq (level (j+1) directions).neg))

def specialRows (s : Shape) (a : Id s → Id s → Wire) (dir : Id s → Fin 4 → Wire) : List Row :=
  let rest := (outside s).filter fun x => tag s x == .special || tag s x == .low
  (upper s.lossCap (rest.flatMap (lossTerms s a dir))) ::
    ((rest.filter fun x => tag s x == .special).map fun x =>
      [(exactLevel 2 ((second s).map (a x))).neg,(level 2 ((List.finRange 4).map (dir x))).neg])

def rows (s : Shape) : List Row :=
  let am := table (edge s)
  let a := read am
  let dm := table (dirBit s a)
  let d := read dm
  let nm := table (nearBit s a)
  let near := read nm
  degreeRows s a ++ parentRows s a ++ coverRows s a d ++ triangleRows s a ++
    budgetRows s a near ++ specialRows s a d ++ farRows s a near

def cnf (s : Shape) := formula (rows s)

def writeDimacs (f : Formula) (path : System.FilePath) : IO Unit := do
  let out ← IO.FS.Handle.mk path .write
  out.putStrLn s!"p cnf {f.numVars} {f.clauses.size}"
  for row in f.clauses do
    out.putStrLn (String.join (row.toList.map fun i => s!"{i} ") ++ "0")

end H127SAT
