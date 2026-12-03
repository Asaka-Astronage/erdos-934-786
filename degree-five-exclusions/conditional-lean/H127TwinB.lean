import H127TwinIndex

set_option maxRecDepth 8192
namespace H127Twin
abbrev Cell := Option Arm × Option Arm
inductive Extra where
  | two (left right : Option Arm)
  | shared (i j : Arm)
  deriving Inhabited, DecidableEq, Repr

def Extra.targets : Extra → List Cell
  | .two i j => ((i.toList.map fun a => (some a,none)) ++ (j.toList.map fun b => (none,some b))) ++
      List.replicate (4-i.toList.length-j.toList.length) (none,none)
  | .shared i j => (some i,some j)::List.replicate 3 (none,none)

def recolor (t : List Cell) : List Color → List Color
  | [] => []
  | c::cs => match c with
    | .rest a b _ =>
      if (a,b) ∈ t then .rest a b true :: recolor (t.erase (a,b)) cs else c :: recolor t cs
    | _ => c :: recolor t cs

def makeB (k r : Nat) (h : Extra) : Chart :=
  let p := make k r 0
  {p with colors := (recolor h.targets p.colors.toList).toArray, triangularFree := false, separated := false}

def extras : List Extra :=
  let arms := List.finRange 4
  let choices := none :: arms.map some
  (choices.flatMap fun i => choices.map (Extra.two i)) ++ arms.flatMap (fun i => arms.map (Extra.shared i))

def bcodes := (List.range 5).flatMap fun k => (List.range (5-k)).flatMap fun r =>
  extras.filterMap fun h =>
    if ((makeB k r h).colors.toList.countP Color.low)=6 then some (k,r,h) else none

abbrev BSize := bcodes.length
def bchart (i : Fin BSize) := let (k,r,h) := bcodes.get i; makeB k r h
def bcnf (i : Fin BSize) := cnf (bchart i)
end H127Twin
