import H127Edge
open Finset
namespace H127Edge
open H35Gadgets H127Circuit H127SAT H127Twin
variable (p : Frame)

/-- The number of four-cycles through uv, viewed from the u end. -/
def bestCross (a : Ix p → Ix p → Wire) (lv : Ix p → Ix p → Nat → Wire) (u v : Ix p) :=
  ((sites p.shape).filter (· != v)).flatMap fun z => ([2,3,4,5] : List Nat).map fun j => conj (a u z) (lv v z j)

def bestMarks (a near dbl : Ix p → Ix p → Wire) (u v : Ix p) :=
  ((sites p.shape).filter (fun z => z != u && z != v)).map fun z =>
    conj (conj (a u z).neg (a v z).neg)
      (disj (conj (near u z) (near v z)) (if p.free then .fixed false else disj (dbl u z) (dbl v z)))

def bestRows (a : Ix p→Ix p→Wire) : List Row :=
  let near := read (table (nearBit p.shape a))
  let lv := fun x y j => atLeast j (commonBits p.shape a x y)
  let db := read (table fun x y => lv x y 2)
  let allLevels := read (table fun x y => ([2,3,4,5] : List Nat).map (lv x y))
  (edgeList p.shape a).flatMap fun (u,v) =>
    if !p.regular && label p u != .root false then [] else
    let cs := if p.free then [] else ((sites p.shape).filter (· != v)).flatMap fun z =>
      (allLevels v z).map (conj (a u z))
    let ms := bestMarks p a near db u v
    [(a u v).neg :: upper p.edges.length cs,
     [(a u v).neg,(atLeast p.edges.length cs).neg,(atLeast (p.special.length+1) ms).neg]]

def optimized (p : Frame) := formula (rows p ++ bestRows p (read (table (arc p))))

end H127Edge
