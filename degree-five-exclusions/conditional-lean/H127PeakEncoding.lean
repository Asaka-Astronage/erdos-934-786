import H127BestEncoding
namespace H127Edge
open H127Circuit H127SAT H35Gadgets H127Twin
def peakCounts (p : Frame) (a near : Ix p→Ix p→Wire) : List Row :=
  let rs := read (table (repeats p.shape a))
  let es := edgeList p.shape a
  let base := (pairs (second p false)).map (fun (y,z) => a y z)
  let b := excess p false
  (sites p.shape).flatMap fun x =>
    let rr := (sites p.shape).flatMap (rs x)
    let bb := fun y => if x=y then Lit.fixed false else conj (near x y) (a x y).neg
    let inn := es.map (fun (y,z) => conj (a y z) (conj (bb y) (bb z)))
    upper b rr :: (List.range (6-2*b)).map (fun j => [(atLeast b rr).neg,(atLeast (j+1) inn).neg,atLeast (j+1) base])

def peakLocal (p : Frame) (a : Ix p→Ix p→Wire) : List Row :=
  let near := read (table (nearBit p.shape a))
  let lv := fun x y j => atLeast j (commonBits p.shape a x y)
  let db := read (table fun x y => lv x y 2)
  let allLevels := read (table fun x y => ([2,3,4,5] : List Nat).map (lv x y))
  (edgeList p.shape a).flatMap fun (u,v) =>
    if label p u != .root false then [] else
    let cs := if p.free then [] else ((sites p.shape).filter (· != v)).flatMap fun z =>
      (allLevels v z).map (conj (a u z))
    let ms := bestMarks p a near db u v
    [(a u v).neg :: upper p.edges.length cs,
     [(a u v).neg,(atLeast p.edges.length cs).neg,(atLeast (p.special.length+1) ms).neg]]

def peakCNF (p : Frame) :=
  let a := read (table (arc p))
  let d := read (table (nearBit p.shape a))
  formula (rows p ++ peakCounts p a d ++ peakLocal p a)
end H127Edge
