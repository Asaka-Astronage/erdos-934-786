import H127BestEncoding
namespace H127Edge
open H127Circuit H127SAT H127Twin H35Gadgets
def tiedCap (p : Frame) :=
  if p.edges.length=1 ∧ p.special.length≤1 ∧ excess p false+excess p true≤2 then 1 else min 3 (5*p.edges.length/2)
def tiedRows (p : Frame) : List Row :=
  let a := read (table (arc p))
  let near := read (table (nearBit p.shape a))
  let db := read (table fun x y => atLeast 2 (commonBits p.shape a x y))
  let rs := read (table (repeats p.shape a))
  let rv := ((sites p.shape).map (fun x => (sites p.shape).flatMap (rs x))).toArray
  let rpt := fun (x : Ix p) => rv[x.val]?.getD []
  let av := read (table (fun x y => ([2,3,4,5] : List Nat).map (fun j => atLeast j (commonBits p.shape a x y))))
  (sites p.shape).map (fun x => upper (tiedCap p) (rpt x)) ++
    (pairs (sites p.shape)).map (fun (x,y) => upper (p.edges.length+1) (commonBits p.shape a x y)) ++
    (if p.edges.length=1 then (edgeList p.shape a).map (fun (x,y) =>
      let cs := ((sites p.shape).filter (· != y)).flatMap (fun z => (av y z).map (conj (a x z)))
      [(a x y).neg,(atLeast 1 cs).neg,(atLeast p.special.length (bestMarks p a near db x y)).neg] ++
        upper (excess p false+excess p true) (rpt x ++ rpt y)) else [])
def tiedCNF (p : Frame) := formula (rows p ++ bestRows p (read (table (arc p))) ++ tiedRows p)
end H127Edge
