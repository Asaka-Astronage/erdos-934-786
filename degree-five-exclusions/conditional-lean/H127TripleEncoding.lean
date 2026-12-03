import H127BestEncoding
namespace H127Edge
open H127Circuit H127SAT H127Twin H35Gadgets

def secondBit {p : Frame} (a n : Ix p→Ix p→Wire) (u y : Ix p) :=
  if u=y then Lit.fixed false else conj (n u y) (a u y).neg

def baseCost (bs : List Wire) := List.replicate 4 (atLeast 1 bs).neg ++
  List.replicate 2 (atLeast 2 bs).neg ++ List.replicate 2 (atLeast 4 bs) ++ List.replicate 4 (atLeast 5 bs)

def triplePay (p : Frame) (a n : Ix p→Ix p→Wire) (u z : Ix p) :=
  let b := secondBit (p:=p) a n u
  let inn := (edgeList p.shape a).map fun (x,y) => conj (a x y) (conj (b x) (b y))
  let cost := (sites p.shape).flatMap fun x =>
    let allow := if x=u then Lit.fixed false else conj (n u x).neg (a x z).neg
    let bs := (sites p.shape).map (fun y => conj (a x y) (b y))
    (baseCost bs).map (conj allow)
  (List.replicate 5 inn).flatten ++ cost

def tripleRows (p : Frame) :=
  let a := read (table (arc p))
  let n := read (table (nearBit p.shape a))
  (sites p.shape).flatMap fun u => ((sites p.shape).filter (fun z => u != z &&
    3≤(sites p.shape).countP (fun y => a u y == .fixed true && a z y == .fixed true))).map fun z =>
    [(secondBit (p:=p) a n u z).neg,(atLeast 3 (commonBits p.shape a u z)).neg] ++ upper 5 (triplePay p a n u z)

def tripleCNF (p : Frame) := formula (rows p ++ tripleRows p)
end H127Edge
