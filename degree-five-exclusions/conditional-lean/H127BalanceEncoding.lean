import H127BestEncoding
namespace H127Edge
open H127SAT H127Circuit H35Gadgets

def actualCharge (p : Frame) (a : Ix p→Ix p→Wire) (s : Bool) :=
  let U := outer p s
  let A := first p s
  let inn := (pairs (second p s)).map (fun (x,y) => a x y)
  let d := read (table (fun x i => any ((branch p s i).map (a x))))
  (List.replicate A.length inn).flatten ++ U.flatMap (pathTerms p a s) ++ (pairs U).flatMap
    (fun (x,y) => A.map (fun i => conj (a x y) (conj (d x i) (d y i))))

def actualExtra (p : Frame) (a : Ix p→Ix p→Wire) (s : Bool) :=
  (outer p s).flatMap (fun x => (second p s).flatMap fun z => List.replicate (parentCount p s z-1) (a x z))

def balanceRows (p : Frame) (s : Bool) :=
  let a := read (table (arc p))
  let pay := actualCharge p a s
  let q := actualExtra p a s
  let b := excess p s
  (List.range (3*b+1)).map fun j =>
    [(equalCount j q).neg,if 19*b≤31+4*j then equalCount (31+4*j-19*b) pay else .fixed false]

def balanceCNF (p : Frame) := formula (rows p ++ bestRows p (read (table (arc p))) ++ balanceRows p false ++ balanceRows p true)

end H127Edge
