import H127BestEncoding
namespace H127Edge
open H127SAT H127Circuit
def diameterRows (p : Frame) : List Row :=
  let a := read (table (arc p))
  let near := read (table (nearBit p.shape a))
  (sites p.shape).flatMap fun x => ((sites p.shape).filter (· != x)).map fun y =>
    (near x y)::((sites p.shape).filter (fun z => z != x && z != y)).map (fun z => conj (a x z) (near y z))
def diameterCNF (p : Frame) := formula (rows p ++ bestRows p (read (table (arc p))) ++ diameterRows p)
end H127Edge
