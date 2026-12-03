import H127StateEncoding
import H127SquareLocal
namespace H127Compact
open H127Edge H127Circuit H127SAT H127Twin H35Gadgets

def candidates (f : Fin NFrames→Bool) (p : Frame) :=
  ((List.finRange NFrames).filter fun k => f k && (entry k).regular && !(entry k).edges.isEmpty &&
    decide (100*(entry k).edges.length+(entry k).special.length≤100*p.edges.length+p.special.length)).map
    fun k => excess (entry k) false

def bound (f : Fin NFrames→Bool) (p : Frame) := (candidates f p).foldr max 0

def core (p : Frame) :=
  let a := read (table (arc p))
  let near := read (table (nearBit p.shape a))
  degreeRows p.shape a ++ rooted p a false ++ rooted p a true ++ triangleRows p.shape a ++
    orderRows p a ++ farRows p.shape a near

def short (f : Fin NFrames→Bool) (p : Frame) :=
  let b := bound f p
  let a := read (table (arc p))
  let rs := read (table (repeats p.shape a))
  let levels := read (table (commonBits p.shape a))
  let marks := fun u v => (sites p.shape).map (H127Signature.markFlag p a u v)
  let fixed := (sites p.shape).filter fun u => match label p u with | .root _ | .arm .. => true | _ => false
  let special := (pairs fixed).filter fun (u,v) => a u v == .fixed true
  (sites p.shape).map (fun x => upper b ((sites p.shape).flatMap (rs x))) ++
    (if p.edges.length≤1 then (pairs (sites p.shape)).map (fun (u,v) => upper 2 (levels u v)) else []) ++
    H127Signature.localRows p ++
    special.flatMap (fun (u,v) =>
      let cs := bestCross p a (fun x y j => atLeast j (levels x y)) u v
      [[(a u v).neg,(atLeast (p.edges.length+1) cs).neg],
       [(a u v).neg,(atLeast p.edges.length cs).neg,(atLeast (p.special.length+1) (marks u v)).neg]])

def cnf (f : Fin NFrames→Bool) (p : Frame) := formula (core p ++ short f p)
end H127Compact
