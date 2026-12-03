import H127BestEncoding
namespace H127Edge
open H127Circuit H127SAT H127Twin H35Gadgets
def colorArms (p : Frame) :=
  let arms := select p (fun l => match l with | .arm .. => true | _ => false)
  let meets := fun x => arms.any (fun y => arc p x y == .fixed true)
  arms.filter meets ++ arms.filter (fun x => !meets x)
def colorPairs (p : Frame) := (sites p.shape).flatMap fun i => (colorArms p).map (i,·)
def colorRank (p : Frame) (m : Matrix p.shape) :=
  (colorPairs p).map (fun (i,j) => (isNear m i j).toNat) ++ ranked p m

def colorRows (p : Frame) (a near : Ix p→Ix p→Wire) :=
  let cs := colorPairs p
  let ps := pairs (sites p.shape)
  (sites p.shape).flatMap fun x => (sites p.shape).filterMap fun y =>
    if y.val=x.val+1 ∧ label p x=label p y then
      let sw := Equiv.swap x y
      some [lexBit (cs.map (fun (i,j) => (near i j,near (sw i) (sw j))) ++
        ps.map (fun (i,j) => (a i j,a (sw i) (sw j))))]
    else none

def colored (p : Frame) :=
  let a := read (table (arc p))
  let n := read (table (nearBit p.shape a))
  degreeRows p.shape a ++ rooted p a false ++ rooted p a true ++ triangleRows p.shape a ++
    limits p a n ++ colorRows p a n ++ farRows p.shape a n

def colorCNF (p : Frame) := formula (colored p ++ bestRows p (read (table (arc p))))
end H127Edge
