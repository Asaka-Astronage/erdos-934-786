import H127SigEncoding
namespace H127State
open H127Edge H127Circuit H127SAT H35Gadgets
structure Stat where
  cross : Nat
  marks : Nat
  left : Nat
  right : Nat
  deriving DecidableEq,Inhabited,Repr
def stat (p : Frame) : Stat := ⟨p.edges.length,p.special.length,excess p false,excess p true⟩
def states : List Stat := [
  ⟨0,0,0,0⟩,⟨0,1,0,0⟩,⟨0,2,0,0⟩,⟨0,3,0,0⟩,⟨0,6,0,0⟩,⟨1,0,1,1⟩,
  ⟨1,1,1,1⟩,⟨1,1,1,2⟩,⟨1,1,2,1⟩,⟨1,1,2,2⟩,⟨1,2,1,1⟩,⟨1,2,1,2⟩,⟨1,2,2,1⟩,⟨1,2,2,2⟩,
  ⟨1,4,1,1⟩,⟨1,4,2,2⟩,⟨2,0,2,2⟩,⟨2,1,2,2⟩,⟨2,2,2,2⟩,⟨2,2,3,3⟩]
def surviving (k : Fin NFrames) := states.contains (stat (entry k))
def pool (allowed : Fin NFrames→Bool) (p : Frame) :=
  (((List.finRange NFrames).filter fun k => (entry k).regular && allowed k &&
    decide (100*(entry k).edges.length+(entry k).special.length≤100*p.edges.length+p.special.length)).map
    fun k => stat (entry k)).eraseDups
def marks (p : Frame) (a near db : Ix p→Ix p→Wire) (u v : Ix p) :=
  ((sites p.shape).filter fun z => z != u && z != v).map fun z =>
    conj (conj (a u z).neg (a v z).neg) (disj (conj (near u z) (near v z)) (disj (db u z) (db v z)))
def extra (allowed : Fin NFrames→Bool) (p : Frame) :=
  let ss := pool allowed p
  let a := read (table (arc p))
  let near := read (table (nearBit p.shape a))
  let db := read (table fun x y => atLeast 2 (commonBits p.shape a x y))
  let rs := read (table (repeats p.shape a))
  let lv := read (table fun x y => ([2,3,4,5] : List Nat).map (fun j => atLeast j (commonBits p.shape a x y)))
  let rr := ((sites p.shape).map fun u => (sites p.shape).flatMap (rs u)).toArray
  (edgeList p.shape a).map fun (u,v) =>
    let cs := if p.free then [] else ((sites p.shape).filter (· != v)).flatMap fun z => (lv v z).map (conj (a u z))
    let ms := marks p a near db u v
    let checks := ss.map fun (s : Stat) => H127Signature.ands [equalCount s.cross cs,equalCount s.marks ms,
      equalCount s.left (rr[u.val]?.getD []),equalCount s.right (rr[v.val]?.getD [])]
    (a u v).neg :: (if p.free then [] else [(atLeast 1 cs).neg]) ++ checks
def cnf (allowed : Fin NFrames→Bool) (p : Frame) := formula (rows p ++ extra allowed p)
end H127State
