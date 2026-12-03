import H127FreeMapEncoding
import H127SquareLocal
namespace H127Ring
open H127Edge H127Circuit H127SAT H127Twin H35Gadgets H127FreeMap
/-- A raw counterexample would have to avoid each chart already ruled out at every root. -/
def surviving (k : Fin NFrames) :=
  ([33,34,35,36,37,39,40,42,43,120,121,122,125,127,128,131,134,145,146,148,149,150,153,161,162,163,
    165,166,169,184,188,190,196,197,207,210,212,213,214,216,218,221,224,225,226,230,231,233,235,239,246,
    879,909,939,947] : List Nat).contains k.val

def linked (p : Frame) (s t : Bool) (i j : Branch) :=
  p.special.any fun z => bit (z.get s) i && bit (z.get t) j

def within {α β : Type} (ls : List α) (f : α→α→β) : List β := match ls with
  | [] => [] | x::xs => xs.map (f x) ++ within xs f

def signature (p : Frame) (l r : List Branch) :=
  l.flatMap (fun i => r.map (p.crosses i)) ++ l.flatMap (fun i => r.map (linked p false true i)) ++
    within l (linked p false false) ++ within r (linked p true true) ++
    ([1,2,3,4,5,6] : List Nat).map fun n => decide (n≤p.special.length)

def pool (f : Fin NFrames→Bool) (cap : Nat) :=
  let ps := injections 4 (List.finRange 4)
  ((List.finRange NFrames).filter fun k => (entry k).regular && !(entry k).edges.isEmpty && f k &&
    decide (100*(entry k).edges.length+(entry k).special.length≤cap)).flatMap fun k =>
    ps.flatMap fun l => ps.map (signature (entry k) l)

def seen (p : Frame) (u v : Ix p) (l r : List (Ix p)) :=
  let sh := share p u v
  let a := read (table (arc p))
  let ms := (sites p.shape).map (H127Signature.markFlag p a u v)
  l.flatMap (fun i => r.map (a i)) ++ l.flatMap (fun i => r.map (sh i)) ++
    within l sh ++ within r sh ++ ([1,2,3,4,5,6] : List Nat).map (fun n => atLeast n ms)

def row (p : Frame) (ws : List (List Bool)) (e : H127Signature.Quad p) : Row :=
  let (u,v,l,r) := e
  let ls := arms p u v
  let rs := arms p v u
  if ls.length=4 ∧ rs.length=4 ∧ l≠v ∧ r≠u then
    [(arc p u v).neg,(arc p u l).neg,(arc p v r).neg,(arc p l r).neg,accepts (seen p u v ls rs) ws]
  else [.fixed true]
def extra (f : Fin NFrames→Bool) (p : Frame) :=
  let ws := (pool f (100*p.edges.length+p.special.length)).eraseDups
  (H127Signature.checks p).map (row p ws)
def cnf (f : Fin NFrames→Bool) (p : Frame) := formula (rows p ++ H127Signature.localRows p ++ extra f p)
end H127Ring
