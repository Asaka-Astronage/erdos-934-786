import H127SigEncoding
namespace H127FreeMap
open H127Edge H127Circuit H127SAT H35Gadgets
def surviving (k : Fin NFrames) :=
  !(entry k).free || ([33,34,35,36,37,39,40,42,43,98,111,119] : List Nat).contains k.val

def injections : Nat → List Branch → List (List Branch)
  | 0,_ => [[]]
  | n+1,ls => ls.flatMap fun x => (injections n (ls.erase x)).map (x::·)
def links (p : Frame) (l r : Branch) := p.special.any fun c => bit c.1 l && bit c.2 r
def pattern (p : Frame) (ls rs : List Branch) :=
  ls.flatMap fun l => rs.map (links p l)
def pool (allowed : Fin NFrames→Bool) (p : Frame) :=
  let ps := injections 4 (List.finRange 4)
  ((List.finRange NFrames).filter fun k => (entry k).free && allowed k &&
    decide ((entry k).special.length≤p.special.length)).flatMap fun k =>
      ps.flatMap fun l => ps.map (pattern (entry k) l)

def tails (b : Bool) (ws : List (List Bool)) := ws.filterMap fun
  | h::t => if h=b then some t else none
  | [] => none

def accepts : List Wire → List (List Bool) → Wire
  | [],ws => .fixed (!ws.isEmpty)
  | b::bs,ws => if ws.isEmpty then .fixed false else
    match b with
    | .fixed t => accepts bs (tails t ws)
    | _ => disj (conj b (accepts bs (tails true ws))) (conj b.neg (accepts bs (tails false ws)))

def arms (p : Frame) (u v : Ix p) := (sites p.shape).filter fun x => x != v && arc p u x == .fixed true
def share (p : Frame) (u v l r : Ix p) :=
  any ((sites p.shape).map (fun z => conj (H127Signature.markFlag p (arc p) u v z)
    (conj (arc p l z) (arc p r z))))
def row (p : Frame) (ws : List (List Bool)) (u v : Ix p) : Row :=
  let us := arms p u v
  let vs := arms p v u
  if us.length=4 ∧ vs.length=4 then
    [(arc p u v).neg,accepts (us.flatMap fun l => vs.map (share p u v l)) ws]
  else [.fixed true]
def known (p : Frame) := select p fun x => match x with
  | .root _ | .arm _ _ => true | _ => false
def extra (f : Fin NFrames→Bool) (p : Frame) :=
  if p.free then
    let ws := (pool f p).eraseDups
    ((pairs (known p)).filter fun (u,v) => arc p u v == .fixed true).map fun (u,v) => row p ws u v
  else []
def cnf (f : Fin NFrames→Bool) (p : Frame) := formula
  (rows p ++ bestRows p (read (table (arc p))) ++ extra f p)
end H127FreeMap
