import H127Allowed
import H127BestEncoding
namespace H127Signature
open H127Edge H127Circuit H127SAT H127Twin H35Gadgets
def pool (allowed : Fin NFrames→Bool) (p : Frame) :=
  ((List.finRange NFrames).filter (fun i => allowed i &&
    (100*(entry i).edges.length+(entry i).special.length≤100*p.edges.length+p.special.length))).flatMap (fun i => words (entry i))
abbrev Quad (p : Frame) := Ix p × Ix p × Ix p × Ix p
def checks (p : Frame) : List (Quad p) :=
  (select p (· == Label.root false)).flatMap fun u => (select p (· == Label.root true)).flatMap fun v =>
    (select p (fun x => match x with | .arm false _ => true | _ => false)).flatMap fun l =>
    (select p (fun x => match x with | .arm true _ => true | _ => false)).flatMap fun r =>
      if arc p l r == .fixed true then [(v,r,u,l),(r,l,v,u),(l,u,r,v)] else []
def ands (w : List Wire) := w.foldr conj (.fixed true)
def bodyFlag (p : Frame) (a : Ix p→Ix p→Wire) (u v z : Ix p) : Wire :=
  if z=u ∨ z=v then .fixed false else conj (a u z).neg (a v z).neg
def markFlag (p : Frame) (a : Ix p→Ix p→Wire) (u v z : Ix p) :=
  conj (bodyFlag p a u v z) (atLeast 2 (commonBits p.shape a u z ++ commonBits p.shape a v z))
def tagFlag (p : Frame) (a : Ix p→Ix p→Wire) (u v l r z : Ix p) (t : Tag) :=
  ands [markFlag p a u v z,equalCount t.a (commonBits p.shape a u z),equalCount t.b (commonBits p.shape a v z),
    if t.left then a l z else (a l z).neg, if t.right then a r z else (a r z).neg]
def checkRow (p : Frame) (ws : List (List Tag)) (e : Quad p) : Row :=
  let a := read (table (arc p))
  let (u,v,l,r) := e
  let markedBits := (sites p.shape).map (markFlag p a u v)
  let tagBits := fun (t : Tag) => (sites p.shape).map fun z => tagFlag p a u v l r z t
  if l=v ∨ r=u then [.fixed true] else
  [(a u v).neg,(a u l).neg,(a v r).neg,(a l r).neg] ++ ws.map (fun w =>
    ands (equalCount w.length markedBits :: w.eraseDups.map (fun t => atLeast (w.count t) (tagBits t))))
def sigRows (f : Fin NFrames→Bool) (p : Frame) :=
  let ws := (pool f p).eraseDups
  (checks p).map (checkRow p ws)
def spectrumCNF (f : Fin NFrames→Bool) (p : Frame) := formula
  (rows p ++ bestRows p (read (table (arc p))) ++ sigRows f p)
end H127Signature
