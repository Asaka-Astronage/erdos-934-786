import H127SigEncoding
namespace H127Signature
open H127Edge H127Circuit H127SAT H127Twin H35Gadgets

def localMarkRows (p : Frame) (e : Quad p) : List Row :=
  let (u,v,l,r) := e
  let a := read (table (arc p))
  let marks := ((sites p.shape).map (markFlag p a u v)).toArray
  let f := fun (z : Ix p) => marks[z.val]?.getD (.fixed false)
  let filled := (sites p.shape).countP (fun z => f z == .fixed true)
  let off := [(a u v).neg,(a u l).neg,(a v r).neg,(a l r).neg]
  if l=v ∨ r=u ∨ p.edges.length≠1 then [] else
  (off ++ upper p.special.length ((sites p.shape).map f)) ::
   (if p.special.length≤filled then ((sites p.shape).filter (fun z => f z != .fixed true)).map (fun z =>
     (off ++ [(bodyFlag p a u v z).neg]) ++ upper 1 (commonBits p.shape a u z ++ commonBits p.shape a v z)) else [])

def localRows (p : Frame) := (checks p).flatMap (localMarkRows p)
end H127Signature
