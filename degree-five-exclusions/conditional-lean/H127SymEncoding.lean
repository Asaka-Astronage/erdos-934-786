import H127BestEncoding
import H127EdgeOrbit
namespace H127Sym
open H127Edge H127Circuit H127SAT H127Twin H35Gadgets
def rename (g : Motion) : Label→Label
  | .root s => .root s
  | .arm s i => .arm s (g s i)
  | .rest c => .rest (ren g c)
def target (p : Frame) (g : Motion) (x : Ix p) : Ix p :=
  let here := label p x
  let n := ((sites p.shape).take x.val).countP fun y => label p y==here
  ((select p (· == rename g here))[n]?).getD x
def cache (p : Frame) (g : Motion) : Ix p→Ix p :=
  let f := ((sites p.shape).map (target p g)).toArray
  fun x => f[x.val]?.getD x
structure Action (p : Frame) where
  motion : Motion
  move : Equiv.Perm (Ix p)
  tips : keeps p.regular motion
  core : p.edges.Perm (p.edges.map (ren motion))
  cells : p.special.Perm (p.special.map (ren motion))
  labels : ∀ x,rename motion (label p (move x))=label p x

def build (p : Frame) (g : Motion) : Option (Action p) :=
  if h : keeps p.regular g ∧ p.edges.Perm (p.edges.map (ren g)) ∧ p.special.Perm (p.special.map (ren g)) then
    let f := cache p (rev g)
    let b := cache p g
    if v : (∀ x,b (f x)=x) ∧ (∀ x,f (b x)=x) ∧ (∀ x,rename g (label p (f x))=label p x) then
      some ⟨g,⟨f,b,v.1,v.2.1⟩,h.1,h.2.1,h.2.2,v.2.2⟩
    else none
  else none
def actions (p : Frame) := (moves p.regular).filterMap (build p)
def symRows (p : Frame) :=
  let a := read (table (H127Edge.arc p))
  let ps := pairs (sites p.shape)
  (actions p).map fun f => [lexBit (ps.map (fun (i,j) => (a i j,a (f.move i) (f.move j))))]
def symCNF (p : Frame) := formula (rows p ++ bestRows p (read (table (H127Edge.arc p))) ++ symRows p)
end H127Sym
