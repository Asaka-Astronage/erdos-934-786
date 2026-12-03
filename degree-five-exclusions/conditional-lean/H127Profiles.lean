import H127Template

namespace H127SAT
open Finset H127Circuit

def pairs : List Dirs := [{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}]
theorem pairs_complete (t : Dirs) (ht : t.card=2) : t ∈ pairs := by
  exact (by decide +kernel : ∀ t : Dirs, t.card=2 → t ∈ pairs) t ht

structure Params where
  vertices : Nat
  lowOuter : Nat
  lowSecond : Nat
  innerEdges : Nat
  cap : Nat
  tri : Bool
  deriving DecidableEq, Inhabited

def Params.outer (p : Params) := p.vertices-21
def Params.parents (p : Params) := 64-2*p.innerEdges-p.lowSecond
def Params.loss (p : Params) := 2*p.parents-4*p.outer

def prefixTags : List Site :=
  [.root] ++ (List.finRange 4).map .spoke ++ (List.finRange 4).flatMap
    (fun i => List.replicate 4 (.child {i}))

def shape (p : Params) (ns : List Nat) : Shape :=
  let normals := (pairs.zip ns).flatMap fun (d,n) => List.replicate n (Site.ordinary d)
  let free := p.outer - p.lowOuter - ns.sum
  {labels := (prefixTags ++ List.replicate p.lowOuter Site.low ++ List.replicate free Site.special ++ normals).toArray
   innerArcs := 2*p.innerEdges, lowSecond := p.lowSecond, repeatCap := p.cap,
   lossCap := p.loss, triangleFree := p.tri}

def parameters129 (i : Nat) : Params := ⟨52,1,0,i,3,true⟩
end H127SAT
