import H127Decisions
namespace H127Certified
open H35Gadgets
/-- Store the finite predicate together with the reduction checked by the kernel. -/
structure Reduction where
  size : Nat
  input : Fin size → Formula
  sound : (∀ k,¬∃ σ,Satisfies (input k) σ) → Erdos934.h 3 5 ≤ 127

def pack (b : H127Modal.Policy) (r : H127Relay.Routes) : Reduction :=
  ⟨_,H127Modal.family b r,H127Modal.bound b r⟩

/-- The decision table is evaluated when exporting DIMACS. Its large normal form is
unnecessary when applying the bundled proof. -/
opaque chosen : Reduction := pack method route
abbrev K := chosen.size
abbrev cnf := chosen.input
def writeDimacs (k : Fin K) (path : System.FilePath) := H127SAT.writeDimacs (cnf k) path
end H127Certified
