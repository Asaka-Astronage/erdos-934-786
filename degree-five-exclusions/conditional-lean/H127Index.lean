import H35CNF
import H127TwinB
import H127TwinIndex
import H127EdgeHeader
namespace H35_127
open H35Gadgets

def join {a b : Nat} (f : Fin a→Formula) (g : Fin b→Formula) : Fin (a+b)→Formula := Fin.addCases f g

abbrev K := 50+(H127Twin.Size+(H127Twin.BSize+(H127Edge.NFrames+(H127Edge.NQueries+20))))
def cnf : Fin K→Formula := join H35SAT.cnf (join H127Twin.indexed (join H127Twin.bcnf
  (join H127Edge.indexed (join H127Edge.coverCNF H127Edge.headerCNF))))

def writeDimacs (k : Fin K) (path : System.FilePath) : IO Unit := H127SAT.writeDimacs (cnf k) path

lemma split {a b : Nat} {f : Fin a→Formula} {g : Fin b→Formula}
    (h : ∀ k,¬∃ σ,Satisfies (join f g k) σ) :
    (∀ k,¬∃ σ,Satisfies (f k) σ) ∧ (∀ k,¬∃ σ,Satisfies (g k) σ) := by
  exact ⟨fun k => by simpa [join] using h (Fin.castAdd b k),
    fun k => by simpa [join] using h (Fin.natAdd a k)⟩
end H35_127
