import H127EdgeTable
namespace H127Signature
open H127Edge
structure Tag where
  a : Nat
  b : Nat
  left : Bool
  right : Bool
  deriving DecidableEq, Inhabited, Repr

def cellTag (i j : Branch) (c : H127Edge.Cell) : Tag := ⟨bits c.1,bits c.2,bit c.1 i,bit c.2 j⟩
def words (q : Frame) := (List.finRange 4).flatMap fun i =>
  ((List.finRange 4).filter (q.crosses i)).map fun j => q.special.map (cellTag i j)

end H127Signature
