import H127SigDefs
namespace H127Signature
open H127Edge
def trialList : List Nat := [120, 121, 122, 123, 125, 127, 128, 130, 131, 134, 136, 138, 139, 145, 146, 147, 148, 149, 150, 153, 161, 162, 163, 164, 165, 166, 167, 169, 177, 184, 187, 188, 189, 190, 192, 194, 196, 197, 207, 210, 211, 212, 213, 214, 216, 218, 220, 221, 224, 225, 226, 228, 230, 231, 233, 235, 239, 242, 244, 246, 252]
def surviving (i : Fin NFrames) :=
  let p := entry i
  !(p.regular && p.edges.length==1 && p.special.length≤2) || trialList.contains i.val
end H127Signature
