import H35Descriptors
namespace H35SquareGraph
open H35Enum H35Sq H35Chart
def extraPop (s : H35Sq.Shape) (t : Nat) := if t<23 then 1 else (s.ab != 0).toNat
def exSum (s : H35Sq.Shape) (f : Nat → Nat) := ((List.range 4).map (fun i => extraPop s (20+i)*f (20+i))).sum
def sumLaws (s : H35Sq.Shape) :=
  H35Sq.sumK s+3*exSum s (fun _ => 1)==11+exSum s (H35Sq.weight s) && H35Sq.sumK s≤12 &&
  dirs.all (fun v => exSum s (fun t => pathVec (description s t) v)==extras s v) &&
  (vertices s).all (fun t => dirs.all fun v =>
    decide (0<pathVec (description s t) v)==has (mask (description s t)) v &&
    (repDir (description s t)!=v || 2≤pathVec (description s t) v))
set_option maxHeartbeats 1000000000 in
theorem sums_checked : bases.all sumLaws=true := by decide +kernel
end H35SquareGraph
