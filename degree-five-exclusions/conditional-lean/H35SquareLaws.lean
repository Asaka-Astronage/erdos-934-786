import H35SquarePred
namespace H35Sq
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000 in
theorem laws_checked : bases.all baseLaws=true := by decide +kernel

end H35Sq
