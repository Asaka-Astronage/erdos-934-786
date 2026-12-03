import H35DemandProof

namespace H35Label
open H35SAT H35Recipe H35Gadgets

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem demands_checked : ∀ k, demandsCheck k=true := by decide +kernel

end H35Label
#print axioms H35Label.demands_checked
