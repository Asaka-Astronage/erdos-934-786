import H127Certified
open H35Gadgets

theorem h_three_five_le_127_of_unsat
    (hunsat : ∀ k : Fin H127Certified.K, ¬∃ σ,Satisfies (H127Certified.cnf k) σ) :
    Erdos934.h 3 5 ≤ 127 :=
  H127Certified.chosen.sound hunsat

#print axioms h_three_five_le_127_of_unsat
