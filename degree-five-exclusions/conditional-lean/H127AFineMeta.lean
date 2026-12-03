import H127AAlignment
import H127QData
namespace H127AFine
open H127A H127Q H35Gadgets
def expandConfig (p : Configuration) := p.vectors ++ groups.flatMap
  (fun j => List.replicate (p.populations[j.val]?.getD 0) (normal j))
def readVector (g : Equiv.Perm Axis) (v : Code) : Vector4 := fun i => coord v (g.symm i)
def CorrectRotation (f : H127Fine.Spec) (g : Equiv.Perm Axis) : Prop :=
  ((expandConfig (turnConfig f g)).map (readVector g)).Perm (outerVecs f)
instance (f : H127Fine.Spec) (g : Equiv.Perm Axis) : Decidable (CorrectRotation f g) := by
  unfold CorrectRotation; infer_instance
def headerTest (i : Fin 24) :=
  ((List.finRange table.size).filter (fun k => k.val%24=i.val)).all (fun k =>
    decide (Good (spec k)) && (H127Edge.permList axes).all (fun g => decide (CorrectRotation (spec k) g)))
def headerCNF (i : Fin 24) : Formula := if headerTest i then ⟨1,#[#[1],#[-1]]⟩ else ⟨1,#[]⟩
lemma header_checked (h : ∀ i,¬∃ σ,Satisfies (headerCNF i) σ) (k : Fin table.size) :
    Good (spec k) ∧ ∀ g∈H127Edge.permList axes, CorrectRotation (spec k) g := by
  let i : Fin 24 := ⟨k.val%24,Nat.mod_lt _ (by decide)⟩
  have ok : headerTest i=true := by
    by_contra! hn
    exact h i ⟨fun _ => false,by simp [headerCNF,hn,Satisfies]⟩
  have hh := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp ok) k
    (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [i]⟩))
  exact ⟨of_decide_eq_true hh.1,fun g hg => of_decide_eq_true ((List.all_eq_true.mp hh.2) g hg)⟩
end H127AFine
