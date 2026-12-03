import H127CoverIndex
namespace H127Edge
open H35Gadgets

def touches (s : Bool) (i : Branch) : Label→Bool
  | .rest m => bit (m.get s) i
  | _ => false

def Header (p : Frame) : Prop :=
  let xs := (labels p).toList
  xs.length=p.n ∧ (∀ s : Bool,xs.count (.root s)=1) ∧
  (∀ s i,xs.count (.arm s i)=if i∈tips p.regular s then 1 else 0) ∧
  (∀ c : Cell,c.marked=true → xs.count (.rest c)=p.special.count c) ∧
  (∀ s i,xs.countP (touches s i)+p.edges.countP (fun c => bit (c.get s) i)=if i∈tips p.regular s then 4 else 0)

instance (p : Frame) : Decidable (Header p) := by unfold Header; infer_instance

def headerBlock (j : Fin 20) := (List.finRange NFrames).filter (fun i => i.val%20==j.val)
def headerTest (j : Fin 20) := (headerBlock j).all fun i => decide (Header (entry i))
def headerCNF (j : Fin 20) : Formula :=
  if headerTest j then ⟨1,#[#[1],#[-1]]⟩ else ⟨1,#[]⟩

lemma header_checked (h : ∀ j : Fin 20,¬∃ σ,Satisfies (headerCNF j) σ) (i : Fin NFrames) : Header (entry i) := by
  let j : Fin 20 := ⟨i.val%20,Nat.mod_lt _ (by decide)⟩
  have ht : headerTest j=true := by
    by_contra! hn
    exact h j ⟨fun _ => false,by simp [headerCNF,hn,Satisfies]⟩
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [j]⟩))
end H127Edge
