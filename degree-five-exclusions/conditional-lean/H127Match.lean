import H127TwinGeometry
import H35Numbering

open Finset
open scoped BigOperators
namespace H127Match

/-- Complete a bipartite matching to a bijection on equally large finite parts. -/
lemma fill {A B : Type*} [Fintype A] [Fintype B] (hc : Fintype.card A=Fintype.card B)
    (link : A → B → Prop)
    (left : ∀ a b c, link a b → link a c → b=c)
    (right : ∀ a b c, link a c → link b c → a=b) :
    ∃ e : A ≃ B, ∀ a b, link a b → e a=b := by
  classical
  let P := fun a => ∃ b, link a b
  let Q := fun b => ∃ a, link a b
  let f : Subtype P → Subtype Q := fun a => ⟨a.property.choose,⟨a.val,a.property.choose_spec⟩⟩
  let g : Subtype Q → Subtype P := fun b => ⟨b.property.choose,⟨b.val,b.property.choose_spec⟩⟩
  have hf (a : Subtype P) : link a.val (f a).val := a.property.choose_spec
  have hg (b : Subtype Q) : link (g b).val b.val := b.property.choose_spec
  let e : Subtype P ≃ Subtype Q := ⟨f,g,fun a => Subtype.ext (right _ _ _ (hg (f a)) (hf a)),
    fun b => Subtype.ext (left _ _ _ (hf (g b)) (hg b))⟩
  let rest := Fintype.equivOfCardEq (α:={a // ¬P a}) (β:={b // ¬Q b})
    (by rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,hc,Fintype.card_congr e])
  let whole := (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr e rest).trans (Equiv.sumCompl Q))
  refine ⟨whole,?_⟩
  intro a b hab
  let v : Subtype P := ⟨a,⟨b,hab⟩⟩
  have hv : (Equiv.sumCompl P) (.inl v) = a := rfl
  have h' : (Equiv.sumCompl P).symm a = .inl v := (Equiv.symm_apply_eq _).mpr hv.symm
  change (Equiv.sumCompl Q) ((Equiv.sumCongr e rest) ((Equiv.sumCompl P).symm a)) = b
  rw [h']
  exact left _ _ _ (hf v) hab

def band (k r : Nat) (i : Fin 4) : Fin 3 := if i.val<k then 0 else if i.val<k+r then 1 else 2

theorem bands : ∀ k r : Fin 5, k.val+r.val≤4 → ∀ t : Fin 3,
    Fintype.card {i : Fin 4 // band k r i=t} =
      if t=0 then k.val else if t=1 then r.val else 4-k.val-r.val := by decide +kernel

lemma ordered {A : Type*} [Fintype A] (hA : Fintype.card A=4) (color : A → Fin 3) :
    ∃ k r : Nat, k+r≤4 ∧ ∃ e : Fin 4 ≃ A, ∀ i, color (e i) = band k r i := by
  classical
  let n := fun c : Fin 3 => Fintype.card {a // color a=c}
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv color)
  rw [Fintype.card_sigma,hA,Fin.sum_univ_three] at he
  change n 0+n 1+n 2=4 at he
  have hkr : n 0+n 1≤4 := by omega
  let k : Fin 5 := ⟨n 0,by omega⟩
  let r : Fin 5 := ⟨n 1,by omega⟩
  refine ⟨k,r,hkr,H35Label.equiv_of_populations _ _ ?_⟩
  intro t
  rw [bands k r hkr]
  change (if t=0 then n 0 else if t=1 then n 1 else 4-n 0-n 1)=n t
  fin_cases t <;> simp <;> omega

end H127Match
