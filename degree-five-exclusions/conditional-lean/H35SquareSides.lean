import H35SquarePred
namespace H35Sq
open H35Enum
def side (b : Shape) (q : Nat) (right : Bool) :=
  if right then (10+q)::rights b q else q::lefts b q
def extraSide (b : Shape) (q : Nat) (right : Bool) :=
  if right then rights b q else lefts b q
def principal (q : Nat) (right : Bool) := if right then 10+q else q

theorem side_cons (s : Shape) (q : Nat) (r : Bool) : side s q r=principal q r::extraSide s q r := by cases r <;> rfl
theorem left_mem {s : Shape} {t q : Nat} : t∈side s q false ↔
    t=q ∨ (20≤t ∧ t<23 ∧ pa (description s t)=1 ∧ mask (description s t)=mask2 q) := by
  simp [side,lefts]; omega
theorem right_mem {s : Shape} {t q : Nat} : t∈side s q true ↔
    t=10+q ∨ (20≤t ∧ t<23 ∧ pa (description s t)=2 ∧ mask (description s t)=31-mask2 q) := by
  simp [side,rights]; omega

theorem mask_pair_unique : ∀ i j : Fin 10, mask2 i=mask2 j → i=j := by decide +kernel
theorem mask_pair_bound : ∀ i : Fin 10, mask2 i≤31 := by decide +kernel
theorem side_unique {s : Shape} {t i j : Nat} {r z : Bool} (hi : i<10) (hj : j<10)
    (h1 : t∈side s i r) (h2 : t∈side s j z) : i=j ∧ r=z := by
  have hm : mask2 i=mask2 j → i=j := fun h => congrArg Fin.val (mask_pair_unique ⟨i,hi⟩ ⟨j,hj⟩ h)
  have hb := mask_pair_bound ⟨i,hi⟩; change mask2 i≤31 at hb
  have hb' := mask_pair_bound ⟨j,hj⟩; change mask2 j≤31 at hb'
  cases r <;> cases z <;> simp only [left_mem,right_mem] at h1 h2 <;> simp <;> omega

theorem zero_pair {s : Shape} {a b : Nat} : zeroOK s a b=true ↔
    ∃ q<10, (a∈side s q false ∧ b∈side s q true) ∨ (a∈side s q true ∧ b∈side s q false) := by
  simp only [zeroOK,numbers,List.any_eq_true,List.mem_range,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,side,Bool.false_eq_true,ite_true,ite_false]
  grind

theorem opposite {s : Shape} {x y q : Nat} {r : Bool} (hq : q<10) (hx : x∈side s q r) :
    zeroOK s x y=true ↔ y∈side s q (!r) := by
  rw [zero_pair]
  constructor
  · rintro ⟨p,hp,⟨hx',hy⟩|⟨hx',hy⟩⟩
    all_goals obtain ⟨rfl,rfl⟩ := side_unique hq hp hx hx'; exact hy
  · intro hy; refine ⟨q,hq,?_⟩
    cases r
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr ⟨hx,hy⟩

theorem extra_side_mem {s : Shape} {q t : Nat} {r : Bool} (h : t∈extraSide s q r) : 20≤t ∧ t<23 := by
  cases r <;> simp [extraSide,lefts,rights] at h <;> omega
theorem extra_nodup (s : Shape) (q : Nat) (r : Bool) : (extraSide s q r).Nodup := by
  have hn : ([20,21,22] : List Nat).Nodup := by decide
  cases r <;> simp only [extraSide,lefts,rights,Bool.false_eq_true,ite_false,ite_true] <;> apply List.Nodup.filter <;> exact hn
theorem side_nodup (s : Shape) {q : Nat} (hq : q<10) (r : Bool) : (side s q r).Nodup := by
  rw [side_cons,List.nodup_cons]; refine ⟨fun h => ?_,extra_nodup ..⟩
  have h' := extra_side_mem h
  cases r <;> simp [principal] at h' <;> omega
end H35Sq
