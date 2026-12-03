import H35Order
import H35Bridge
import H35RemainingRecipes

namespace H35Label
open H35SAT H35Recipe H35 Finset SimpleGraph
noncomputable section

/-- Equal finite population in each color permits a color-preserving bijection. -/
theorem equiv_of_populations {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq C]
    (f : A → C) (g : B → C) (h : ∀ c, Fintype.card {a // f a=c}=Fintype.card {b // g b=c}) :
    ∃ e : A ≃ B, ∀ a, g (e a)=f a := by
  let t := fun c => Fintype.equivOfCardEq (h c)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight t).trans (Equiv.sigmaFiberEquiv g)),?_⟩
  intro a
  exact (t (f a) ⟨a,rfl⟩).property

def coordName (s : Recipe) (i : Nat) : Nat :=
  if i<6 then i else if s.square && i==6 then 6 else if i<s.boundary then
    7+((List.range 5).find? (fun v => decide (i ∈ (slots s.square)[v]!))).getD 5
  else 12+(((named s).find? (fun (_,ns) => decide (i ∈ ns))).map (fun (b,_) => b.tag)).getD 99

def rootRecipe (k : Fin 50) : Recipe :=
  if k.val<37 then i3 H35Enum.cert.reps[k.val]!
  else if k.val<45 then free H35Free.cert.reps[k.val-37]!
  else square H35Sq.cert.reps[k.val-45]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem exact_recipe : ∀ k, (rootRecipe k).profile=H35SAT.profile k := by decide +kernel

def rowPairs (s : Profile) := (slots s.square).toList.flatMap consecutive
def colPairs (s : Profile) := s.groups.toList.flatMap fun vs => consecutive vs.toList
def swapCheck (s : Profile) (tag : Nat → Nat) : Bool :=
  let check := fun (vs : List Nat) (qs : List Edge) => qs.all fun (i,j) =>
    decide (i ∈ vs ∧ j ∈ vs ∧ i<j ∧ tag i=tag j)
  check s.second (rowPairs s) && check s.outer (colPairs s)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem swaps_checked : ∀ k, swapCheck (H35SAT.profile k) (coordName (rootRecipe k))=true := by decide +kernel

structure WeakFits (s : Profile) (g : GraphBits) : Prop where
  matrix_eq : ∀ a < 54, ∀ b < 54, (adj (matrix s) a b).eval (readGraph g) = edge g a b
  limits : ∀ p ∈ parts s, ∀ z ∈ p.limits, z.1.countP (fun (a,b) => edge g a b)=z.2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem number_edge (e : Fin 54 ≃ ↥(active G)) {i j : Nat} (hi : i<54) (hj : j<54) :
    edge (naming_of_equiv G e).graph i j = decide (G.Adj (e ⟨i,hi⟩).val (e ⟨j,hj⟩).val) := by
  rw [Naming.graph_edge]
  simp only [naming_of_equiv,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]

private theorem sorted_sites (s : Profile) : s.second.Pairwise (· < ·) ∧ s.outer.Pairwise (· < ·) := by
  have ha (a b : Nat) : (vertices a b).Pairwise (· < ·) := List.pairwise_lt_range' ..
  exact ⟨ha ..,ha ..⟩

private theorem separate_sites (s : Profile) {r c : Nat} (hr : r ∈ s.second) (hc : c ∈ s.outer) : r ≠ c := by
  have hs : 6 ≤ s.split ∧ s.split ≤ 54 := by unfold Profile.split; split <;> decide
  have h1 := (mem_vertices hs.1).mp hr
  have h2 := (mem_vertices hs.2).mp hc
  omega

theorem ordered_numbering (k : Fin 50) (tag : V → Nat)
    (pop : ∀ c, Fintype.card {i : Fin 54 // coordName (rootRecipe k) i.val=c} =
      Fintype.card {v : ↥(active G) // tag v.val=c})
    (weak : ∀ e : Fin 54 ≃ ↥(active G), (∀ i, tag (e i).val=coordName (rootRecipe k) i.val) →
      WeakFits (H35SAT.profile k) (naming_of_equiv G e).graph) :
    ∃ L : Naming G, LabelFits (H35SAT.profile k) L.graph := by
  classical
  let s := H35SAT.profile k
  let name := coordName (rootRecipe k)
  let S := univ.filter (fun e : Fin 54 ≃ ↥(active G) => ∀ i, tag (e i).val=name i.val)
  let M := fun (e : Fin 54 ≃ ↥(active G)) => H35SAT.edge (naming_of_equiv G e).graph
  obtain ⟨e,he⟩ := equiv_of_populations (fun i : Fin 54 => name i.val) (fun v : ↥(active G) => tag v.val) pop
  have hS : S.Nonempty := ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have hswap := swaps_checked k
  obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp hswap
  have row (p : Edge) (hp : p ∈ rowPairs s) :
      p.1 ∈ s.second ∧ p.2 ∈ s.second ∧ p.1<p.2 ∧ name p.1=name p.2 :=
    of_decide_eq_true (List.all_eq_true.mp hr p hp)
  have col (p : Edge) (hp : p ∈ colPairs s) :
      p.1 ∈ s.outer ∧ p.2 ∈ s.outer ∧ p.1<p.2 ∧ name p.1=name p.2 :=
    of_decide_eq_true (List.all_eq_true.mp hc p hp)
  have exchange (e : Fin 54 ≃ ↥(active G)) (he : e ∈ S) (i j : Nat) (hi : i<54) (hj : j<54) (hn : name i=name j) :
      ∃ e' ∈ S, ∀ r < 54, ∀ c < 54, M e' r c = M e (Equiv.swap i j r) (Equiv.swap i j c) := by
    let sw := Equiv.swap (⟨i,hi⟩ : Fin 54) ⟨j,hj⟩
    have hsv (v : Fin 54) : (sw v).val=Equiv.swap i j v.val := by
      by_cases hv : v.val=i
      · have hv' : v=⟨i,hi⟩ := Fin.ext hv
        simp [sw,hv',Equiv.swap_apply_left]
      · by_cases hj' : v.val=j
        · have hv' : v=⟨j,hj⟩ := Fin.ext hj'
          simp [sw,hv',Equiv.swap_apply_right]
        · simp [sw,Equiv.swap_apply_def,Fin.ext_iff,hv,hj']
    refine ⟨sw.trans e,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · intro v
      change tag (e (sw v)).val=name v.val
      rw [(mem_filter.mp he).2,hsv,Equiv.swap_apply_def]
      split <;> first | split <;> simp_all | simp_all
    · intro r hr c hc'
      have hr' : Equiv.swap i j r < 54 := hsv ⟨r,hr⟩ ▸ (sw ⟨r,hr⟩).isLt
      have hc'' : Equiv.swap i j c < 54 := hsv ⟨c,hc'⟩ ▸ (sw ⟨c,hc'⟩).isLt
      have h1 : sw ⟨r,hr⟩ = ⟨Equiv.swap i j r,hr'⟩ := Fin.ext (hsv _)
      have h2 : sw ⟨c,hc'⟩ = ⟨Equiv.swap i j c,hc''⟩ := Fin.ext (hsv _)
      simp only [M,number_edge G (sw.trans e) hr hc',number_edge G e hr' hc'',Equiv.trans_apply,h1,h2]
  have ord := sorted_sites s
  obtain ⟨e,hes,hrows,hcols⟩ := H35Order.simultaneous hS M s.second s.outer ord.1 ord.2 (rowPairs s) (colPairs s)
    (fun p hp => ⟨(row p hp).1,(row p hp).2.2.1⟩) (fun p hp => ⟨(col p hp).1,(col p hp).2.2.1⟩) (by
      intro e he p hp
      obtain ⟨hi,hj,_,hn⟩ := row p hp
      obtain ⟨e',he',hh⟩ := exchange e he _ _ (s.second_bounded hi) (s.second_bounded hj) hn
      refine ⟨e',he',fun r hr c hc => ?_⟩
      rw [hh _ (s.second_bounded hr) _ (s.outer_bounded hc)]
      have h' : Equiv.swap p.1 p.2 c=c := by
        simp [Equiv.swap_apply_def,(separate_sites s hi hc).symm,(separate_sites s hj hc).symm]
      rw [h']) (by
      intro e he p hp
      obtain ⟨hi,hj,_,hn⟩ := col p hp
      obtain ⟨e',he',hh⟩ := exchange e he _ _ (s.outer_bounded hi) (s.outer_bounded hj) hn
      refine ⟨e',he',fun r hr c hc => ?_⟩
      rw [hh _ (s.second_bounded hr) _ (s.outer_bounded hc)]
      have h' : Equiv.swap p.1 p.2 r=r := by
        simp [Equiv.swap_apply_def,separate_sites s hr hi,separate_sites s hr hj]
      rw [h'])
  have W := weak e (mem_filter.mp hes).2
  exact ⟨naming_of_equiv G e,W.matrix_eq,W.limits,fun _ hg _ hp =>
    hrows _ (List.mem_flatMap.mpr ⟨_,hg,hp⟩),fun _ hg _ hp => hcols _ (List.mem_flatMap.mpr ⟨_,hg,hp⟩)⟩

end
end H35Label
#print axioms H35Label.ordered_numbering
