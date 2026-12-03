import H35Recipes
import H35_135

/-! Direction coordinates, the ten pair classes, and exact graph statistics
used in the searches. Every coordinate refers to a vertex of the given graph. -/
open Finset SimpleGraph
open scoped BigOperators
namespace H35Chart
open H35
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

structure Frame (u : V) where
  equiv : Fin 5 ≃ ↥(firstLayer G u)

namespace Frame
variable {G} {u : V} (F : Frame G u)

def coord (v : Fin 5) : V := (F.equiv v).val
def dirset (x : V) := univ.filter (fun v : Fin 5 => F.coord v ∈ directions G u x)
def paths (v : Fin 5) (x : V) := pathsVia G u (F.coord v) x
def inc (v : Fin 5) := incidence G u (F.coord v)
def pair (j : Nat) := univ.filter (fun v : Fin 5 => H35Enum.hasDir j v.val)
def index (A : Finset (Fin 5)) := (H35Enum.numbers.find? (fun q => decide (pair q=A))).getD 0

theorem coord_injective : Function.Injective F.coord := fun _ _ h => F.equiv.injective (Subtype.ext h)
theorem coord_mem (v : Fin 5) : F.coord v ∈ firstLayer G u := (F.equiv v).property

theorem dir_card (x : V) : (F.dirset x).card=(directions G u x).card := by
  have he : (F.dirset x).image F.coord = directions G u x := by
    ext v
    simp only [mem_image,dirset,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,h,rfl⟩; exact h
    · intro hv
      have hs : v ∈ firstLayer G u := by
        obtain ⟨p,_,hp⟩ := mem_biUnion.mp hv
        exact (H35.mem_nbr G).mp hp |>.1
      exact ⟨F.equiv.symm ⟨v,hs⟩,by simpa [coord] using hv,by simp [coord]⟩
  rw [← he,card_image_of_injective _ F.coord_injective]

theorem pair_checked (A : Finset (Fin 5)) (h : A.card=2) :
    index A < 10 ∧ pair (index A) = A := by
  have hc : ∀ T : Finset (Fin 5), T.card=2 → index T<10 ∧ pair (index T)=T := by decide +kernel
  exact hc A h

theorem pair_fields : ∀ i : Fin 10, (pair i).card=2 ∧ index (pair i)=i.val := by decide +kernel

theorem union_dirs (hf : ¬Erdos934.HasFarEdges G 3) {x y : V} (hx : x ∈ outer G u)
    (hy : y ∈ outer G u) (he : G.Adj x y) : F.dirset x ∪ F.dirset y=univ := by
  ext i
  have hh := H35.directions_cover G hf hx hy he
  have hm : F.coord i ∈ directions G u x ∪ directions G u y := hh ▸ F.coord_mem _
  simpa [dirset] using mem_union.mp hm

theorem via_pos (v : Fin 5) (x : V) : 0 < F.paths v x ↔ v ∈ F.dirset x := by
  simp only [dirset,mem_filter,mem_univ,true_and]
  exact (direction_iff_path G (F.coord_mem v) x).symm

theorem paths_nodup {x : V} (hd : duplicates G u x=0) (v : Fin 5) :
    F.paths v x = if v ∈ F.dirset x then 1 else 0 := by
  rw [duplicates_paths] at hd
  have hv := single_le_sum (f := fun z => pathsVia G u z x-1) (fun _ _ => Nat.zero_le _) (F.coord_mem v)
  change F.paths v x-1 ≤ _ at hv
  by_cases hm : v ∈ F.dirset x
  · rw [if_pos hm]; have hp := (F.via_pos v x).mpr hm; omega
  · rw [if_neg hm]; exact Nat.eq_zero_of_not_pos (fun hp => hm ((F.via_pos v x).mp hp))

theorem paths_one_duplicate {x : V} (h : duplicates G u x=1) :
    ∃ mark ∈ F.dirset x, ∀ v : Fin 5, F.paths v x=(if v ∈ F.dirset x then 1 else 0)+(if v=mark then 1 else 0) := by
  obtain ⟨q,hq,h2,hbound⟩ := direction_at_one_duplicate G h
  let m := F.equiv.symm ⟨q,hq⟩
  have he : F.coord m = q := by simp [coord,m]
  have hm : F.paths m x=2 := by simpa [paths,he] using h2
  refine ⟨m,(F.via_pos m x).mp (by omega),?_⟩
  intro v
  have hh := F.via_pos v x
  by_cases hv : v=m
  · subst v; simp [hm,(F.via_pos m x).mp (by omega : 0 < F.paths m x)]
  · have hne : F.coord v ≠ q := fun h' => hv (F.coord_injective (h'.trans he.symm))
    have hh' : F.paths v x ≤ 1 := hbound _ (F.coord_mem v) hne
    simp only [hv,ite_false,Nat.add_zero]
    by_cases hmem : v ∈ F.dirset x
    · rw [if_pos hmem]; have hp := hh.mpr hmem; omega
    · rw [if_neg hmem]; exact Nat.eq_zero_of_not_pos (fun hp => hmem (hh.mp hp))

theorem dir_budget (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v, G.degree v≤5)
    (hm : G.edgeFinset.card=135) (hu : G.degree u=5) (hb : B G u=0) (v : Fin 5) :
    (∑ x ∈ outer G u,F.paths v x)+F.inc v=16 := by
  have hh := direction_paths_budget G hf hd hm hu (F.coord_mem v)
  have hzero (x : V) (hx : x ∈ nbr G (secondLayer G u) (F.coord v)) :
      (nbr G (firstLayer G u) x).card-1 = 0 := by
    have hh' := single_le_sum (f := fun z => (nbr G (firstLayer G u) z).card-1)
      (fun _ _ => Nat.zero_le _) ((H35.mem_nbr G).mp hx).1
    change _ ≤ B G u at hh'
    omega
  rw [sum_eq_zero hzero,Nat.add_zero] at hh
  exact hh

theorem incidence_le (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135)
    (v : Fin 5) : F.inc v + ((edgesIn G (outer G u)).filter
      (fun e => v ∈ F.dirset e.1 ∧ v ∈ F.dirset e.2)).card ≤ I G (F.coord v) := by
  let U := outer G u
  let f := fun x y => if F.coord v ∈ directions G u x ∧ F.coord v ∈ directions G u y then 1 else 0
  have hh := edgesIn_sum G U f (fun a b => by simp [f,and_comm])
  have hcross : cross G (seen G u (F.coord v)) (seen G u (F.coord v)) =
      ∑ x ∈ U,∑ y ∈ nbr G U x, f x y := by
    unfold cross seen
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases hx : F.coord v ∈ directions G u x
    · simp only [hx,ite_true,true_and,f]
      rw [← card_filter]
      congr 1
      ext y
      simp [H35.nbr,and_comm,and_left_comm,and_assoc,U]
    · simp [hx,f]
  rw [← hcross] at hh
  have ht := incidence_overlap_bound G hf hd hm (clean_opposite_135 G hf hd hm) (F.coord_mem v)
  simp only [f,← card_filter] at hh
  change incidence G u (F.coord v)+_ ≤ _
  simp only [dirset,mem_filter,mem_univ,true_and]
  dsimp only [U] at hh
  omega

theorem repeated_incidence_le (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135)
    (v : Fin 5) {x : V} (hx : x ∈ outer G u) (hr : 2≤F.paths v x) : I G (F.coord v)≤1 := by
  obtain ⟨_,hs⟩ := repeated_direction_square G (F.coord_mem v) hx hr
  have hn := (square_iff_B G hf hd hm _).mp ⟨_,_,hs⟩
  have hdv := regular_of_large G hf hd hm.ge (F.coord v) (endpoint_active G
    (show G.Adj u (F.coord v) by simpa [firstLayer] using F.coord_mem v).symm)
  have := root_budget_135 G hf hd hm hdv
  omega

end Frame
end
end H35Chart
