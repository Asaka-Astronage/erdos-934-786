import H127DiameterEncoding
import H127Diameter
import H127BestBridge
open Finset SimpleGraph
open private H35c.near H35c.outer H35c.mem_nbr from H35_131c
namespace H127Edge
open H127 H127Number H127Circuit H127SAT H127Fine H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
lemma named_diameter (C : EdgeCase G true) {s : Shape} (e : Id s ≃ ↥(live G)) {x y : Id s} (hne : x≠y) :
    isNear (matrix G e) x y=true ∨ ∃ z, z≠x ∧ z≠y ∧ matrix G e x z=true ∧ isNear (matrix G e) y z=true := by
  by_cases h : isNear (matrix G e) x y=true
  · exact .inl h
  right
  have bad := mt (named_near G e x y).mpr h
  let u := vertex G e y
  let v := vertex G e x
  have neq : u≠v := fun he => hne ((v_inj G e) he.symm)
  have ho : v∈U G u := by
    refine mem_filter.mpr ⟨v_mem G e x,le_of_not_gt (fun h => ?_)⟩
    rcases H35c.near G h with hh|ha|⟨z,huz,hzv⟩
    · exact neq hh
    · exact bad (.inl ha.symm)
    · exact bad (.inr ⟨z,(H35c.mem_nbr G).mpr ⟨(mem_A G).mpr hzv.symm,huz⟩⟩)
  have hp := positive_parent C (v_mem G e y) ho
  obtain ⟨w,hw⟩ := Finset.card_pos.mp hp
  obtain ⟨hb,ha⟩ := (H35c.mem_nbr G).mp hw
  obtain ⟨z,he⟩ := names G e (second_live G u hb)
  refine ⟨z,fun hz => ha.ne (by rw [←he,hz]),fun hz => (mem_B G).mp hb |>.1 (by rw [←he,hz]),?_,?_⟩
  · exact (matrix_true ..).mpr (he ▸ ha)
  · exact (named_near G e y z).mpr (.inr (he ▸ (mem_B G).mp hb |>.2.2))

lemma diameter_sound {p : Frame} {m : Matrix p.shape} (P : Fits p m)
    (D : ∀ x y,x≠y → isNear m x y=true ∨ ∃ z,z≠x ∧ z≠y ∧ m x z=true ∧ isNear m y z=true) :
    ∀ c∈diameterRows p,clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  simp only [diameterRows,read_table_fn] at hc
  obtain ⟨x,_,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
  have hne := (bne_iff_ne.mp (List.mem_filter.mp hy).2).symm
  rw [row_iff]
  rcases D x y hne with h|⟨z,zx,zy,h1,h2⟩
  · exact ⟨_,List.mem_cons_self,by simpa [eval_near P] using h⟩
  · refine ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,List.mem_filter.mpr
      ⟨List.mem_finRange _,by simp [zx,zy]⟩,rfl⟩),?_⟩
    simp [eval_edge P,eval_near P,h1,h2]
end H127Edge
#print axioms H127Edge.named_diameter
