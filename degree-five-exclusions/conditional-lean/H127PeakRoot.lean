import H127BestStats
open Finset SimpleGraph
open scoped BigOperators
open private H35c.mem_nbr H35c.adj_active from H35_131c
namespace H127
open H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma incident_square {u : V} (h : 0<repeatsAt G u) : ∃ v∈A G u, 0<rootCross G u v := by
  rw [←repeatSum] at h
  obtain ⟨w,hw,hm⟩ := sum_pos_iff.mp h
  have htwo : ¬(common G u w).card≤1 := by omega
  rw [card_le_one] at htwo
  push_neg at htwo
  obtain ⟨v,hv,a,ha,hne⟩ := htwo
  obtain ⟨hv,hvw⟩ := (H35c.mem_nbr G).mp hv
  obtain ⟨ha,haw⟩ := (H35c.mem_nbr G).mp ha
  refine ⟨v,hv,(cross_pos G (fun s => if s then v else u)).mpr ?_⟩
  exact ⟨a,mem_erase.mpr ⟨hne.symm,ha⟩,w,mem_erase.mpr ⟨(mem_B G).mp hw |>.1.symm,(mem_A G).mpr hvw.symm⟩,haw.symm⟩

structure Peak (R : EdgeRoot G true) : Prop where
  repMax : ∀ x∈live G, repeatsAt G x≤repeatsAt G (R.pt false)
  inner : ∀ x∈live G,repeatsAt G x=repeatsAt G (R.pt false) →
    arcs G (B G x) (B G x)≤arcs G (B G (R.pt false)) (B G (R.pt false))
  neighbor : ∀ v∈A G (R.pt false),score G (R.pt false) v ≤ score G (R.pt false) (R.pt true)

theorem peak_edge (C : EdgeCase G true) : ∃ R : EdgeRoot G true, Peak R := by
  classical
  have hs : (live G).Nonempty := card_pos.mp (by rw [C.size]; decide)
  obtain ⟨y,hy,highest⟩ := exists_max_image (live G) (repeatsAt G) hs
  let S := (live G).filter fun x => repeatsAt G x=repeatsAt G y
  obtain ⟨u,hu,insideMax⟩ := exists_max_image S (fun x => arcs G (B G x) (B G x)) ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
  have ⟨hu,he⟩ := mem_filter.mp hu
  have du := budgets130 G C.far C.deg C.edges C.size hu
  obtain ⟨v,hv,best⟩ := exists_max_image (A G u) (score G u)
    (card_pos.mp (by change 0<G.degree u; rw [du.1]; decide))
  have ha := (mem_A G).mp hv
  have dv := budgets130 G C.far C.deg C.edges C.size (H35c.adj_active G ha.symm)
  let q := fun s : Bool => if s then v else u
  have rh (x : V) (hx : x∈live G) : repeatsAt G x≤repeatsAt G u := he ▸ highest x hx
  have sq : ¬hasCross G q → ∀ x∈live G,repeatsAt G x=0 := by
    intro hn x hx
    have hn0 : rootCross G u v=0 := Nat.eq_zero_of_not_pos (mt (cross_pos G q).mp hn)
    by_cases hh : 0<repeatsAt G u
    · obtain ⟨w,hw,hp⟩ := incident_square hh
      have hbig := best w hw
      have hcap := marked_le G u v
      have hsize : (live G).card=52 := C.size
      unfold score at hbig; omega
    · have := rh x hx; omega
  let R : EdgeRoot G true := ⟨q,ha,by intro s; cases s <;> simp [q,du.1,dv.1],
    by intro s; cases s; exact du.2.1; exact dv.2.1,
    fun x hx _ => (budgets130 G C.far C.deg C.edges C.size hx).1,fun _ => sq⟩
  exact ⟨R,rh,fun x hx h => insideMax x (mem_filter.mpr ⟨hx,h.trans he⟩),best⟩

end H127
#print axioms H127.peak_edge
