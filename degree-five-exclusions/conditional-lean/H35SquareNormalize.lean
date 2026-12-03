import H35SquarePerm
import H35SquareRootStats
namespace H35SquareGraph.Root
open H35Chart H35Enum H35Sq H35Label Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (R : Root G u)

def renamed (p : PermData) (hp : p∈H35Enum.cert.perms) (hk : keeps p=true) : Root G u where
  toFrame := H35FreeGraph.reframe R.toFrame (H35I3Map.equiv p hp).symm
  opp := R.opp
  square := by
    let e := H35I3Map.equiv p hp
    have h (v : Fin 5) (hv : v.val<2) : (e.symm v).val<2 := by
      apply ((field_laws hp hk).1 (e.symm v)).mp
      change (e (e.symm v)).val<2; simpa using hv
    change H35.SquareAt G u R.opp {R.coord (e.symm 0),R.coord (e.symm 1)}
    refine ⟨R.square.1,card_pair (fun he => (by decide : (0:Fin 5)≠1) (e.symm.injective (R.toFrame.coord_injective he))),?_⟩
    intro x hx
    rcases mem_insert.mp hx with hh|hh
    · exact hh ▸ R.corners _ (h 0 (by decide))
    · exact mem_singleton.mp hh ▸ R.corners _ (h 1 (by decide))

theorem desc_mem (H : Hyp G u) {x : V} (hx : x∈H35.outer G u) : R.desc x∈families := by
  have laws := List.all_eq_true.mp base_members _ (R.base_mem H)
  have h := List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp laws).2 _ (R.tag_info H hx).1)
  rwa [(R.tag_info H hx).2.1] at h

theorem renamed_desc (H : Hyp G u) (p : PermData) (hp : p∈H35Enum.cert.perms) (hk : keeps p=true)
    {x : V} (hx : x∈H35.outer G u) : (R.renamed p hp hk).desc x=renameD p (R.desc x) := by
  let S := R.renamed p hp hk
  let e := H35I3Map.equiv p hp
  obtain ⟨hmem,ha,hvec⟩ := (field_laws hp hk).2 _ (R.desc_mem H hx)
  apply family_unique _ (S.desc_mem H hx) _ hmem
  · exact ((S.desc_info H hx).1.trans (R.desc_info H hx).1.symm).trans ha
  · intro v
    calc
      _ = S.paths v x := ((S.desc_info H hx).2.2.2 v).symm
      _ = R.paths (e.symm v) x := rfl
      _ = pathVec (R.desc x) (e.symm v).val := (R.desc_info H hx).2.2.2 _
      _ = _ := by
        have hh := hvec (e.symm v)
        change _=pathVec (renameD p (R.desc x)) (e (e.symm v)).val at hh
        simpa only [e.apply_symm_apply] using hh

theorem permute_three {o xs : List Nat} (hp : o.Perm [0,1,2]) (hl : xs.length=3) (f : Nat → Nat) :
    (o.map (fun i => f xs[i]!)).Perm (xs.map f) := by
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hl
  simpa using hp.map (fun i => f ([a,b,c][i]!))

private theorem shape_eq {a b : H35Sq.Shape} (h1 : a.sp=b.sp) (h2 : a.ab=b.ab) (h3 : a.es=b.es) : a=b := by
  cases a; cases b; simp_all

include R in
set_option maxRecDepth 10000 in
theorem normalized_root (H : Hyp G u) : ∃ S : Root G u, normalized S.base=true := by
  obtain ⟨w,hw,hbase,hn⟩ := normalize_exists (R.base_mem H)
  obtain ⟨hp,hk,ho⟩ := order_data hw
  let p := H35Enum.cert.perms[w.1]!
  let o := H35Sq.cert.orders[w.2]!
  let S := R.renamed p hp hk
  let m := mapped p o R.base
  have hX : S.X=R.X := rfl
  have hA : S.abnormal=R.abnormal := rfl
  have hsp : S.base.sp=m.sp := by
    have hc : S.specialList.Perm R.specialList := S.special_perm.trans (hX ▸ R.special_perm.symm)
    have hd : (S.specialList.map S.desc).Perm (R.specialList.map (fun x => renameD p (R.desc x))) := by
      rw [List.map_congr_left (g:=fun x => renameD p (R.desc x)) (fun x hx =>
        R.renamed_desc H p hp hk (S.x_outer ((S.mem_specialList x).mp hx)))]
      exact hc.map _
    have hl : R.base.sp.length=3 := by simpa [base] using R.three_specials H
    have hm := permute_three ho hl (renameD p)
    change m.sp.Perm (R.base.sp.map (renameD p)) at hm
    have he : R.base.sp.map (renameD p)=R.specialList.map (fun x => renameD p (R.desc x)) := by simp [base,Function.comp_def]
    rw [he] at hm
    have hh := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp base_members m hbase)).1
    exact (hd.trans hm.symm).eq_of_pairwise' (H35FreeGraph.byCode_sorted ..) hh
  have hab : S.abCode=renameD p R.abCode := by
    by_cases h : R.abnormal.Nonempty
    · have hm : h.choose∈S.abnormal := by rw [hA]; exact h.choose_spec
      rw [R.ab_desc H h.choose_spec,S.ab_desc H hm]
      exact R.renamed_desc H p hp hk (R.ab_outer h.choose_spec)
    · have hs : ¬S.abnormal.Nonempty := hA.symm ▸ h
      simp [abCode,h,hs,renameD]
  have he : S.base=m := shape_eq hsp hab rfl
  exact ⟨S,he.symm ▸ hn⟩

end
end H35SquareGraph.Root
#print axioms H35SquareGraph.Root.normalized_root
