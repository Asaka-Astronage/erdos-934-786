import H35I3Tables

namespace H35I3Map
open H35Chart H35Enum H35Recipe H35Label
theorem unpack (r : Fin 37) {p : PermData} (hp : p∈H35Enum.cert.perms) :
    let rep := H35Enum.cert.reps[r.val]!
    let d := mapShape p rep.cfg
    let ks := digits p rep.counts
    let f := back p
    let s := H35Recipe.i3 rep
    (∀ t<21, pop d ks t=(bin s (f t)).size) ∧
    (∀ v : Fin 5, 16-used d ks (dir p v).val=s.incidence[v.val]! ∧ ∀ t<21,vec d t (dir p v).val=listed s (f t) v) ∧
    (∀ q<10,outerMix s (f q) (f (10+q))=true) ∧
    (∀ e∈expected d,outerMix s (f e.1) (f e.2)=true) ∧
    (∀ z∈s.rules, ∀ n, z.count=some n → (∀ q<10,ruleWeight f z q (10+q)=0) ∧
      ((expected d).map (fun e => ruleWeight f z e.1 e.2)).sum=n) := by
  have hr : r.val<H35Enum.cert.reps.size := by rw [H35Enum.rep_count]; exact r.isLt
  have h := Array.all_eq_true_iff_forall_mem.mp (Array.all_eq_true_iff_forall_mem.mp tables_checked _
    (show H35Enum.cert.reps[r.val]! ∈ H35Enum.cert.reps by simp [getElem!_pos,hr])) _ hp
  simp only [table,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,List.mem_range,numbers,beq_iff_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,fun z hz n hn => by simpa [hn] using h.2 z hz⟩

set_option maxHeartbeats 1000000000 in
theorem tail_bins : ∀ r : Fin 37, (H35Recipe.i3 H35Enum.cert.reps[r.val]!).bins.all (fun b => b.tag<21)=true := by decide +kernel

end H35I3Map
