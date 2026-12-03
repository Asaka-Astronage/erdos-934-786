import H35SquareExtra
import H35I3Transport
namespace H35SquareGraph
open H35Sq H35Enum
def keeps (p : PermData) := p.1[0]!<2 && p.1[1]!<2
def fieldTest (p : PermData) :=
  !keeps p ||
  ((List.finRange 5).all (fun v => decide ((H35I3Map.dir p v).val<2)==decide (v.val<2)) &&
   families.all (fun d => let e := renameD p d
    families.contains e && pa d==pa e && (List.finRange 5).all (fun v => pathVec d v.val==pathVec e (H35I3Map.dir p v).val)))
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fields_mapped : H35Enum.cert.perms.all fieldTest=true := by decide +kernel
theorem family_unique : ∀ d∈families, ∀ e∈families, pa d=pa e →
    (∀ v : Fin 5,pathVec d v.val=pathVec e v.val) → d=e := by decide +kernel
theorem orders_perm : H35Sq.cert.orders.all (fun o => decide (o.Perm [0,1,2]))=true := by decide +kernel
theorem base_members : bases.all (fun b => decide (b.sp.Pairwise (·≤·)) &&
    (vertices b).all (fun t => families.contains (description b t)))=true := by decide +kernel

theorem field_laws {p : PermData} (hp : p∈H35Enum.cert.perms) (hk : keeps p=true) :
    (∀ v : Fin 5,(H35I3Map.dir p v).val<2 ↔ v.val<2) ∧
    (∀ d∈families,renameD p d∈families ∧ pa d=pa (renameD p d) ∧
      ∀ v : Fin 5,pathVec d v.val=pathVec (renameD p d) (H35I3Map.dir p v).val) := by
  have hh := Array.all_eq_true_iff_forall_mem.mp fields_mapped _ hp
  simp only [fieldTest,hk,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,
    List.contains_iff_mem,beq_iff_eq,decide_eq_decide] at hh
  refine ⟨fun v => by simpa using hh.1 v,fun d hd => ?_⟩
  obtain ⟨⟨a,b⟩,c⟩ := hh.2 d hd
  exact ⟨a,b,c⟩

theorem order_data {w : H35Sq.Rename} (hw : validRename w=true) :
    let p := H35Enum.cert.perms[w.1]!
    let o := H35Sq.cert.orders[w.2]!
    p∈H35Enum.cert.perms ∧ keeps p=true ∧ o.Perm [0,1,2] := by
  obtain ⟨⟨⟨hp,ho⟩,hk⟩,_⟩ := Bool.and_eq_true_iff.mp hw |>.imp_left Bool.and_eq_true_iff.mp |>.imp_left (And.imp_left Bool.and_eq_true_iff.mp)
  have hi := of_decide_eq_true hp; have hj := of_decide_eq_true ho
  exact ⟨by simp [getElem!_pos,hi],hk,of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp orders_perm _
    (show H35Sq.cert.orders[w.2]!∈H35Sq.cert.orders by simp [getElem!_pos,hj]))⟩
end H35SquareGraph
