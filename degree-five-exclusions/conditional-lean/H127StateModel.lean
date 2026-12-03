import H127StateFacts
import H127PeakModel
open Finset SimpleGraph
namespace H127State
open H127 H127Edge H127Flex H127Number H127Circuit H127SAT H127Twin H127Fine H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {R : EdgeRoot G true} {p : Frame}
set_option maxHeartbeats 1600000 in
theorem state_at (allowed : Fin NFrames→Bool) (C : EdgeCase G true)
    (cover : ∀ i,Unsat (coverCNF i))
    (keep : ∀ (T : EdgeRoot G true) (k) (Y : EdgeName T),Matches Y (entry k) → allowed k=true)
    (bound : ∀ u v,G.Adj u v → score G u v ≤ score G (R.pt false) (R.pt true))
    (X : EdgeName R) (M : Matches X p) (head : Header p) : ∃ σ,Satisfies (cnf allowed p) σ := by
  obtain ⟨e,hn,max⟩ := X.number (X.population C M head)
  let m := matrix G e
  let a := arc p
  let g := assignment m
  have P := matrix_fits X C M e hn max
  have noRep (hf : p.free=true) : ∀ x∈live G,repeatsAt G x=0 := by
    apply R.square rfl
    intro h
    have h1 := (cross_pos G R.pt).mpr h
    have h2 := M.core.length_eq.trans (X.core_size false)
    have h0 : p.edges.length=0 := by simpa [Frame.free,M.reg_eq] using hf
    change p.edges.length=rootCross G (R.pt false) (R.pt true) at h2
    omega
  have bd (u v) : commonN m u v≤5 := by rw [named_common];exact (neighbor_bound _ _).trans (C.deg _)
  let rr := fun x => (sites p.shape).flatMap (repeats p.shape a x)
  have hr (x) : (rr x).countP (val g)=repeatsAt G (vertex G e x) := by
    rw [←repeat_eq e C]
    simp only [rr,g,a,m,countP_flat,count_reps _ _ (eval_edge P),repN]
  have lk (x : Ix p) : (((sites p.shape).map rr).toArray[x.val]?).getD []=rr x := by simp [sites]
  apply H127Circuit.model _ g
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · exact rows_sound P c h
  · simp only [extra,read_table_fn] at h
    obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp h
    let cs := if p.free then ([] : List Wire) else bestCross p a (fun x y j => atLeast j (commonBits p.shape a x y)) u v
    let ms := marks p a (nearBit p.shape a) (fun x y => atLeast 2 (commonBits p.shape a x y)) u v
    let opt (s : Stat) := H127Signature.ands [equalCount s.cross cs,equalCount s.marks ms,
      equalCount s.left ((((sites p.shape).map rr).toArray[u.val]?).getD []),
      equalCount s.right ((((sites p.shape).map rr).toArray[v.val]?).getD [])]
    change clauseTrue (Node.read g) ((a u v).neg :: (if p.free then [] else [(atLeast 1 cs).neg]) ++ (pool allowed p).map opt)
    by_cases ha : G.Adj (vertex G e u) (vertex G e v)
    · have cro : cs.countP (val g)=rootCross G (vertex G e u) (vertex G e v) := by
        dsimp only [cs];split
        next hf => have h := (cross_le_repeats C ha).trans_eq (noRep hf _ (v_mem G e u));simp;omega
        next => exact (cross_le P u v bd).trans (cross_transport e u v ha)
      by_cases el : p.free=true ∨ 0<rootCross G (vertex G e u) (vertex G e v)
      · let s : Stat := ⟨rootCross G (vertex G e u) (vertex G e v),rootMarked G (vertex G e u) (vertex G e v),
          repeatsAt G (vertex G e u),repeatsAt G (vertex G e v)⟩
        have mem : s∈pool allowed p := witness allowed C cover keep noRep ha el ((bound _ _ ha).trans_eq (X.score_eq M))
        refine (row_iff ..).mpr ⟨opt s,List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨s,mem,rfl⟩)),?_⟩
        have mk : ms.countP (val g)=rootMarked G (vertex G e u) (vertex G e v) := marks_eq e P u v
        simp only [opt,lk]
        simp [s,H127Signature.val_ands,hr,cro,mk]
      · have hf : p.free=false := Bool.eq_false_iff.mpr (fun h => el (.inl h))
        have cz : cs.countP (val g)=0 := by rw [cro];exact Nat.eq_zero_of_not_pos (fun h => el (.inr h))
        refine (row_iff ..).mpr ⟨(atLeast 1 cs).neg,by simp [hf],by simp [cz]⟩
    · refine (row_iff ..).mpr ⟨(a u v).neg,List.mem_cons_self,?_⟩
      simp [a,g,m,eval_edge P,matrix,ha]
end H127State
#print axioms H127State.state_at
