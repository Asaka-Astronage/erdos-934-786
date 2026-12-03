import H127RingFacts
import H127SquareLocalModel
open Finset SimpleGraph
namespace H127Ring
open H127 H127Edge H127Number H127Flex H127Signature H127FreeMap H127SAT H127Circuit H127Fine H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {p : Frame} (e : Ix p ≃ ↥(live G)) (P : Fits p (matrix G e))
include P in
set_option maxHeartbeats 900000 in
lemma valid (C : EdgeCase G true) (f : Fin NFrames→Bool) (cover : ∀ k,Unsat (coverCNF k))
    (keep : ∀ (T : EdgeRoot G true) (k) (Y : EdgeName T), Matches Y (entry k) → f k=true)
    (cap : ∀ a b,G.Adj a b → score G a b≤100*p.edges.length+p.special.length) (u v l r : Ix p) :
    clauseTrue (Node.read (assignment (matrix G e)))
      (row p (H127Ring.pool f (100*p.edges.length+p.special.length)).eraseDups (u,v,l,r)) := by
  let g := assignment (matrix G e)
  simp only [row];split
  next hh =>
    let on := [arc p u v,arc p u l,arc p v r,arc p l r]
    by_cases live : ∀ b∈on,val g b=true
    · have ha (a b : Ix p) (h : arc p a b∈on) : G.Adj (vertex G e a) (vertex G e b) :=
        (matrix_true ..).mp ((eval_edge P a b) ▸ live _ h)
      have uv := ha u v (by simp [on])
      let q := fun s : Bool => if s then vertex G e v else vertex G e u
      have hl : vertex G e l∈sideSet G q false := mem_erase.mpr ⟨fun h => hh.2.2.1 (v_inj G e h),(mem_A G).mpr (ha u l (by simp [on]))⟩
      have hr : vertex G e r∈sideSet G q true := mem_erase.mpr ⟨fun h => hh.2.2.2 (v_inj G e h),(mem_A G).mpr (ha v r (by simp [on]))⟩
      have sq : hasCross G q := ⟨_,hl,_,hr,ha l r (by simp [on])⟩
      let T := regRoot C uv (fun h => (h sq).elim)
      obtain ⟨k,Y,M⟩ := T.choose_frame C cover
      have len := M.core.length_eq.trans (Y.core_size false)
      change (entry k).edges.length=rootCross G (q false) (q true) at len
      have nn : (entry k).edges.isEmpty=false := by
        apply Bool.eq_false_iff.mpr;intro he;rw [List.isEmpty_iff.mp he] at len
        have := (cross_pos G q).mpr sq;simp at len;omega
      have cs := cap _ _ uv
      change score G (T.pt false) (T.pt true)≤_ at cs; rw [Y.score_eq M] at cs
      obtain ⟨a,na,ea⟩ := arm_name e Y false (arms p u v) ((List.nodup_finRange _).filter _) (by
        intro x hx; obtain ⟨hn,ht⟩ := nbr_arm e P hx
        exact mem_erase.mpr ⟨fun h => hn (v_inj G e h),(mem_A G).mpr ht⟩)
      obtain ⟨b,nb,eb⟩ := arm_name e Y true (arms p v u) ((List.nodup_finRange _).filter _) (by
        intro x hx; obtain ⟨hn,ht⟩ := nbr_arm e P hx
        exact mem_erase.mpr ⟨fun h => hn (v_inj G e h),(mem_A G).mpr ht⟩)
      have la := injection_mem na (fun _ _ => List.mem_finRange _)
      have lb := injection_mem nb (fun _ _ => List.mem_finRange _)
      rw [List.length_map,hh.1] at la;rw [List.length_map,hh.2.1] at lb
      apply (row_iff ..).mpr
      refine ⟨_,by apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;exact List.mem_singleton_self _,accept_true _ _ _ ?_⟩
      rw [observed e P Y M u v rfl rfl _ _ a b ea eb,List.mem_eraseDups]
      exact List.mem_flatMap.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_finRange _,by simp [M.reg_eq,nn,keep T k Y M,cs]⟩,
        List.mem_flatMap.mpr ⟨_,la,List.mem_map.mpr ⟨_,lb,rfl⟩⟩⟩
    · push Not at live;obtain ⟨b,hb,hf⟩ := live
      have neg : b.neg∈on.map Lit.neg := List.mem_map.mpr ⟨b,hb,rfl⟩
      exact (row_iff ..).mpr ⟨b.neg,List.mem_append_left _ neg,by simpa [g] using hf⟩
  next => exact (row_iff ..).mpr ⟨_,List.mem_singleton_self _,rfl⟩

theorem ring_at (f : Fin NFrames→Bool) (C : EdgeCase G true) (cover : ∀ k,Unsat (coverCNF k))
    (keep : ∀ (T : EdgeRoot G true) (k) (Y : EdgeName T), Matches Y (entry k) → f k=true)
    {R : EdgeRoot G true} (best : ∀ u v,G.Adj u v → score G u v ≤ score G (R.pt false) (R.pt true))
    (X : EdgeName R) (M : Matches X p) (head : Header p) : ∃ σ,Satisfies (cnf f p) σ := by
  obtain ⟨e,hn,max⟩ := X.number (X.population C M head)
  have P := matrix_fits X C M e hn max
  have opt (u v) (huv : G.Adj u v) := (best u v huv).trans_eq (X.score_eq M)
  apply H127Circuit.model _ (assignment (matrix G e));intro c hc
  rcases List.mem_append.mp hc with h|h
  · rcases List.mem_append.mp h with h|h
    · exact rows_sound P c h
    · exact local_sound e P.compatible opt c h
  · obtain ⟨⟨u,v,l,r⟩,_,rfl⟩ := List.mem_map.mp h
    exact valid e P C f cover keep opt u v l r
end H127Ring
#print axioms H127Ring.ring_at
