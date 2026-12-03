import H127CompactEncoding
import H127SquareLocalModel
import H127StateFacts
import H127PeakRoot
open Finset SimpleGraph
namespace H127Compact
open H127 H127Edge H127Number H127Flex H127SAT H127Circuit H127Twin H127Fine H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {p : Frame}
lemma in_max {n : Nat} {xs : List Nat} (h : n∈xs) : n≤xs.foldr max 0 := by
  induction xs with
  | nil => contradiction
  | cons a as ih => rcases List.mem_cons.mp h with rfl|h; exact le_max_left ..; exact (ih h).trans (le_max_right ..)

lemma repetition (C : EdgeCase G true) (f : Fin NFrames→Bool) (cover : ∀ k, Unsat (coverCNF k))
    (keep : ∀ (T : EdgeRoot G true) (k) (Y : EdgeName T), Matches Y (entry k) → f k=true)
    (opt : ∀ u v,G.Adj u v → score G u v≤100*p.edges.length+p.special.length) (u : V) :
    repeatsAt G u≤bound f p := by
  by_cases pos : 0<repeatsAt G u
  · obtain ⟨v,hv,hc⟩ := incident_square pos
    have uv := (mem_A G).mp hv
    let q := fun s : Bool => if s then v else u
    let T := regRoot C uv (fun hn => (hn ((cross_pos G q).mp hc)).elim)
    obtain ⟨k,Y,M⟩ := T.choose_frame C cover
    have hs := opt u v uv
    change score G (T.pt false) (T.pt true)≤_ at hs
    rw [Y.score_eq M] at hs
    have he := M.core.length_eq.trans (Y.core_size false)
    change (entry k).edges.length=rootCross G u v at he
    have ne : (entry k).edges.isEmpty=false := by
      apply Bool.eq_false_iff.mpr; intro hh; rw [List.isEmpty_iff.mp hh] at he; simp at he;omega
    change repeatsAt G (T.pt false)≤_
    rw [←M.excess_eq Y false]
    exact in_max (xs:=candidates f p) (List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_finRange _,by simp [keep T k Y M,M.reg_eq,ne,hs]⟩,rfl⟩)
  · omega

lemma core_sound {m : Matrix p.shape} (P : Fits p m) : ∀ c∈core p,clauseTrue (Node.read (assignment m)) c := by
  intro c hc;apply rows_sound P
  simp only [core,H127Edge.rows,read_table_fn,List.mem_append] at *
  tauto

set_option maxHeartbeats 1600000 in
theorem sound_rows (f : Fin NFrames→Bool) (C : EdgeCase G true) (cover : ∀ k, Unsat (coverCNF k))
    (keep : ∀ (T : EdgeRoot G true) (k) (Y : EdgeName T), Matches Y (entry k) → f k=true)
    (e : Ix p ≃ ↥(live G)) (P : Fits p (matrix G e))
    (opt : ∀ u v,G.Adj u v → score G u v≤100*p.edges.length+p.special.length) (marks : p.special.length≤52) :
    ∀ c∈core p ++ short f p,clauseTrue (Node.read (assignment (matrix G e))) c := by
  let m := matrix G e
  let g := assignment m
  have cro (u v) (huv : G.Adj u v) : rootCross G u v≤p.edges.length := by
    have h := opt u v huv; unfold score at h; omega
  have bd (x y : Ix p) : commonN m x y≤5 := by rw [named_common];exact (neighbor_bound _ _).trans (C.deg _)
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · exact core_sound P c h
  simp only [short,read_table_fn,List.mem_append] at h
  rcases h with ((h|h)|h)|h
  · obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    apply upper_sound
    have cap := repetition C f cover keep opt (vertex G e u)
    rw [←H127State.repeat_eq e C] at cap
    simpa only [g,m,countP_flat,count_reps _ _ (eval_edge P),repN] using cap
  · split at h
    next cap =>
      obtain ⟨⟨u,v⟩,hm,rfl⟩ := List.mem_map.mp h
      obtain ⟨x,_,hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have xy : x<y := of_decide_eq_true (List.mem_filter.mp hy).2
      apply upper_sound
      rw [H127Signature.val_common_total e P]
      exact (local_square_caps C.deg (fun x y h => (cro x y h).trans cap)).2 _ _ (fun h => xy.ne (v_inj G e h))
    next => contradiction
  · exact H127Signature.local_sound e P.compatible opt c h
  · obtain ⟨⟨u,v⟩,_,hc⟩ := List.mem_flatMap.mp h
    have hA : val g (arc p u v)=m u v := eval_edge P u v
    rcases List.mem_cons.mp hc with rfl|hc
    · apply (row_iff ..).mpr
      by_cases active : m u v=true
      · refine ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _),?_⟩
        have uv := (matrix_true G e ..).mp active
        simp only [val_neg,val_atLeast,Bool.not_eq_true',decide_eq_false_iff_not]
        rw [cross_le P u v bd,cross_transport e u v uv]
        have := cro _ _ uv; omega
      · exact ⟨_,List.mem_cons_self,by
          change val g (arc p u v).neg=true
          simpa only [val_neg,Bool.not_eq_true',hA] using Bool.eq_false_iff.mpr active⟩
    · obtain rfl := List.mem_singleton.mp hc
      apply (row_iff ..).mpr
      by_cases active : m u v=true
      · have uv := (matrix_true G e ..).mp active
        by_cases hc : rootCross G (vertex G e u) (vertex G e v)<p.edges.length
        · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
          simp only [val_neg,val_atLeast,Bool.not_eq_true',decide_eq_false_iff_not]
          rw [cross_le P u v bd,cross_transport e u v uv];omega
        · refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)),?_⟩
          simp only [val_neg,val_atLeast,Bool.not_eq_true',decide_eq_false_iff_not]
          rw [H127Signature.mark_total e P];have eq := opt _ _ uv;unfold score at eq;omega
      · exact ⟨_,List.mem_cons_self,by
          change val g (arc p u v).neg=true
          simpa only [val_neg,Bool.not_eq_true',hA] using Bool.eq_false_iff.mpr active⟩

theorem compact_at (f : Fin NFrames→Bool) (C : EdgeCase G true) (cover : ∀ k, Unsat (coverCNF k))
    (keep : ∀ (T : EdgeRoot G true) (k) (Y : EdgeName T), Matches Y (entry k) → f k=true)
    {R : EdgeRoot G true} (best : ∀ u v,G.Adj u v → score G u v≤ score G (R.pt false) (R.pt true))
    (X : EdgeName R) (M : Matches X p) (head : Header p) : ∃ σ,Satisfies (cnf f p) σ := by
  obtain ⟨e,hn,max⟩ := X.number (X.population C M head)
  have P := matrix_fits X C M e hn max
  have opt (u v) (huv : G.Adj u v) := (best u v huv).trans_eq (X.score_eq M)
  have marks : p.special.length≤52 := by rw [M.special.length_eq,X.marked_eq];exact (marked_le G _ _).trans_eq C.size
  exact H127Circuit.model _ _ (sound_rows f C cover keep e P opt marks)

end H127Compact
#print axioms H127Compact.compact_at
