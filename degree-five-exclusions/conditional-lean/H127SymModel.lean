import H127SymEncoding
import H127D3Bridge
open Finset SimpleGraph
namespace H127Sym
open H127 H127Edge H127Number H127Circuit H127SAT H127Twin H127Fine H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {reg : Bool} {R : EdgeRoot G reg} {p : Frame}

lemma tint_turn (X : EdgeName R) (g : Motion) (hg : keeps reg g) (z : V) :
    tint (X.turn g hg) z=rename g (tint X z) := by
  cases ht : tint X z with
  | root s => exact ((X.turn g hg).tint_root ..).mpr ((X.tint_root ..).mp ht)
  | arm s i =>
    obtain ⟨hi,he⟩ := X.is_limb ht
    rw [he,←X.turn_limb g hg s ⟨i,hi⟩]
    exact (X.turn g hg).at_limb s (restrictMotion g hg s ⟨i,hi⟩)
  | rest c =>
    have ⟨hc,he⟩ := (tint_rest ..).mp ht
    exact (tint_rest ..).mpr ⟨hc,(X.turn_cell g hg z).trans (congrArg (ren g) he)⟩

theorem sym_number (C : EdgeCase G reg) (X : EdgeName R) (M : Matches X p) (head : Header p) :
    ∃ (Y : EdgeName R) (e : Ix p ≃ ↥(live G)),
      Matches Y p ∧ (∀ i,tint Y (vertex G e i)=label p i) ∧
      (∀ x y,label p x=label p y →
        ranked p (fun i j => matrix G e (Equiv.swap x y i) (Equiv.swap x y j))≤ranked p (matrix G e)) ∧
      ∀ t : Action p, ranked p (fun i j => matrix G e (t.move i) (t.move j))≤ranked p (matrix G e) := by
  classical
  obtain ⟨e0,hn,_⟩ := X.number (X.population C M head)
  let S := univ.filter fun e : Ix p ≃ ↥(live G) => ∃ Y : EdgeName R,Matches Y p ∧ ∀ i,tint Y (vertex G e i)=label p i
  obtain ⟨e,hs,high⟩ := exists_max_image S (fun e => ranked p (matrix G e)) ⟨e0,mem_filter.mpr ⟨mem_univ _,X,M,hn⟩⟩
  obtain ⟨Y,MY,align⟩ := (mem_filter.mp hs).2
  refine ⟨Y,e,MY,align,?_,?_⟩
  · intro x y hxy
    apply high ((Equiv.swap x y).trans e)
    refine mem_filter.mpr ⟨mem_univ _,Y,MY,fun i => ?_⟩
    change tint Y (vertex G e (Equiv.swap x y i))=label p i
    rw [align]
    by_cases hx : i=x
    · simp [hx,hxy]
    · by_cases hy : i=y
      · simp [hy,hxy]
      · simp [Equiv.swap_apply_def,hx,hy]
  · intro t
    apply high (t.move.trans e)
    have hg : keeps reg t.motion := MY.reg_eq ▸ t.tips
    let Z := Y.turn t.motion hg
    have MZ : Matches Z p := ⟨MY.reg_eq,by
      rw [show graphCore Z=(graphCore Y).map (ren t.motion) from Y.turn_core ..]
      exact t.core.trans (MY.core.map (ren t.motion)),by
      rw [show (graphFrame Z).special=(graphFrame Y).special.map (ren t.motion) from Y.turn_special ..]
      exact t.cells.trans (MY.special.map (ren t.motion))⟩
    refine mem_filter.mpr ⟨mem_univ _,Z,MZ,fun i => ?_⟩
    change tint Z (vertex G e (t.move i))=label p i
    rw [tint_turn,align,t.labels]

lemma sym_sound {m : Matrix p.shape} (P : Fits p m)
    (h : ∀ t : Action p,ranked p (fun i j => m (t.move i) (t.move j))≤ranked p m) :
    ∀ c∈symRows p,clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  simp only [symRows,read_table_fn] at hc
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hc
  refine (row_iff ..).mpr ⟨_,List.mem_singleton_self _,lexBit_true _ _ ?_⟩
  simpa [List.map_map,Function.comp_def,eval_edge P,ranked] using h t

theorem sym_at (C : EdgeCase G true) {T : EdgeRoot G true}
    (best : ∀ u v,G.Adj u v → (true=true ∨ G.degree u=4) → score G u v ≤ score G (T.pt false) (T.pt true))
    (X : EdgeName T) (M : Matches X p) (head : Header p) : ∃ σ,Satisfies (symCNF p) σ := by
  obtain ⟨Y,e,MY,hn,hmax,hsym⟩ := sym_number C X M head
  have P := matrix_fits Y C MY e hn hmax
  apply H127Circuit.model _ (assignment (matrix G e))
  intro c hc
  rcases List.mem_append.mp hc with hc|hc
  · rcases List.mem_append.mp hc with h|h
    · exact rows_sound P c h
    apply best_rows_sound P _ _ c h
    · intro x y; rw [named_common]; exact (neighbor_bound _ _).trans (C.deg _)
    · intro x y _ ha
      have had := (matrix_true G e x y).mp ha
      have hh := best _ _ had (.inl rfl)
      rw [Y.score_eq MY] at hh
      change 100*rootCross G (vertex G e x) (vertex G e y)+rootMarked G (vertex G e x) (vertex G e y) ≤ _ at hh
      have hlen : p.special.length≤52 := by
        rw [MY.special.length_eq,Y.marked_eq]; exact (marked_le G _ _).trans_eq C.size
      rw [cross_transport e x y had,marks_transport]
      exact ⟨by omega,fun _ => by omega⟩
  · exact sym_sound P hsym c hc

end H127Sym
#print axioms H127Sym.sym_at
