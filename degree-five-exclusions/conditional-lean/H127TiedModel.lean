import H127TiedRoot
import H127TiedEncoding
import H127D3Bridge
open Finset SimpleGraph
namespace H127Edge
open H127 H127Number H127Circuit H127SAT H127Twin H127Fine H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {R : EdgeRoot G true} {p : Frame}
lemma tied_limits (C : EdgeCase G true) (opt : Tied R) (X : EdgeName R) (M : Matches X p) :
    (∀ u, u∈live G → repeatsAt G u≤tiedCap p) ∧ (∀ u v,u≠v → (common G u v).card≤p.edges.length+1) := by
  have s := X.score_eq M
  have len : p.special.length≤52 := by
    rw [M.special.length_eq,X.marked_eq]; exact (marked_le G _ _).trans_eq C.size
  have bnd (u v : V) (ha : G.Adj u v) : rootCross G u v≤p.edges.length := by
    have h := (opt.maxScore u v ha).trans_eq s
    unfold score at h; omega
  obtain ⟨one,two⟩ := local_square_caps C.deg bnd
  refine ⟨fun u hu => ?_,two⟩
  unfold tiedCap
  split
  next hh =>
    obtain ⟨hc,hm,hs⟩ := hh
    by_contra! hn
    obtain ⟨v,ha,hscore,hrep⟩ := repeated_edge C (fun x y h => hc ▸ bnd x y h) hn
    have hv := opt.maxScore u v ha
    have eq : score G u v=score G (R.pt false) (R.pt true) := by omega
    have ht := opt.maxRepeat u v ha eq
    rw [M.excess_eq X false,M.excess_eq X true] at hs
    omega
  next =>
    have hb := (budgets130 G C.far C.deg C.edges C.size hu).2.2
    have h := one u
    omega

lemma tied_sound (C : EdgeCase G true) (opt : Tied R) (X : EdgeName R) (M : Matches X p)
    (e : Ix p ≃ ↥(live G)) (P : Fits p (matrix G e)) :
    ∀ c∈tiedRows p,clauseTrue (Node.read (assignment (matrix G e))) c := by
  let m := matrix G e
  let g := assignment m
  let a := arc p
  let rr := fun x => (sites p.shape).flatMap (repeats p.shape a x)
  have hr (x) : (rr x).countP (val g)=repN m x := by
    change ((sites p.shape).flatMap (repeats p.shape (arc p) x)).countP (val (assignment (matrix G e)))=repN (matrix G e) x
    simp only [countP_flat,count_reps _ _ (eval_edge P),repN]
  have hrepr (x) : repN m x≤repeatsAt G (vertex G e x) := named_rep G e x
  have bd (u v) : commonN m u v≤5 := by rw [named_common]; exact (neighbor_bound _ _).trans (C.deg _)
  obtain ⟨rb,cb⟩ := tied_limits C opt X M
  have hlookup (x : Ix p) : (((sites p.shape).map rr).toArray[x.val]?).getD []=rr x := by simp [sites]
  intro c hc
  simp only [tiedRows,read_table_fn,List.mem_append] at hc
  rcases hc with (h|h)|h
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    apply upper_sound
    change ((((sites p.shape).map rr).toArray[x.val]?).getD []).countP (val g)≤_
    rw [hlookup,hr]; exact (hrepr x).trans (rb _ (v_mem G e x))
  · obtain ⟨⟨u,v⟩,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hp
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hn := (of_decide_eq_true (List.mem_filter.mp hy).2 : x<y).ne
    apply upper_sound
    have hv := cb _ _ (fun h => hn (v_inj G e h))
    rw [←named_common G e] at hv
    simpa [commonBits,List.countP_map,Function.comp_def,val_conj,eval_edge P,commonN] using hv
  · split at h
    next hc =>
      obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp h
      let cs := bestCross p a (fun x y j => atLeast j (commonBits p.shape a x y)) u v
      let ms := bestMarks p a (nearBit p.shape a) (fun x y => atLeast 2 (commonBits p.shape a x y)) u v
      change clauseTrue (Node.read g) ([(a u v).neg,(atLeast 1 cs).neg,(atLeast p.special.length ms).neg] ++
        upper _ (((((sites p.shape).map rr).toArray[u.val]?).getD []) ++ ((((sites p.shape).map rr).toArray[v.val]?).getD [])))
      rw [hlookup,hlookup]
      simp only [upper,row_iff,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,
        exists_eq_or_imp,exists_eq_left,val_neg,val_atLeast,Bool.not_eq_true',decide_eq_false_iff_not,List.countP_append,hr]
      have hav : val g (a u v)=m u v := eval_edge P u v
      by_cases ha : m u v=true
      · have hgraph := (matrix_true G e u v).mp ha
        have hc' : cs.countP (val g)=rootCross G (vertex G e u) (vertex G e v) :=
          (cross_le P u v bd).trans (cross_transport e u v hgraph)
        have mk := (marks_le P u v).trans_eq (marks_transport e u v)
        change ms.countP (val g)≤_ at mk
        have best := opt.maxScore _ _ hgraph
        have hs := X.score_eq M
        have us := hrepr u
        have vs := hrepr v
        by_cases hk : 1≤cs.countP (val g) ∧ (p.special.length ≤ ms.countP (val g))
        · have eq : score G (vertex G e u) (vertex G e v)=score G (R.pt false) (R.pt true) := by
            rw [hs] at best ⊢
            unfold score at best ⊢; omega
          have tie := opt.maxRepeat _ _ hgraph eq
          rw [←M.excess_eq X false,←M.excess_eq X true] at tie
          omega
        · omega
      · simp [hav,Bool.eq_false_iff.mpr ha]
    next => contradiction
end H127Edge
#print axioms H127Edge.tied_sound
