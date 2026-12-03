import H127Signature
import H127SigEncoding
open Finset SimpleGraph
namespace H127Signature
open H127 H127Edge H127Flex H127Number H127Circuit H127SAT H127Fine H127Twin H35Gadgets
variable {p : Frame} {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable (e : Ix p ≃ ↥(live G)) (P : Fits p (matrix G e))
@[simp] lemma val_ands (g) (xs : List Wire) : val g (ands xs)=xs.all (val g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change val g (conj x (ands xs))=(_ && _)
    rw [val_conj,ih]
include P
lemma val_common_total (u z : Ix p) :
    (commonBits p.shape (arc p) u z).countP (val (assignment (matrix G e)))=(common G (vertex G e u) (vertex G e z)).card := by
  rw [←named_common G e]
  simp only [commonBits,List.countP_map,Function.comp_def,val_conj,eval_edge P,commonN]
lemma mark_value (u v z : Ix p) : val (assignment (matrix G e)) (markFlag p (arc p) u v z)=true ↔
    marked (G:=G) (vertex G e u) (vertex G e v) (vertex G e z) := by
  simp only [markFlag,bodyFlag,val_conj,Bool.and_eq_true,val_atLeast,List.countP_append,val_common_total e P,
    decide_eq_true_eq,marked]
  split
  next h => rcases h with rfl|rfl <;> simp
  next h =>
    have h0 : vertex G e z≠vertex G e u := fun ht => h (.inl (v_inj G e ht))
    have h1 : vertex G e z≠vertex G e v := fun ht => h (.inr (v_inj G e ht))
    simp [h0,h1,eval_edge P,matrix,and_assoc]
lemma tag_value (u v l r z : Ix p) (t : Tag) :
    val (assignment (matrix G e)) (tagFlag p (arc p) u v l r z t)=true ↔
    marked (G:=G) (vertex G e u) (vertex G e v) (vertex G e z) ∧
      graphTag (G:=G) (vertex G e u) (vertex G e v) (vertex G e l) (vertex G e r) (vertex G e z)=t := by
  rcases t with ⟨aa,bb,ll,rr⟩
  cases ll <;> cases rr <;>
    simp [tagFlag,mark_value e P,val_common_total e P,eval_edge P,matrix,graphTag]

lemma mark_total (u v : Ix p) :
    ((sites p.shape).map (markFlag p (arc p) u v)).countP (val (assignment (matrix G e)))=
      rootMarked G (vertex G e u) (vertex G e v) := by
  rw [List.countP_map]
  exact named_count G e _ _ (filter_subset _ _) (fun z => by simp [Function.comp_def,mark_value e P,rootMarked,marked,v_mem])
lemma tag_total (u v l r : Ix p) (t : Tag) :
    ((sites p.shape).map (fun z => tagFlag p (arc p) u v l r z t)).countP (val (assignment (matrix G e)))=
      multiplicity (G:=G) (vertex G e u) (vertex G e v) (vertex G e l) (vertex G e r) t := by
  rw [List.countP_map]
  exact named_count G e _ _ (filter_subset _ _) (fun z => by simp [Function.comp_def,tag_value e P,multiplicity,v_mem])

lemma sig_sound (C : EdgeCase G true) (f : Fin NFrames→Bool)
    (cover : ∀ i,Unsat (coverCNF i))
    (keep : ∀ (T : EdgeRoot G true) (k) (Y : EdgeName T),Matches Y (entry k) → f k=true)
    (bound : ∀ u v,G.Adj u v → score G u v≤100*p.edges.length+p.special.length) :
    ∀ c∈sigRows f p,clauseTrue (Node.read (assignment (matrix G e))) c := by
  intro c hc
  obtain ⟨⟨u,v,l,r⟩,_,rfl⟩ := List.mem_map.mp hc
  simp only [checkRow,read_table_fn]
  split
  next => exact (row_iff ..).mpr ⟨_,List.mem_singleton_self _,rfl⟩
  next hne =>
    let g := assignment (matrix G e)
    let base := [arc p u v,arc p u l,arc p v r,arc p l r]
    by_cases hh : ∀ b∈base,val g b=true
    · have ha (a b : Ix p) (h : arc p a b∈base) : G.Adj (vertex G e a) (vertex G e b) :=
        (matrix_true ..).mp ((eval_edge P a b) ▸ hh _ h)
      have uv := ha u v (by simp [base])
      obtain ⟨k,w,hf,hw,hlen,hc,ht⟩ := square_words C f cover keep uv
        (ha u l (by simp [base])) (ha v r (by simp [base])) (ha l r (by simp [base]))
        (fun h => hne (.inl (v_inj G e h))) (fun h => hne (.inr (v_inj G e h)))
      have hsp : w.length=(entry k).special.length := by
        obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hw
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
        exact List.length_map ..
      have hp : w∈(pool f p).eraseDups := by
        rw [List.mem_eraseDups]
        refine List.mem_flatMap.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨hf,?_⟩⟩,hw⟩
        apply decide_eq_true; rw [hc,←hsp,hlen]; exact bound _ _ uv
      apply (row_iff ..).mpr
      refine ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨w,hp,rfl⟩),?_⟩
      simp only [val_ands,List.all_eq_true,List.mem_cons,List.mem_map,List.mem_eraseDups]
      rintro b (rfl|⟨t,_,rfl⟩)
      · simp [mark_total e P,hlen]
      · simp [tag_total e P,ht]
    · push Not at hh
      obtain ⟨b,hm,hb⟩ := hh
      apply (row_iff ..).mpr
      refine ⟨b.neg,List.mem_append_left _ ?_,by simpa [g] using hb⟩
      simpa [base] using (List.mem_map.mpr ⟨b,hm,rfl⟩ : b.neg∈base.map Lit.neg)
end H127Signature
#print axioms H127Signature.sig_sound
