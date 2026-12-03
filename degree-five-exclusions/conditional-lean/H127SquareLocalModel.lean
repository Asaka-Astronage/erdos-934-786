import H127SquareLocal
import H127SigModel
open Finset SimpleGraph
namespace H127Signature
open H127 H127Edge H127Number H127Circuit H127SAT H127Fine H127Twin H35Gadgets
variable {p : Frame} {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
lemma weight_fixed {α : Type*} (xs : List α) (f : α→Wire) (g : Nat→Bool) :
    xs.countP (fun x => f x == .fixed true)+xs.countP (fun x => f x != .fixed true && val g (f x)) =
      (xs.map f).countP (val g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : f x=.fixed true
    · simp [h,List.countP_cons,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] at *
    · cases hv : val g (f x) <;> simp [h,hv,List.countP_cons,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] at *

lemma local_total (e : Ix p ≃ ↥(live G)) (P : Compatible p (matrix G e)) (u v : Ix p) :
    ((sites p.shape).map (markFlag p (arc p) u v)).countP (val (assignment (matrix G e)))=
      rootMarked G (vertex G e u) (vertex G e v) := by
  have comm (i z) : (commonBits p.shape (arc p) i z).countP (val (assignment (matrix G e)))=
      (common G (vertex G e i) (vertex G e z)).card := by
    rw [←named_common G e]
    simp only [commonBits,List.countP_map,Function.comp_def,val_conj,Compatible.eval_edge P,commonN]
  rw [List.countP_map]
  apply named_count G e _ _ (filter_subset _ _)
  intro z
  simp only [Function.comp_def,markFlag,bodyFlag,val_conj,Bool.and_eq_true,val_atLeast,
    List.countP_append,comm,rootMarked,mem_filter,v_mem,true_and,decide_eq_true_eq]
  split
  next h => rcases h with rfl|rfl <;> simp
  next h =>
    have zn : vertex G e z≠vertex G e u := fun eq => h (.inl (v_inj G e eq))
    have zv : vertex G e z≠vertex G e v := fun eq => h (.inr (v_inj G e eq))
    simp [zn,zv,Compatible.eval_edge P,matrix,and_assoc]

lemma local_sound (e : Ix p ≃ ↥(live G)) (P : Compatible p (matrix G e))
    (bound : ∀ u v,G.Adj u v → score G u v≤100*p.edges.length+p.special.length) :
    ∀ c∈localRows p,clauseTrue (Node.read (assignment (matrix G e))) c := by
  intro c hc
  obtain ⟨⟨u,v,l,r⟩,_,hc⟩ := List.mem_flatMap.mp hc
  let g := assignment (matrix G e)
  let a := arc p
  let f := markFlag p a u v
  let base := [a u v,a u l,a v r,a l r]
  have lookup (z : Ix p) : (((sites p.shape).map f).toArray[z.val]?).getD (.fixed false)=f z := by simp [sites]
  simp only [localMarkRows,read_table_fn] at hc
  split at hc
  next => contradiction
  next hn =>
    change c∈(base.map Lit.neg ++ upper p.special.length ((sites p.shape).map (fun z => (((sites p.shape).map f).toArray[z.val]?).getD (.fixed false)))) ::
      (if _ then _ else _) at hc
    simp only [lookup] at hc
    by_cases live : ∀ b∈base,val g b=true
    · have adj (i j : Ix p) (h : a i j∈base) := (matrix_true G e i j).mp ((Compatible.eval_edge P i j) ▸ live _ h)
      have uv := adj u v (by simp [base])
      have ul := adj u l (by simp [base])
      have vr := adj v r (by simp [base])
      have lr := adj l r (by simp [base])
      have pos : 0<rootCross G (vertex G e u) (vertex G e v) :=
        (cross_pos G (fun s : Bool => if s then vertex G e v else vertex G e u)).mpr
          ⟨_,mem_erase.mpr ⟨fun h => hn (.inl (v_inj G e h)),(mem_A G).mpr ul⟩,
           _,mem_erase.mpr ⟨fun h => hn (.inr (.inl (v_inj G e h))),(mem_A G).mpr vr⟩,lr⟩
      have eqc : p.edges.length=1 := by tauto
      have le := bound _ _ uv
      rw [eqc] at le
      have cap : ((sites p.shape).map f).countP (val g)≤p.special.length := by
        rw [show ((sites p.shape).map f).countP (val g)=_ from local_total e P u v]
        unfold score at le; omega
      rcases List.mem_cons.mp hc with rfl|hc
      · obtain ⟨t,ht,he⟩ := (row_iff ..).mp (upper_sound cap)
        exact (row_iff ..).mpr ⟨t,List.mem_append_right _ ht,he⟩
      · split at hc
        next full =>
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
          change p.special.length≤(sites p.shape).countP (fun i => (((sites p.shape).map f).toArray[i.val]?).getD (.fixed false) == .fixed true) at full
          simp only [lookup] at full
          have no := bne_iff_ne.mp (List.mem_filter.mp hz).2
          change (((sites p.shape).map f).toArray[z.val]?).getD (.fixed false)≠.fixed true at no
          rw [lookup] at no
          have hf : val g (f z)=false := by
            by_contra! yes
            have ht : 0<(sites p.shape).countP (fun i => f i != .fixed true && val g (f i)) :=
              List.countP_pos_iff.mpr ⟨z,List.mem_finRange _,
              show (f z != .fixed true && val g (f z))=true by simp [no,yes]⟩
            have eq := weight_fixed (sites p.shape) f g
            have bad {a b c d : Nat} (ha : c≤a) (hb : 0<b) (hd : a+b=d) (he : d≤c) : False := by omega
            exact bad full ht eq cap
          change val g (conj (bodyFlag p a u v z) (atLeast 2 (commonBits p.shape a u z ++ commonBits p.shape a v z)))=false at hf
          by_cases body : val g (bodyFlag p a u v z)=true
          · have cnt : (commonBits p.shape a u z ++ commonBits p.shape a v z).countP (val g)≤1 := by
              simp only [val_conj,body,Bool.true_and,val_atLeast,decide_eq_false_iff_not] at hf
              omega
            obtain ⟨t,ht,he⟩ := (row_iff ..).mp (upper_sound cnt)
            exact (row_iff ..).mpr ⟨t,List.mem_append_right _ ht,he⟩
          · exact (row_iff ..).mpr ⟨_,List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)),by simpa using body⟩
        next => contradiction
    · push Not at live
      obtain ⟨b,hm,notlive⟩ := live
      have neg : b.neg∈base.map Lit.neg := List.mem_map.mpr ⟨b,hm,rfl⟩
      apply (row_iff ..).mpr
      refine ⟨b.neg,?_,by simpa [g] using notlive⟩
      rcases List.mem_cons.mp hc with rfl|hc
      · exact List.mem_append_left _ neg
      · split at hc
        next =>
          obtain ⟨z,_,rfl⟩ := List.mem_map.mp hc
          exact List.mem_append_left _ (List.mem_append_left _ neg)
        next => contradiction
end H127Signature
#print axioms H127Signature.local_sound
