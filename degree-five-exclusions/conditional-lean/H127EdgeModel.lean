import H127EdgeEval
namespace H127Edge
open H127Circuit H127SAT H127Fine H127Twin H35Gadgets
lemma edges_sub (s : Shape) (a : Id s→Id s→Wire) :
    (edgeList s a).Sublist (pairs (sites s)) := by
  unfold edgeList pairs
  generalize sites s = verts
  suffices hh : ∀ outer : List (Id s), (outer.flatMap (fun x => (verts.filter (fun y => x<y && nonzero (a x y))).map (x,·))).Sublist
      (outer.flatMap (fun x => (verts.filter (fun y => x<y)).map (x,·))) from hh verts
  intro outer
  induction outer with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    apply List.Sublist.append _ ih
    apply List.Sublist.map
    simpa only [List.filter_filter,Bool.and_comm] using (List.filter_sublist
      (p:=fun y => nonzero (a x y)) (l:=(verts.filter (fun y => x<y))))

namespace Compatible
variable {p : Frame} {m : Matrix p.shape} (P : Compatible p m)
include P

lemma root_rows_sound (s : Bool) : ∀ c∈rooted p (arc p) s, clauseTrue (Node.read (assignment m)) c := by
  let a := arc p
  let U := outer p s
  let A := first p s
  let es := (pairs U).filter fun (x,y) => nonzero (a x y)
  let inn := (pairs (second p s)).map fun (x,y) => a x y
  let ds := fun x i => any ((branch p s i).map (a x))
  let g := assignment m
  have hi : inn.countP (val g)=innerN (m:=m) s := by
    simp [inn,a,g,innerN,List.countP_map,Function.comp_def,eval_edge P]
  have hd (x i) : val g (ds x i)=rawDir (m:=m) s x i := eval_dir P s x i
  have val_e (x y) : val g (a x y)=m x y := eval_edge P x y
  have ho (e : Ix p × Ix p) : (A.map fun i => conj (a e.1 e.2) (conj (ds e.1 i) (ds e.2 i))).countP (val g)=
    if m e.1 e.2 then A.countP (fun i => rawDir (m:=m) s e.1 i && rawDir (m:=m) s e.2 i) else 0 := by
    rw [List.countP_map]; cases hh : m e.1 e.2 <;> simp [Function.comp_def,val_e,hd,hh]
  intro c hc
  simp only [rooted,read_table_fn,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with (rfl|rfl)|hc
  · exact upper_sound (hi.trans_le (P.localInner s))
  · apply upper_sound
    change ((_ ++ U.flatMap (pathTerms p a s) ++ es.flatMap (fun e =>
      A.map (fun i => conj (a e.1 e.2) (conj (ds e.1 i) (ds e.2 i)))) : List Wire).countP (val g)) ≤ _
    rw [List.countP_append,List.countP_append,countP_flat,countP_flat]
    simp only [ho]
    have hv : ((List.replicate A.length inn).flatten).countP (val g)=A.length * innerN (m:=m) s := by
      induction A.length with
      | zero => simp
      | succ k ih => simp [List.replicate_succ,ih,hi,Nat.succ_mul,Nat.add_comm]
    rw [hv]
    have hh := (show es.Sublist (pairs U) from List.filter_sublist).map
      (fun e => if m e.1 e.2 then A.countP (fun i => rawDir (m:=m) s e.1 i && rawDir (m:=m) s e.2 i) else 0)
    have hle := hh.sum_le_sum (fun _ _ => Nat.zero_le _)
    have h := P.budget s
    simp only [a,g,path_value P]
    exact (Nat.add_le_add_left hle _).trans h
  · obtain ⟨⟨x,y⟩,he,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp (List.mem_filter.mp he).1
    obtain ⟨v,hv,hh⟩ := List.mem_map.mp hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    cases hxy : m u v
    · simp [row_iff,eval_edge P,hxy]
    · simpa [row_iff,eval_edge P,eval_dir P,hxy] using P.cover s u hu v (List.mem_filter.mp hv).1 hxy i hi

lemma limits_sound : ∀ c∈limits p (arc p) (nearBit p.shape (arc p)), clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  obtain ⟨x,_,hc⟩ := List.mem_flatMap.mp hc
  let g := assignment m
  let a := arc p
  let near := nearBit p.shape a
  let bb := fun y => if x=y then Lit.fixed false else conj (near x y) (a x y).neg
  let inner := (edgeList p.shape a).map fun (y,z) => conj (a y z) (conj (bb y) (bb z))
  let rr := (sites p.shape).flatMap (repeats p.shape a x)
  have hr : rr.countP (val g)=repN m x := by simp [rr,g,a,countP_flat,count_reps _ _ (eval_edge P),repN]
  have hb (i) : val g (bb i)=atTwo m x i := by
    by_cases he : x=i <;> simp [bb,he,atTwo,g,a,near,eval_near P,eval_edge P,Ne.symm]
  have hi : inner.countP (val g) ≤ allInner (m:=m) x := by
    unfold inner allInner
    rw [List.countP_map]
    simp only [Function.comp_def,val_conj,hb,show ∀ y z, val g (a y z)=m y z from eval_edge P,Bool.and_assoc]
    apply List.Sublist.countP_le
    exact edges_sub p.shape a
  have hx := P.repetition x
  let k := if p.regular then 6 else 7
  have general (j) (hj : j<4) : clauseTrue (Node.read g) [(atLeast j rr).neg,(atLeast (k-2*j+1) inner).neg] := by
    simp only [row_iff,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,val_neg,val_atLeast,
      Bool.not_eq_true',decide_eq_false_iff_not,hr]
    have := hx.2.2.1; change 2*repN m x+_≤k at this; omega
  simp only [limits,read_table_fn] at hc
  by_cases hf : p.free=true
  · rw [if_pos hf] at hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact upper_sound (hr.trans_le (Nat.le_of_eq (hx.2.1 hf)))
    · obtain rfl := List.mem_singleton.mp hc
      exact upper_sound (hi.trans (by have := hx.2.2.1; omega))
  · rw [if_neg hf] at hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact upper_sound (hr.trans_le hx.1)
    rcases List.mem_append.mp hc with hc|hc
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
      exact general j (List.mem_range.mp hj)
    · split at hc
      next => contradiction
      next hreg =>
        obtain ⟨u,hu,hc⟩ := List.mem_flatMap.mp hc
        have hname : label p u=.root false := beq_iff_eq.mp (List.mem_filter.mp hu).2
        have reg0 : p.regular=false := Bool.eq_false_iff.mpr hreg
        have special := hx.2.2.2 u reg0 hname
        rcases List.mem_append.mp hc with hc|hc
        · obtain rfl := List.mem_singleton.mp hc
          change clauseTrue (Node.read g) ((a x u).neg::upper 2 rr)
          cases he : m x u
          · exact (row_iff ..).mpr ⟨_,List.mem_cons_self,by simp [g,a,eval_edge P,he]⟩
          · obtain ⟨l,hl,hv⟩ := (row_iff ..).mp (upper_sound (g:=g) (xs:=rr) (n:=2) (by have := special he; omega))
            exact (row_iff ..).mpr ⟨l,List.mem_cons_of_mem _ hl,hv⟩
        · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
          change clauseTrue (Node.read g) [(a x u).neg,(atLeast j rr).neg,(atLeast (4-2*j+1) inner).neg]
          have he := eval_edge P x u
          change val g (a x u)=m x u at he
          simp only [row_iff,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,val_neg,val_atLeast,
            Bool.not_eq_true',he,hr,decide_eq_false_iff_not]
          cases hv : m x u <;> simp [hv] <;> have := special hv <;> omega

end Compatible

variable {p : Frame} {m : Matrix p.shape} (P : Fits p m)
include P

lemma root_rows_sound (s : Bool) : ∀ c∈rooted p (arc p) s, clauseTrue (Node.read (assignment m)) c := Compatible.root_rows_sound P.compatible s

lemma limits_sound : ∀ c∈limits p (arc p) (nearBit p.shape (arc p)), clauseTrue (Node.read (assignment m)) c := Compatible.limits_sound P.compatible 

lemma order_sound : ∀ c∈orderRows p (arc p), clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  obtain ⟨x,_,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨y,_,hc⟩ := List.mem_filterMap.mp hc
  split at hc
  next h =>
    obtain rfl := Option.some.inj hc
    refine (row_iff ..).mpr ⟨_,List.mem_singleton_self _,lexBit_true _ _ ?_⟩
    simpa [List.map_map,Function.comp_def,eval_edge P,ranked] using P.maximal x y h.2
  next => contradiction

lemma rows_sound : ∀ c∈rows p, clauseTrue (Node.read (assignment m)) c := by
  intro c hc
  simp only [rows,read_table_fn,List.mem_append] at hc
  rcases hc with (((((hc|hc)|hc)|hc)|hc)|hc)|hc
  · exact degrees_sound_of P.degree _ (eval_edge P) c hc
  · exact root_rows_sound P false c hc
  · exact root_rows_sound P true c hc
  · exact triangle_sound_of P.triangle _ (eval_edge P) c hc
  · exact limits_sound P c hc
  · exact order_sound P c hc
  · exact far_sound_of P.close _ (eval_edge P) _ (eval_near P) c hc

theorem model : ∃ σ, Satisfies (cnf p) σ := H127Circuit.model _ _ (rows_sound P)

end H127Edge
#print axioms H127Edge.model
