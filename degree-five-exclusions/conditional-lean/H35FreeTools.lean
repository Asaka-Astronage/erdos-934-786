import H35FreeStats
/-! The regular right–right edges contribute additively. Check the base shapes and
one edge of each type, then lift those identities to arbitrary edge multisets. -/
namespace H35FreeGraph
open H35Chart H35Enum

def baseTests (bk : H35Free.Shape × Nat) :=
  let s := bk.1
  s.rr.isEmpty &&
  numbers.all (fun q => ((expected s).map (escapes q)).sum == H35Free.positiveL s q &&
    ((expected s).map (escapes (10+q))).sum == H35Free.positiveR s q &&
    H35Free.positiveL s q<3 && H35Free.positiveR s q+bk.2<10) &&
  dirs.all (fun v => (expected s).countP (fun e => decide (0<vec s e.1 v ∧ 0<vec s e.2 v)) == H35Free.overlap s v &&
    ((List.range 7).map (fun i => specialPop s (20+i)*vec s (20+i) v)).sum == H35Free.extra s v) &&
  H35Free.sumK s≤16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem base_tests : (H35Free.baseShapes 1++H35Free.baseShapes 2).all baseTests=true := by decide +kernel

def rightAt (e q : Nat) := e/10==q || e%10==q
def sharedAt (e v : Nat) := !(hasDir (e/10) v || hasDir (e%10) v)

theorem edge_tests : ∀ e∈edgeTypes,(∀ q : Fin 10,escapes q (rrDecode e)=0 ∧ escapes (10+q.val) (rrDecode e)=(rightAt e q).toNat) ∧
    (rrDecode e).1<20 ∧ 10≤(rrDecode e).1 ∧ (rrDecode e).2<20 ∧ 10≤(rrDecode e).2 := by decide +kernel

theorem multiset_data {n : Nat} {source xs : List Nat} (h : xs∈H35Free.multisets n source) :
    xs.length=n ∧ ∀ x∈xs,x∈source := by
  induction n generalizing source xs with
  | zero => obtain rfl : xs=[] := by simpa [H35Free.multisets] using h
            simp
  | succ n ih =>
    obtain ⟨⟨x,i⟩,hi,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨ys,hy,he⟩ := List.mem_map.mp hm; subst xs
    obtain ⟨hl,hs⟩ := ih hy
    have hx : x∈source := by
      have hh := List.mem_iff_getElem.mp hi
      obtain ⟨j,hj,he⟩ := hh
      have hh := congrArg Prod.fst he
      simp at hh
      exact hh ▸ List.getElem_mem _
    exact ⟨by simp [hl],fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hx) (fun h => List.mem_of_mem_drop (hs z h))⟩

theorem indicator_sum (xs : List Nat) (p : Nat → Bool) :
    (xs.map (fun x => (p x).toNat)).sum=xs.countP p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih,Nat.add_comm]

theorem numeric {j : Nat} (hj : j=1 ∨ j=2) {s : H35Free.Shape} (hs : s∈H35Free.shapes j) :
    (∀ q<10, ((expected s).map (escapes q)).sum=H35Free.positiveL s q ∧
      ((expected s).map (escapes (10+q))).sum=H35Free.positiveR s q ∧ H35Free.positiveL s q<3 ∧ H35Free.positiveR s q<10) ∧
    (∀ v : Fin 5, (expected s).countP (fun e => decide (0<vec s e.1 v.val ∧ 0<vec s e.2 v.val))=H35Free.overlap s v.val ∧
      ((List.range 7).map (fun i => specialPop s (20+i)*vec s (20+i) v.val)).sum=H35Free.extra s v.val) ∧
    H35Free.sumK s≤16 := by
  obtain ⟨⟨b,n⟩,hb,hm⟩ := List.mem_flatMap.mp hs
  obtain ⟨es,he,rfl⟩ := List.mem_map.mp hm
  obtain ⟨hlen,hedges⟩ := multiset_data he
  have hh := List.all_eq_true.mp base_tests (b,n) (List.mem_append.mpr (hj.elim (fun h => Or.inl (h ▸ hb)) (fun h => Or.inr (h ▸ hb))))
  simp only [baseTests,Bool.and_eq_true,List.all_eq_true,List.mem_range,numbers,dirs,beq_iff_eq,decide_eq_true_eq,List.isEmpty_iff] at hh
  obtain ⟨⟨⟨hrr,hq⟩,hv⟩,h16⟩ := hh
  let d := {b with rr:=es}
  have hex : expected d=es.map rrDecode ++ expected b := by simp [expected,d,hrr,satPairs,jointPair]
  refine ⟨?_,?_,h16⟩
  · intro q hq'
    have ⟨⟨⟨hL,hR⟩,hl⟩,hr⟩ := hq q hq'
    have hv (e : Nat) (he : e∈es) : escapes q (rrDecode e)=0 ∧ escapes (10+q) (rrDecode e)=(rightAt e q).toNat := (edge_tests e (hedges e he)).1 ⟨q,hq'⟩
    have h0 : ((es.map rrDecode).map (escapes q)).sum=0 := by
      simp only [List.map_map, Function.comp_def]
      rw [List.map_congr_left (g:=fun _ => 0) (fun e he => (hv e he).1)]; simp
    have h1 : ((es.map rrDecode).map (escapes (10+q))).sum=es.countP (fun e => rightAt e q) := by
      simp only [List.map_map, Function.comp_def]
      rw [List.map_congr_left (g:=fun e => (rightAt e q).toNat) (fun e he => (hv e he).2),indicator_sum]
    have hR' : H35Free.positiveR d q=H35Free.positiveR b q+es.countP (fun e => rightAt e q) := by simp [H35Free.positiveR,d,hrr,rightAt]
    change ((expected d).map _).sum=_ ∧ ((expected d).map _).sum=_ ∧ _ ∧ H35Free.positiveR d q<10
    rw [hex,List.map_append,List.map_append,List.sum_append,List.sum_append,h0,h1,hL,hR,hR']
    have hle := List.countP_le_length (p:=fun e => rightAt e q) (l:=es)
    exact ⟨by simp [H35Free.positiveL,d],Nat.add_comm ..,hl,by omega⟩
  · intro v
    let sh := fun e : Nat×Nat => decide (0<vec b e.1 v.val ∧ 0<vec b e.2 v.val)
    have h := hv v.val v.isLt
    change (expected b).countP sh=H35Free.overlap b v.val ∧ _ at h
    have h1 : (es.map rrDecode).countP sh=es.countP (fun e => sharedAt e v.val) := by
      rw [List.countP_map]; apply List.countP_congr
      intro e he
      obtain ⟨_,hx,lx,hy,ly⟩ := edge_tests e (hedges _ he)
      simp only [sh,Function.comp_apply,vec,show ¬(rrDecode e).1<10 by omega,show ¬(rrDecode e).2<10 by omega,hx,hy,ite_true,ite_false]
      unfold rrDecode sharedAt; dsimp
      cases h : hasDir (e/10) v.val <;> cases h' : hasDir (e%10) v.val <;> simp [h,h']
    have h2 : H35Free.overlap d v.val=es.countP (fun e => sharedAt e v.val)+H35Free.overlap b v.val := by simp [H35Free.overlap,d,hrr,sharedAt,Nat.add_assoc]
    change (expected d).countP sh=H35Free.overlap d v.val ∧ _
    rw [hex,List.countP_append,h1,h.1,h2]
    exact ⟨rfl,h.2⟩
end H35FreeGraph
