import H127QData
import H127FineModel
namespace H127Q
open H127Circuit H127SAT H127Fine H35Gadgets
structure State where
  vec : Nat → Code
  n : Group → Nat
  edge : Nat → Nat → Bool
  link : Nat → Group → Nat
  paired : Group → Nat

def State.bit (W : State) (op x y z : Nat) : Bool :=
  match op with
  | 0 => decide ((W.vec x).val=y)
  | 1 => decide (W.n (Fin.ofNat 6 x)=y)
  | 2 => W.edge x y
  | 3 => decide (z<W.link x (Fin.ofNat 6 y))
  | 4 => decide (y<W.paired (Fin.ofNat 6 x))
  | _ => false
def State.assignment (W : State) (n : Nat) := W.bit n.unpair.1 n.unpair.2.unpair.1
  n.unpair.2.unpair.2.unpair.1 n.unpair.2.unpair.2.unpair.2
@[simp] lemma lit_eval (W : State) (op x y z : Nat) : val W.assignment (lit op x y z)=W.bit op x y z := by
  simp [lit,State.assignment,val,Lit.eval,Node.read]
@[simp] lemma of_id {n : Nat} (v : Fin (n+1)) : Fin.ofNat (n+1) v.val=v := by
  apply Fin.ext; exact Nat.mod_eq_of_lt v.isLt
@[simp] lemma vec_eval (W : State) (x : Nat) (v : Code) : val W.assignment (vecBit x v)=decide (W.vec x=v) := by
  simp [vecBit,State.bit,Fin.val_inj]
@[simp] lemma n_eval (W : State) (j : Group) (n : Nat) : val W.assignment (nBit j n)=decide (W.n j=n) := by
  simp [nBit,State.bit,show Fin.ofNat 6 j.val=j from of_id j]
@[simp] lemma edge_eval (W : State) (x y : Nat) : val W.assignment (edgeBit x y)=W.edge (min x y) (max x y) := by
  simp [edgeBit,State.bit]
@[simp] lemma link_eval (W : State) (x : Nat) (j : Group) (k : Nat) :
    val W.assignment (linkBit x j k)=decide (k<W.link x j) := by
  simp [linkBit,State.bit,show Fin.ofNat 6 j.val=j from of_id j]
def baseGroup (j : Group) := Fin.ofNat 6 (min j.val (opp j).val)
@[simp] lemma pair_eval (W : State) (j : Group) (k : Nat) :
    val W.assignment (pairBit j k)=decide (k<W.paired (baseGroup j)) := by
  rw [pairBit,lit_eval]
  rfl
lemma range_count (a b : Nat) : (List.range a).countP (fun k => decide (k<b))=min a b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ,List.countP_append,ih]
    by_cases h : a<b <;> simp [h] <;> omega

@[simp] lemma sel_eval (W : State) (vs : List Code) (x : Nat) (pred : Code → Bool)
    (hv : W.vec x∈vs) : val W.assignment (sel vs x pred)=pred (W.vec x) := by
  apply Bool.eq_iff_iff.mpr
  simp [sel,val_any,List.any_eq_true,hv]
lemma weight_count (W : State) (vs : List Code) (x : Nat) (f : Code → Nat) (cap : Nat)
    (hv : W.vec x∈vs) (bound : f (W.vec x)≤cap) :
    (weighted vs x f cap).countP (val W.assignment)=f (W.vec x) := by
  simp only [weighted,List.countP_map,Function.comp_def,sel_eval W vs x _ hv]
  exact (range_count ..).trans (Nat.min_eq_right bound)

lemma unit_eval (W : State) (j : Group) (k : Nat) (hb : W.n j≤16) :
    val W.assignment ((units j)[k]?.getD (.fixed false))=decide (k<W.n j) := by
  by_cases hk : k<16
  · apply Bool.eq_iff_iff.mpr
    simp [units,List.getElem?_map,List.getElem?_eq_getElem,hk,val_any,List.any_eq_true,hb,
      show W.n j<17 by omega]
  · have hn : ¬k<W.n j := by omega
    simp [units,List.getElem?_map,List.getElem?_eq_none,hk,hn]
lemma units_count (W : State) (j : Group) (hb : W.n j≤16) : (units j).countP (val W.assignment)=W.n j := by
  unfold units
  rw [List.countP_map]
  have he : (val W.assignment) ∘ (fun q => any (((List.range 17).filter (fun k => decide (q<k))).map (nBit j)))=
      fun (k : Nat) => decide (k<W.n j) := by
    funext k; apply Bool.eq_iff_iff.mpr
    simp [val_any,List.any_eq_true,Function.comp_def,show W.n j<17 by omega]
  rw [he,range_count,Nat.min_eq_right hb]

lemma mono_sound {g : Nat → Bool} {f : Nat → Wire} (cap v : Nat)
    (sem : ∀ j,val g (f j)=decide (j<v)) :
    ∀ c∈thresholds ((List.range cap).map f),clauseTrue (Node.read g) c := by
  rintro c hc
  unfold thresholds at hc
  obtain ⟨⟨a,b⟩,hm,rfl⟩ := List.mem_map.mp hc
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
  have h2 : i+1<cap := by simp at hi; omega
  have ha : a=f i := by simpa [List.getElem_zip] using (congrArg Prod.fst he).symm
  have hb : b=f (i+1) := by simpa [List.getElem_zip,Nat.add_comm] using (congrArg Prod.snd he).symm
  subst a; subst b
  simp [row_iff,sem]; omega

end H127Q
