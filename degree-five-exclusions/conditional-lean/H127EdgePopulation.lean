import H127EdgeSelect
import H127EdgeHeader
open Finset SimpleGraph
open scoped BigOperators
namespace H127Edge
open H127SAT
def testRest (q : Cell→Bool) : Label→Bool
  | .rest c => q c
  | _ => false

lemma separate_count {α : Type*} [DecidableEq α] (xs ys : List α) (q : α→Bool) (t : α)
    (ht : q t=true) (hh : xs.countP q=ys.countP q)
    (ho : ∀ x,q x=true → x≠t → xs.count x=ys.count x) : xs.count t=ys.count t := by
  let f := fun x => q x && x != t
  have perm : (xs.filter f).Perm (ys.filter f) := by
    apply List.perm_iff_count.mpr
    intro x
    by_cases hx : f x=true
    · rw [List.count_filter hx,List.count_filter hx]
      exact ho x (Bool.and_eq_true_iff.mp hx).1 (bne_iff_ne.mp (Bool.and_eq_true_iff.mp hx).2)
    · have hn (L : List α) : (L.filter f).count x=0 := List.count_eq_zero.mpr (fun h => hx (List.mem_filter.mp h).2)
      rw [hn,hn]
  have eqn (L : List α) : L.countP q=L.count t+(L.filter f).length := by
    induction L with
    | nil => simp
    | cons x xs ih =>
      by_cases he : x=t
      · subst x; simp [f,ht,List.countP_cons,List.count_cons,ih]; omega
      · cases hq : q x <;> simp [f,hq,he,List.countP_cons,List.count_cons,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have := perm.length_eq
  rw [eqn,eqn] at hh; omega

lemma on_bit : ∀ (s : Bool) (i : Branch), touches s i (.rest (.on s i))=true := by decide +kernel
lemma other_marked : ∀ (s : Bool) (i : Branch) (c : Cell), bit (c.get s) i=true → c≠.on s i → c.marked=true := by decide +kernel
lemma nonzero_bit : ∀ c : Cell,c≠(0,0) → ∃ (s : Bool) (i : Branch),bit (c.get s) i=true := by decide +kernel
lemma beq_rest (c : Cell) : (fun t : Label => t==.rest c)=testRest (· == c) := by
  funext t; cases t <;> simp [testRest]
lemma named_labels (p : Frame) : (sites p.shape).map (label p)=(labels p).toList := by
  apply List.ext_getElem
  · calc
      _ = (sites p.shape).length := List.length_map _
      _ = p.shape.labels.size := List.length_finRange
      _ = (labels p).size := Array.size_map
      _ = _ := Array.length_toList.symm
  · intro i h1 h2
    simp [sites,label]
end H127Edge
namespace H127
open H127Edge H127Number H127SAT
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {reg : Bool} {R : EdgeRoot G reg} (X : EdgeName R)
noncomputable def graphTags := (live G).toList.map (tint X)
lemma EdgeName.real_count (q : Label→Bool) : (graphTags X).countP q=((live G).filter fun x => q (tint X x)=true).card := by
  unfold graphTags
  rw [List.countP_map,count_finlist]; rfl

lemma EdgeName.root_count (s : Bool) : (graphTags X).count (.root s)=1 := by
  rw [List.count_eq_countP,X.real_count]
  have : (live G).filter (fun x => (tint X x==.root s)=true)={R.pt s} := by
    ext x; simp only [mem_filter,beq_iff_eq,X.tint_root,mem_singleton]
    exact ⟨And.right,fun h => ⟨h ▸ R.pt_live s,h⟩⟩
  rw [this,card_singleton]

lemma EdgeName.arm_count (s : Bool) (i : Branch) : (graphTags X).count (.arm s i)=if i∈tips reg s then 1 else 0 := by
  rw [List.count_eq_countP,X.real_count]
  split
  next hi =>
    let z := limb X s ⟨i,hi⟩
    have ht : (live G).filter (fun x => (tint X x==.arm s i)=true)={z} := by
      ext x; simp only [mem_filter,beq_iff_eq,mem_singleton]
      constructor
      · intro h; exact (X.is_limb h.2).choose_spec
      · rintro rfl; exact ⟨R.half_live s (limb_mem X s _),X.at_limb s _⟩
    rw [ht,card_singleton]
  next hi =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx; exact hi (X.is_limb (beq_iff_eq.mp (mem_filter.mp hx).2)).choose

lemma EdgeName.rest_count (q : Cell→Bool) :
    (graphTags X).countP (testRest q)=(graphCells X).countP q := by
  rw [X.real_count,graphCells,List.countP_map,count_finlist]
  apply congrArg Finset.card
  ext x
  simp only [mem_filter,bodySet,Function.comp_apply]
  by_cases hx : corner R x
  · simp [X.at_body hx,hx,testRest]
  · cases hh : tint X x with
    | root s | arm s i => simp [testRest,hx,hh]
    | rest c => exact (hx ((tint_rest X x c).mp hh).1).elim

lemma EdgeName.population {p : Frame} (C : EdgeCase G reg) (M : Matches X p) (H : Header p) :
    (labels p).toList.Perm (graphTags X) := by
  let xs := (labels p).toList
  let ys := graphTags X
  obtain ⟨hlen,hroot,harm,hmarked,htip⟩ := H
  have mk (c : Cell) (hc : c.marked=true) : xs.count (.rest c)=ys.count (.rest c) := by
    change (labels p).toList.count (.rest c)=(graphTags X).count (.rest c)
    rw [hmarked c hc,List.count_eq_countP (l:=graphTags X),beq_rest,X.rest_count,←List.count_eq_countP]
    rw [M.special.count_eq c]; exact List.count_filter hc
  have num (s : Bool) (i : Branch) : xs.countP (touches s i)=ys.countP (touches s i) := by
    change _=(graphTags X).countP (testRest (fun c => bit (c.get s) i))
    rw [X.rest_count]
    have h := htip s i
    rw [M.reg_eq,M.core.countP_eq] at h
    by_cases hi : i∈tips reg s
    · rw [if_pos hi] at h
      have hh : (graphCore X).countP (fun c => bit (c.get s) i)+(graphCells X).countP (fun c => bit (c.get s) i)=4 := X.tip_slots s ⟨i,hi⟩
      dsimp only [xs]; omega
    · rw [if_neg hi] at h
      have hz : (graphCells X).countP (fun c => bit (c.get s) i)=0 := by
        apply List.countP_eq_zero.mpr
        intro c hc; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
        rw [side_get]; exact fun ht => hi ((maskAt_mem X s x i).mp ht).choose
      rw [hz]; dsimp only [xs]; omega
  have one (s : Bool) (i : Branch) : xs.count (.rest (.on s i))=ys.count (.rest (.on s i)) := by
    apply separate_count xs ys (touches s i) _ (on_bit s i) (num s i)
    intro t ht hne
    cases t with
    | root _ | arm _ _ => contradiction
    | rest c => exact mk c (other_marked s i c ht (fun h => hne (congrArg Label.rest h)))
  have rest (c : Cell) (hne : c≠(0,0)) : xs.count (.rest c)=ys.count (.rest c) := by
    obtain ⟨s,i,hi⟩ := nonzero_bit c hne
    by_cases he : c=.on s i
    · subst c; exact one s i
    · exact mk c (other_marked s i c hi he)
  have other (t : Label) (hn : t≠.rest (0,0)) : xs.count t=ys.count t := by
    cases t with
    | root s => exact (hroot s).trans (X.root_count s).symm
    | arm s i => simpa [xs,ys,X.arm_count,M.reg_eq] using harm s i
    | rest c => exact rest c fun h => hn (congrArg Label.rest h)
  apply List.perm_iff_count.mpr
  intro t
  by_cases he : t=.rest (0,0)
  · subst t
    apply separate_count xs ys (fun _ => true) _ rfl _ (fun c _ h => other c h)
    simp only [List.countP_true]
    change (labels p).toList.length=((live G).toList.map (tint X)).length
    rw [hlen,List.length_map,Finset.length_toList,C.size,Frame.n,M.reg_eq]
  · exact other t he

lemma EdgeName.number {p : Frame} (h : (labels p).toList.Perm (graphTags X)) :
    ∃ e : Ix p ≃ ↥(live G), (∀ i,tint X (vertex G e i)=label p i) ∧
    ∀ x y,label p x=label p y → ranked p (fun i j => matrix G e (Equiv.swap x y i) (Equiv.swap x y j))≤ranked p (matrix G e) := by
  classical
  obtain ⟨e,he⟩ := H35Label.equiv_of_populations (label p) (fun x : ↥(live G) => tint X x.val) (by
    intro t
    have hl : Fintype.card {a // label p a=t}=(labels p).toList.count t := by
      rw [Fintype.card_subtype,←named_labels,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
      have hn : ((sites p.shape).filter ((fun x => x==t) ∘ label p)).Nodup := (List.nodup_finRange _).filter _
      rw [←List.toFinset_card_of_nodup hn]
      apply congrArg Finset.card
      ext x; simp [sites,Function.comp_def]
    have hr : Fintype.card {b : ↥(live G) // tint X b.val=t}=(graphTags X).count t := by
      rw [Fintype.card_subtype,List.count_eq_countP,X.real_count]
      apply card_bij (fun x _ => x.val)
      · intro x hx; exact mem_filter.mpr ⟨x.property,beq_iff_eq.mpr (mem_filter.mp hx).2⟩
      · intro _ _ _ _ he; exact Subtype.ext he
      · intro z hz
        exact ⟨⟨z,(mem_filter.mp hz).1⟩,mem_filter.mpr ⟨mem_univ _,beq_iff_eq.mp (mem_filter.mp hz).2⟩,rfl⟩
    exact hl.trans ((h.count_eq t).trans hr.symm))
  let S := univ.filter (fun e : Ix p ≃ ↥(live G) => ∀ i,tint X (vertex G e i)=label p i)
  obtain ⟨e,he,hmax⟩ := exists_max_image S (fun e => ranked p (matrix G e)) ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have hn := (mem_filter.mp he).2
  refine ⟨e,hn,?_⟩
  intro x y hxy
  let e' := (Equiv.swap x y).trans e
  apply hmax e'
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i
  change tint X (vertex G e (Equiv.swap x y i))=label p i
  rw [hn]
  by_cases hi : i=x
  · simp [hi,hxy]
  · by_cases hj : i=y
    · simp [hj,hxy]
    · simp [Equiv.swap_apply_def,hi,hj]
end H127
