import H35I3

namespace H35Chart
open H35 H35Enum H35Arithmetic Finset SimpleGraph
open scoped BigOperators

def partner (t : Nat) := if t<10 then 10+t else t-10
def normalMix (x y : Nat) := (x<10 ∧ y=10+x) ∨ (y<10 ∧ x=10+y)
def vec (d : Shape) (t v : Nat) :=
  if t<10 then (hasDir t v).toNat else if t<20 then (!hasDir (t-10) v).toNat else extra d v
def rrDecode (e : Nat) := (10+e/10,10+e%10)
def exceptionalEdges (d : Shape) : List (Nat×Nat) :=
  if d.kind=0 then [] else if d.kind=1 then List.replicate 2 (10+d.pair,20) else [(d.pair,20)]
def expected (d : Shape) := d.edges.map rrDecode ++ exceptionalEdges d

theorem decided_nat (p : Prop) [Decidable p] : (decide p).toNat=(if p then 1 else 0) := by
  by_cases h : p <;> simp [h]

def escapes (t : Nat) (e : Nat×Nat) :=
  (decide (e.1=t ∧ e.2≠partner t)).toNat + (decide (e.2=t ∧ e.1≠partner t)).toNat

def shares (d : Shape) (v : Nat) (e : Nat×Nat) := decide (0<vec d e.1 v ∧ 0<vec d e.2 v)

set_option maxHeartbeats 1000000000 in
theorem edge_counts_checked : shapes.all (fun d => numbers.all fun q =>
    ((expected d).map (escapes q)).sum == positiveL d q &&
    ((expected d).map (escapes (10+q))).sum == positiveR d q)=true := by decide +kernel

set_option maxHeartbeats 1000000000 in
theorem shared_checked : shapes.all (fun d => dirs.all fun v =>
    (expected d).countP (shares d v) == overlap d v)=true := by decide +kernel

theorem ordinary_check : ∀ a b : Fin 20, Frame.maskTag a ∪ Frame.maskTag b=univ →
    (a.val<10 ∨ b.val<10) → normalMix a b := by unfold normalMix; decide +kernel

noncomputable section
namespace Frame
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (F : Frame G u)
def tagEdge (p : V×V) := (min (F.tag p.1) (F.tag p.2),max (F.tag p.1) (F.tag p.2))

theorem tag_orient (x y : V) : F.tagEdge (orient x y)=F.tagEdge (x,y) := by
  unfold orient
  split <;> simp [tagEdge,min_comm,max_comm]

theorem rrDecode_tag {e : V×V} (he : e ∈ F.rrSet) : rrDecode (F.pairRR e)=F.tagEdge e := by
  obtain ⟨_,h1,h2,h3,h4⟩ := mem_filter.mp he
  unfold rrDecode pairRR pairCode tagEdge
  rcases le_total (F.tag e.1) (F.tag e.2) with h|h
  · rw [min_eq_left h,max_eq_right h,min_eq_left (Nat.sub_le_sub_right h 10),max_eq_right (Nat.sub_le_sub_right h 10)]
    congr 1 <;> omega
  · rw [min_eq_right h,max_eq_left h,min_eq_right (Nat.sub_le_sub_right h 10),max_eq_left (Nat.sub_le_sub_right h 10)]
    congr 1 <;> omega

theorem rr_bag : (F.rrSet.toList.map F.tagEdge).Perm (F.rrNumbers.map rrDecode) := by
  have hp := (List.mergeSort_perm (le := fun a b : Nat => decide (a≤b)) (F.rrSet.toList.map F.pairRR)).symm.map rrDecode
  rw [List.map_map] at hp
  apply (List.Perm.of_eq ?_).trans hp
  exact List.map_congr_left fun e he => (F.rrDecode_tag (Finset.mem_toList.mp he)).symm

/-- A graph-labelled local configuration, before the ten group counts are
solved. The multiset of positive edges retains both endpoint classes. -/
structure Sketch (d : Shape) : Prop where
  legal : d ∈ shapes
  range_tag : ∀ x ∈ outer G u, F.tag x≤20
  a_eq : ∀ x ∈ outer G u, a G u x =
    (if F.tag x<10 then 2 else if F.tag x<20 then 3 else if d.kind<2 then 3 else 4)
  path_eq : ∀ v : Fin 5, ∀ x ∈ outer G u, F.paths v x = vec d (F.tag x) v.val
  extra_count : F.count 20 = if d.kind=0 then 0 else 1
  left_count : nj G u 2=sumK d
  positives : ((positiveEdges G u).toList.map F.tagEdge).Perm (expected d)
  regular_edge : ∀ x ∈ outer G u, ∀ y ∈ outer G u, G.Adj x y →
    orient x y ∉ positiveEdges G u → normalMix (F.tag x) (F.tag y)
  repeated_neighbors : d.kind=1 → 2≤F.count (10+d.pair)

theorem paths_ordinary (hb : B G u=0) {x : V} (ha : a G u x=2 ∨ a G u x=3)
    (hdup : duplicates G u x=0) (d : Shape) (v : Fin 5) :
    F.paths v x=vec d (F.tag x) v.val := by
  obtain ⟨h1,hm,_⟩ := F.tag_ordinary hb ha hdup
  rw [F.paths_nodup hdup,hm]
  have hh := mask_mem h1 v
  unfold vec
  by_cases ht : F.tag x<10 <;> simp only [ht,ite_true,ite_false,h1] at hh ⊢
  all_goals split <;> rename_i hx <;> first
    | rw [hh.mp hx]; rfl
    | rw [Bool.eq_false_iff.mpr (fun he => hx (hh.mpr he))]; rfl

theorem plain_sketch (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135)
    (hu : G.degree u=5) (hi : I G u=3) (h4 : nj G u 4=0) (nodup : ∀x ∈ outer G u, duplicates G u x=0) :
    F.Sketch ⟨0,0,0,F.rrNumbers⟩ := by
  let d := Shape.mk 0 0 0 F.rrNumbers
  obtain ⟨hs,hed,htags⟩ := F.plain_shape hf hd hm hu hi h4 nodup
  obtain ⟨hb,h1,h5,hh⟩ := I_three_histogram G hf hd hm hu hi
  have hk : nj G u 2=10 := by rcases hh with ⟨h,_⟩ | ⟨_,_,h,_⟩ <;> omega
  have ha (x : V) (hx : x ∈ outer G u) : a G u x=2 ∨ a G u x=3 := by
    rcases I_three_shapes G hf hd hm hu hi with ⟨_,h,_⟩ | ⟨t,ht,hat,_⟩
    · exact (h x hx).imp And.left And.left
    · have hp : 0<nj G u 4 := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,hat⟩⟩; omega
  have hex : F.count 20=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun x hx => by
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    have := (htags x hx).1
    omega))
  refine ⟨hs,fun x hx => (htags x hx).1.le,?_,fun v x hx => F.paths_ordinary hb (ha x hx) (nodup x hx) d v,
    hex,hk,?_,?_,by intro h; contradiction⟩
  · intro x hx
    have ht := htags x hx
    have ha' := ha x hx
    split <;> (first | split <;> omega | omega)
  · have hp := F.rr_bag
    rw [hed] at hp
    simpa [expected,exceptionalEdges] using hp
  · intro x hx y hy he hn
    have h1 := htags x hx
    have h2 := htags y hy
    have hc := F.union_dirs hf hx hy he
    rw [h1.2.1,h2.2.1] at hc
    have hn' := ((three_positive_edges G hf hd hm hu hi h4).2 x hx y hy he).not.mp hn
    have hax := ha x hx
    have hay := ha y hy
    exact ordinary_check ⟨_,h1.1⟩ ⟨_,h2.1⟩ hc (by dsimp; omega)

theorem sum_by_tag {α : Type*} [DecidableEq α] (U : Finset α) (tag : α → Nat) (b : Nat)
    (hb : ∀ x ∈ U, tag x<b) (f : Nat → Nat) :
    (∑ x ∈ U, f (tag x)) = ∑ t ∈ range b, (U.filter (fun x => tag x=t)).card*f t := by
  rw [← sum_fiberwise_of_maps_to (fun x hx => mem_range.mpr (hb x hx)) (fun x => f (tag x))]
  apply sum_congr rfl
  intro t ht
  rw [sum_congr rfl (g := fun _ => f t) (fun x hx => congrArg f (mem_filter.mp hx).2)]
  simp

private theorem escapes_swap (t x y : Nat) : escapes t (min x y,max x y)=
    (decide (x=t ∧ y≠partner t)).toNat + (decide (y=t ∧ x≠partner t)).toNat := by
  rcases le_total x y with h|h
  · simp [escapes,min_eq_left h,max_eq_right h]
  · simp [escapes,min_eq_right h,max_eq_left h,Nat.add_comm]

theorem escaping_eq (d : Shape) (H : F.Sketch d) (t : Nat) (ht : t<20) :
    escaping G (outer G u) (F.fiber t) (F.fiber (partner t)) = ((expected d).map (escapes t)).sum := by
  let U := outer G u
  let f := fun x y => (decide (F.tag x=t ∧ F.tag y≠partner t)).toNat
  have hf : escaping G U (F.fiber t) (F.fiber (partner t)) = ∑ x ∈ U, ∑ y ∈ nbr G U x,f x y := by
    unfold escaping fiber
    rw [sum_filter]
    apply sum_congr rfl
    intro x hx
    by_cases hh : F.tag x=t
    · simp only [hh,ite_true,f,true_and,decided_nat]
      rw [← card_filter]
      congr 1
      ext y
      simp only [mem_nbr,mem_filter,mem_sdiff,U]
      tauto
    · simp [hh,f]
  rw [hf,← edgesIn_both]
  let es := edgesIn G U
  let pp := positiveEdges G u
  let obs := fun e => escapes t (F.tagEdge e)
  change (∑ e ∈ es,(f e.1 e.2+f e.2 e.1)) = _
  have h0 (e : V×V) (he : e ∈ es) (hn : e ∉ pp) : f e.1 e.2+f e.2 e.1=0 := by
    obtain ⟨hx,hy,hxy,hord⟩ := (mem_edgesIn G).mp he
    have hn' : orient e.1 e.2 ∉ positiveEdges G u := by simpa [orient,hord] using hn
    have hm := H.regular_edge _ hx _ hy hxy hn'
    have impossible {x y : Nat} (hm : normalMix x y) : ¬(x=t ∧ y≠partner t) := by
      rintro ⟨rfl,hne⟩
      rcases hm with ⟨h,he⟩|⟨h,he⟩
      · exact hne (by simp [partner,h,he])
      · exact hne (by unfold partner; split <;> omega)
    have hh := impossible hm
    have hh' := impossible (show normalMix (F.tag e.2) (F.tag e.1) from hm.symm)
    simp only [f,decide_eq_false hh,decide_eq_false hh',Bool.toNat_false,Nat.add_zero]
  have heq (e : V×V) : f e.1 e.2+f e.2 e.1 = obs e := (escapes_swap t _ _).symm
  rw [← sum_subset (show pp ⊆ es from filter_subset _ _) h0,sum_congr rfl (fun e _ => heq e)]
  have hh := (H.positives.map (escapes t)).sum_eq
  rw [List.map_map] at hh
  rw [← hh,← List.sum_toFinset _ pp.nodup_toList]
  simp [obs]

end Frame
end
end H35Chart
