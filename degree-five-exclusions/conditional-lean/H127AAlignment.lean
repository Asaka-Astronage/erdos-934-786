import H127AFits
import H127AStatistics
open Finset SimpleGraph
open scoped BigOperators
open private H35c.active_mem H35c.mem_nbr from H35_131c
namespace H127A
open H127 H127Number H127SAT H127Fine
def vecOf (ds : Dirs) : Vector4 := fun i => (decide (i∈ds)).toNat
def vecList (xs : List Nat) : Vector4 := fun i => xs[i.val]?.getD 0
def outerVecs (f : Spec) : List Vector4 :=
  f.extra.map vecList ++ (pairs.zip f.counts).flatMap (fun (ds,n) => List.replicate n (vecOf ds))
def paint (f : Spec) (x : Id f.base) : Ink := match tag f.base x with
  | .root => .root
  | .spoke i => .arm i
  | .child ds => .child (((List.finRange 4).find? fun i => i∈ds).getD 0)
  | _ => .outer (get f x)
def wanted (f : Spec) : List Ink := [.root] ++ (List.finRange 4).map .arm ++
  (List.finRange 4).flatMap (fun i => List.replicate 4 (.child i)) ++ (outerVecs f).map .outer
def Good (f : Spec) : Prop := f.base.labels.size=51 ∧ f.base.lowSecond=0 ∧ f.base.triangleFree=false ∧
  ((sites f.base).map (paint f)).Perm (wanted f) ∧
  ∀ x : Id f.base,tag f.base x≠.low ∧
    (∀ i,(tag f.base x).branch i=true ↔ paint f x=.child i) ∧
    (∀ ds,tag f.base x=.ordinary ds → get f x=vecOf ds)
instance (f : Spec) : Decidable (Good f) := by unfold Good; infer_instance

lemma painted_root (f : Spec) (x : Id f.base) : paint f x=.root ↔ tag f.base x=.root := by
  cases ht : tag f.base x <;> simp [paint,ht]
lemma painted_arm (f : Spec) (x : Id f.base) (i : Fin 4) : paint f x=.arm i ↔ tag f.base x=.spoke i := by
  cases ht : tag f.base x <;> simp [paint,ht]
lemma painted_child (f : Spec) (x : Id f.base) : (∃ i,paint f x=.child i) ↔ (tag f.base x).second=true := by
  cases ht : tag f.base x <;> simp [paint,ht,Site.second]
lemma painted_outer (f : Spec) (x : Id f.base) : (∃ v,paint f x=.outer v) ↔ (tag f.base x).outer=true := by
  cases ht : tag f.base x <;> simp [paint,ht,Site.outer]
lemma painted_vector (f : Spec) (x : Id f.base) (h : (tag f.base x).outer=true) : paint f x=.outer (get f x) := by
  cases ht : tag f.base x <;> simp_all [paint,ht,Site.outer]

lemma count_arm (i : Fin 4) : ((List.finRange 4).map Ink.arm).count (.arm i)=1 := by
  fin_cases i <;> decide +kernel
lemma count_kid (i : Fin 4) : ((List.finRange 4).flatMap (fun j => List.replicate 4 (Ink.child j))).count (.child i)=4 := by
  fin_cases i <;> decide +kernel

def headPaint := [Ink.root] ++ (List.finRange 4).map Ink.arm ++
  (List.finRange 4).flatMap (fun i => List.replicate 4 (Ink.child i))
lemma head_counts (t : Ink) : headPaint.count t=match t with
    | .root | .arm _ => 1 | .child _ => 4 | .outer _ => 0 := by
  cases t with
  | root => decide +kernel
  | arm i => fin_cases i <;> decide +kernel
  | child i => fin_cases i <;> decide +kernel
  | outer v =>
    have h : Ink.outer v∉headPaint := by simp [headPaint]
    exact List.count_eq_zero.mpr h

lemma tail_counts (vs : List Vector4) (t : Ink) : (vs.map Ink.outer).count t=match t with
    | .outer v => vs.count v | _ => 0 := by
  cases t with
  | root | arm _ | child _ => apply List.count_eq_zero.mpr; simp
  | outer v =>
    induction vs with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons,List.count_cons,ih]
      by_cases he : w=v <;> simp_all [beq_iff_eq]

lemma wanted_counts (f : Spec) (t : Ink) : (wanted f).count t=match t with
    | .root | .arm _ => 1 | .child _ => 4 | .outer v => (outerVecs f).count v := by
  change (headPaint ++ (outerVecs f).map Ink.outer).count t=_
  rw [List.count_append,head_counts,tail_counts]
  cases t <;> simp

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (C : Context G u) (D : Naming G u)
include C
lemma fiber_live (t : Ink) : Fintype.card {z : ↥(live G) // ink C D z.val=t}=
    ((live G).filter fun z => ink C D z=t).card := by
  rw [Fintype.card_subtype]
  apply card_bij (fun z _ => z.val)
  · intro z h; exact mem_filter.mpr ⟨z.property,(mem_filter.mp h).2⟩
  · intro x _ y _ h; exact Subtype.ext h
  · intro z hz
    exact ⟨⟨z,(mem_filter.mp hz).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩,rfl⟩

lemma fiber_eq {f : Spec} (H : Good f)
    (hout : ((U G u).toList.map (counts D)).Perm (outerVecs f)) (t : Ink) :
    Fintype.card {z : Id f.base // paint f z=t} =
    Fintype.card {z : ↥(live G) // ink C D z.val=t} := by
  have hl : Fintype.card {z : Id f.base // paint f z=t}=((sites f.base).map (paint f)).count t := by
    rw [Fintype.card_subtype,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
    have hn : ((sites f.base).filter ((fun z => z==t) ∘ paint f)).Nodup := (List.nodup_finRange _).filter _
    rw [←List.toFinset_card_of_nodup hn]; apply congrArg Finset.card; ext z; simp [sites,Function.comp_def]
  rw [hl,H.2.2.2.1.count_eq t,wanted_counts,fiber_live]
  cases t with
  | root =>
    have h : ((live G).filter fun z => ink C D z=.root)={u} := by
      ext z; have hu : u∈live G := (H35c.active_mem G).mpr (by change 0<G.degree u; rw [C.deg]; decide)
      simp only [mem_filter,ink_root,mem_singleton]
      exact ⟨And.right,fun h => ⟨h ▸ hu,h⟩⟩
    simp [h]
  | arm i =>
    have h : ((live G).filter fun z => ink C D z=.arm i)={(D i).val} := by
      ext z; simp only [mem_filter,ink_arm,mem_singleton]
      exact ⟨And.right,fun h => ⟨h ▸ first_live G u (D i).property,h⟩⟩
    simp [h]
  | child i =>
    have h : ((live G).filter fun z => ink C D z=.child i)=kids D i := by
      ext z; simp only [mem_filter,ink_child]; exact ⟨And.right,fun hz => ⟨second_live G u ((H35c.mem_nbr G).mp hz).1,hz⟩⟩
    simp [h,kids_size C D]
  | outer v =>
    change (outerVecs f).count v = _
    rw [←hout.count_eq v,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
    have nd := ((U G u).nodup_toList).filter ((fun z => z==v) ∘ counts D)
    rw [←List.toFinset_card_of_nodup nd]
    apply congrArg Finset.card
    ext z
    simp only [List.mem_toFinset,List.mem_filter,Finset.mem_toList,Function.comp_apply,beq_iff_eq,mem_filter]
    constructor
    · rintro ⟨hz,hv⟩
      have hl := outer_live G u hz
      exact ⟨hl,(ink_outer C D z hl v).mpr ⟨hz,hv⟩⟩
    · exact fun h => (ink_outer C D z h.1 v).mp h.2

lemma aligned_of_vectors {f : Spec} (H : Good f) (hi : f.base.innerArcs=arcs G (B G u) (B G u))
    (hout : ((U G u).toList.map (counts D)).Perm (outerVecs f)) :
    ∃ e : Id f.base ≃ ↥(live G), Aligned D e := by
  obtain ⟨e,he⟩ := H35Label.equiv_of_populations (paint f) (fun z : ↥(live G) => ink C D z.val) (fiber_eq C D H hout)
  change ∀ z,ink C D (vertex G e z)=paint f z at he
  have out (x : Id f.base) : (tag f.base x).outer=true ↔ vertex G e x∈U G u := by
    rw [←painted_outer]
    simp [←he,ink_outer C D _ (v_mem G e x)]
  refine ⟨e,H.1,H.2.1,H.2.2.1,hi,?_,?_,?_,?_,out,?_,?_,?_⟩
  · intro x; rw [←painted_root,←he,ink_root]
  · intro x i; rw [←painted_arm,←he,ink_arm]
  · intro x i; rw [(H.2.2.2.2 x).2.1 i,←he,ink_child]
  · intro x; rw [←painted_child]
    constructor
    · rintro ⟨i,h⟩
      exact ((H35c.mem_nbr G).mp ((ink_child C D ..).mp ((he x).trans h))).1
    · intro hx
      exact ⟨childDir C D _ hx,(he x).symm.trans ((ink_child C D ..).mpr ((child_iff C D hx _).mp rfl))⟩
  · intro x hx
    exact ((ink_outer C D _ (v_mem G e x) _).mp ((he x).trans (painted_vector f x hx))).2.symm
  · intro x ds hx i; exact congrFun ((H.2.2.2.2 x).2.2 ds hx) i
  · exact fun x => (H.2.2.2.2 x).1

end H127A
