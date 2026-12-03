import H127Flex
import H127SigDefs
open Finset SimpleGraph
open private H35c.adj_active from H35_131c
namespace H127Signature
open H127 H127Edge H127Number H127Flex H35Gadgets

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def graphTag (u v l r z : V) : Tag :=
  ⟨(common G u z).card,(common G v z).card,decide (G.Adj l z),decide (G.Adj r z)⟩
def marked (u v z : V) : Prop :=
  z≠u ∧ z≠v ∧ ¬G.Adj u z ∧ ¬G.Adj v z ∧ 2≤(common G u z).card+(common G v z).card
instance (u v z : V) : Decidable (marked (G:=G) u v z) := by unfold marked; infer_instance
def multiplicity (u v l r : V) (t : Tag) :=
  ((live G).filter (fun z => marked (G:=G) u v z ∧ graphTag (G:=G) u v l r z=t)).card

variable {reg : Bool} {R : EdgeRoot G reg} {X : EdgeName R} {p : Frame}
lemma bit_limb (s : Bool) (i : {b // b∈tips reg s}) (z : V) :
    bit ((sideCell X z).get s) i.val=decide (G.Adj (limb X s i) z) := by
  apply Bool.eq_iff_iff.mpr
  simp [side_get,maskAt_mem,i.property]

lemma tag_correct (i : {b // b∈tips reg false}) (j : {b // b∈tips reg true})
    {z : V} (hz : corner R z) : cellTag i.val j.val (sideCell X z)=
      graphTag (G:=G) (R.pt false) (R.pt true) (limb X false i) (limb X true j) z := by
  have h0 := X.body_common hz false
  have h1 := X.body_common hz true
  have h2 := bit_limb (X:=X) false i z
  have h3 := bit_limb (X:=X) true j z
  change Tag.mk _ _ _ _=Tag.mk _ _ _ _
  congr 1

lemma is_marked {z : V} : corner R z ∧ (sideCell X z).marked=true ↔ marked (G:=G) (R.pt false) (R.pt true) z := by
  constructor
  · rintro ⟨hc,hm⟩
    refine ⟨hc.1,hc.2.1,fun h => R.body_not_first hc false ((mem_A G).mpr h),
      fun h => R.body_not_first hc true ((mem_A G).mpr h),?_⟩
    change decide (2≤bits ((sideCell X z).get false)+bits ((sideCell X z).get true))=true at hm
    rwa [X.body_common hc,X.body_common hc,decide_eq_true_eq] at hm
  · rintro ⟨h0,h1,ha,hb,hm⟩
    have hc : corner R z := ⟨h0,h1,fun h => ha ((mem_A G).mp (mem_erase.mp h).2),
      fun h => hb ((mem_A G).mp (mem_erase.mp h).2)⟩
    refine ⟨hc,?_⟩
    change decide (2≤bits ((sideCell X z).get false)+bits ((sideCell X z).get true))=true
    rwa [X.body_common hc,X.body_common hc,decide_eq_true_eq]

lemma counts_correct (M : Matches X p) (i : {b // b∈tips reg false}) (j : {b // b∈tips reg true}) (t : Tag) :
    (p.special.map (cellTag i j)).count t=multiplicity (G:=G) (R.pt false) (R.pt true)
        (limb X false i) (limb X true j) t := by
  rw [((M.special.map (cellTag i j)).count_eq t)]
  change ((((bodySet R).toList.map (sideCell X)).filter H127Edge.Cell.marked).map (cellTag i j)).count t=_
  rw [List.count_eq_countP,List.countP_map,List.countP_filter,List.countP_map,List.countP_eq_length_filter,
    ←List.toFinset_card_of_nodup ((bodySet R).nodup_toList.filter _)]
  apply congrArg Finset.card
  ext z
  simp only [List.mem_toFinset,List.mem_filter,mem_toList,bodySet,mem_filter,multiplicity,Function.comp_apply,
    Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨hz,hc⟩,ht,hm⟩
    exact ⟨hz,is_marked.mp ⟨hc,hm⟩,(tag_correct i j hc).symm.trans ht⟩
  · rintro ⟨hz,hm,ht⟩
    have ⟨hc,hm⟩ := (is_marked (X:=X)).mpr hm
    exact ⟨⟨hz,hc⟩,(tag_correct i j hc).trans ht,hm⟩

theorem square_words (C : EdgeCase G true) (openFrame : Fin NFrames → Bool)
    (hdr : ∀ k, Unsat (coverCNF k))
    (keep : ∀ (R : EdgeRoot G true) (k) (X : EdgeName R),Matches X (entry k) → openFrame k=true)
    {u v l r : V} (uv : G.Adj u v) (ul : G.Adj u l) (vr : G.Adj v r)
    (lr : G.Adj l r) (lv : l≠v) (ru : r≠u) :
    ∃ (k : Fin NFrames) (w : List Tag),openFrame k=true ∧ w∈words (entry k) ∧
      w.length=rootMarked G u v ∧ (entry k).edges.length=rootCross G u v ∧
      ∀ t,w.count t=multiplicity (G:=G) u v l r t := by
  let q := fun s : Bool => if s then v else u
  have hu := budgets130 G C.far C.deg C.edges C.size (H35c.adj_active G uv)
  have hv := budgets130 G C.far C.deg C.edges C.size (H35c.adj_active G uv.symm)
  have hl : l∈sideSet G q false := mem_erase.mpr ⟨lv,(mem_A G).mpr ul⟩
  have hr : r∈sideSet G q true := mem_erase.mpr ⟨ru,(mem_A G).mpr vr⟩
  let R : EdgeRoot G true := ⟨q,uv,by intro s; cases s <;> simp [q,hu.1,hv.1],
    by intro s; cases s; exact hu.2.1; exact hv.2.1,
    fun x hx _ => (budgets130 G C.far C.deg C.edges C.size hx).1,fun _ hn => (hn ⟨l,hl,r,hr,lr⟩).elim⟩
  obtain ⟨k,X,M⟩ := R.choose_frame C hdr
  let i := X.num false ⟨l,hl⟩
  let j := X.num true ⟨r,hr⟩
  have hi : limb X false i=l := congrArg Subtype.val ((X.num false).symm_apply_apply _)
  have hj : limb X true j=r := congrArg Subtype.val ((X.num true).symm_apply_apply _)
  have hc := (X.cross_iff i j).mpr (by simpa [hi,hj] using lr)
  have hx : (entry k).crosses i j=true := List.contains_iff_mem.mpr (M.core.mem_iff.mpr hc)
  refine ⟨k,(entry k).special.map (cellTag i j),keep R k X M,List.mem_flatMap.mpr
    ⟨i.val,List.mem_finRange _,List.mem_map.mpr ⟨j.val,List.mem_filter.mpr ⟨List.mem_finRange _,hx⟩,rfl⟩⟩,
    ?_,?_,fun t => ?_⟩
  · rw [List.length_map,M.special.length_eq,X.marked_eq]; rfl
  · rw [M.core.length_eq,X.core_size false]; rfl
  · change _=multiplicity (G:=G) (R.pt false) (R.pt true) l r t
    simpa only [hi,hj] using counts_correct M i j t
end H127Signature
#print axioms H127Signature.square_words
