import H127EdgeSelect
open Finset SimpleGraph
open private H35c.outer_second_disjoint H35c.layers_cover H35c.outer_spec H35c.close_edges H35c.mem_nbr from H35_131c
namespace H127
open H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {reg : Bool} {R : EdgeRoot G reg} (X : EdgeName R)

lemma EdgeRoot.pt_first (R : EdgeRoot G reg) (d s : Bool) : R.pt d∈A G (R.pt s) ↔ d≠s := by
  cases s <;> cases d <;> simp [mem_A,R.joins,R.joins.symm]
lemma EdgeRoot.limb_first {d : Bool} {x : V} (h : x∈sideSet G R.pt d) (s : Bool) :
    x∈A G (R.pt s) ↔ d=s := by
  by_cases he : d=s
  · subst d; simp [(mem_erase.mp h).2]
  · have hd : s=(!d) := by cases s <;> cases d <;> simp_all
    subst s; simp [he,R.half_disjoint h]

lemma EdgeName.first_tint (s : Bool) (x : V) : firstAt (tint X x) s=true ↔ x∈A G (R.pt s) := by
  cases hh : tint X x with
  | root d => rw [(X.tint_root ..).mp hh,R.pt_first]; simp [firstAt]
  | arm d i => obtain ⟨hd,_⟩ := (X.tint_arm ..).mp hh; simp [firstAt,R.limb_first hd]
  | rest c => exact iff_of_false (by simp [firstAt]) (R.body_not_first ((tint_rest ..).mp hh).1 s)

lemma EdgeName.second_tint (s : Bool) (x : V) : secondAt (tint X x) s=true ↔ x∈B G (R.pt s) := by
  cases hh : tint X x with
  | root d =>
    rw [(X.tint_root ..).mp hh]
    apply iff_of_false (by simp [secondAt])
    intro h
    by_cases e : d=s
    · exact (mem_B G).mp h |>.1 (congrArg R.pt e.symm)
    · exact (mem_B G).mp h |>.2.1 ((mem_A G).mp ((R.pt_first d s).mpr e))
  | arm d i =>
    obtain ⟨hd,_⟩ := (X.tint_arm ..).mp hh
    simp only [secondAt,bne_iff_ne]
    constructor
    · intro hn
      have hh : d=(!s) := by cases d <;> cases s <;> simp_all
      rw [X.second_set s]
      exact mem_union_left _ (hh ▸ hd)
    · rintro hb rfl
      exact (mem_B G).mp hb |>.2.1 ((mem_A G).mp (mem_erase.mp hd).2)
  | rest c =>
    obtain ⟨hc,rfl⟩ := (tint_rest ..).mp hh
    simp only [secondAt,side_get,bne_iff_ne,X.mask_second s hc]

lemma last_truth : ∀ (c : Label) (s : Bool), lastAt c s=true ↔
    c≠.root s ∧ firstAt c s≠true ∧ secondAt c s≠true := by decide +kernel
lemma EdgeName.last_tint (s : Bool) {x : V} (hx : x∈live G) : lastAt (tint X x) s=true ↔ x∈U G (R.pt s) := by
  simp only [last_truth,ne_eq,X.tint_root,X.first_tint,X.second_tint]
  constructor
  · rintro ⟨hn,ha,hb⟩
    have hh := hx
    have hc : live G = insert (R.pt s) ((A G (R.pt s) ∪ B G (R.pt s)) ∪ U G (R.pt s)) := H35c.layers_cover G (R.pt_live s)
    rw [hc] at hh
    simpa [hn,ha,hb] using hh
  · intro hu
    exact ⟨(H35c.outer_spec G hu).1,fun h => (H35c.outer_spec G hu).2.1 ((mem_A G).mp h),
      fun h => disjoint_left.mp (H35c.outer_second_disjoint G _) h hu⟩

lemma EdgeName.arm_graph {p : Frame} (M : Matches X p) (s : Bool) (i : {j // j∈tips reg s}) (y : V) :
    armEdge p s i.val (tint X y)=true ↔ G.Adj (limb X s i) y := by
  have cross (a : {j // j∈tips reg false}) (b : {j // j∈tips reg true}) :
      p.crosses a.val b.val=true ↔ G.Adj (limb X false a) (limb X true b) := by
    rw [←X.cross_iff]; exact List.contains_iff_mem.trans M.core.mem_iff
  cases ht : tint X y with
  | root d =>
    rw [(X.tint_root ..).mp ht,G.adj_comm,←mem_A]
    simp [armEdge,R.limb_first (limb_mem X s i)]
  | arm d j =>
    obtain ⟨hj,rfl⟩ := X.is_limb ht
    have independent (s) (i j : {i // i∈tips reg s}) : ¬G.Adj (limb X s i) (limb X s j) :=
      neighbors_indep G (R.ind s) (mem_erase.mp (limb_mem X s i)).2 (mem_erase.mp (limb_mem X s j)).2
    cases s <;> cases d <;> simp [armEdge,independent,G.adj_comm (limb X true _) (limb X false _)]
    · exact cross i ⟨j,hj⟩
    · exact cross ⟨j,hj⟩ i
  | rest c =>
    obtain ⟨_,rfl⟩ := (tint_rest ..).mp ht
    simp only [armEdge,side_get,maskAt_mem]
    exact ⟨fun ⟨_,he⟩ => he,fun he => ⟨i.property,he⟩⟩

lemma EdgeName.zero_graph (C : EdgeCase G reg) {x y : V} (hx : x∈live G) (hy : y∈live G)
    (h0 : tint X x=.rest (0,0)) (h1 : tint X y=.rest (0,0)) : ¬G.Adj x y := by
  intro he
  have out {z : V} (h : z∈live G) (hz : tint X z=.rest (0,0)) (s : Bool) : z∈U G (R.pt s) :=
    (X.last_tint s h).mp (by rw [hz]; cases s <;> decide)
  obtain ⟨a,ha,b,hb,near⟩ := H35c.close_edges G C.far R.joins he
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (not_lt_of_ge (mem_filter.mp (out hx h0 false)).2) near
  · exact (not_lt_of_ge (mem_filter.mp (out hy h1 false)).2) near
  · exact (not_lt_of_ge (mem_filter.mp (out hx h0 true)).2) near
  · exact (not_lt_of_ge (mem_filter.mp (out hy h1 true)).2) near

lemma EdgeName.fixed_graph (C : EdgeCase G reg) {p : Frame} (M : Matches X p) {x y : V} (hx : x∈live G) (hy : y∈live G)
    {b : Bool} (hb : allowed p (tint X x) (tint X y)=some b) : decide (G.Adj x y)=b := by
  have root {u v : V} {s : Bool} (hh : tint X u=.root s) : decide (G.Adj u v)= firstAt (tint X v) s := by
    rw [(X.tint_root ..).mp hh]; apply Bool.eq_iff_iff.mpr; simp [X.first_tint,mem_A]
  have arm {u v : V} {s : Bool} {i : Branch} (hh : tint X u=.arm s i) :
      decide (G.Adj u v)=armEdge p s i (tint X v) := by
    obtain ⟨hi,rfl⟩ := X.is_limb hh
    apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]; exact (X.arm_graph M s ⟨i,hi⟩ v).symm
  cases h0 : tint X x with
  | root s => rw [h0] at hb; exact (root h0).trans (Option.some.inj hb)
  | arm s i =>
    cases h1 : tint X y with
    | root d =>
      rw [h0,h1] at hb
      simp only [G.adj_comm x y]
      exact (root h1).trans (h0 ▸ Option.some.inj hb)
    | arm d j =>
      rw [h0,h1] at hb; exact (arm h0).trans (h1 ▸ Option.some.inj hb)
    | rest c =>
      rw [h0,h1] at hb; exact (arm h0).trans (h1 ▸ Option.some.inj hb)
  | rest a =>
    cases h1 : tint X y with
    | root d =>
      rw [h0,h1] at hb; simp only [G.adj_comm x y]; exact (root h1).trans (h0 ▸ Option.some.inj hb)
    | arm d j =>
      rw [h0,h1] at hb; simp only [G.adj_comm x y]; exact (arm h1).trans (h0 ▸ Option.some.inj hb)
    | rest b' =>
      rw [h0,h1] at hb
      simp only [allowed] at hb
      split at hb
      next hh =>
        obtain rfl := Option.some.inj hb
        apply decide_eq_false
        simp only [Bool.or_eq_true_iff,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at hh
        rcases hh with ⟨rfl,rfl⟩|⟨hr,s,_,i,_,hax,hby⟩
        · exact X.zero_graph C hx hy h0 h1
        · have heq := ((tint_rest ..).mp h0).2
          have heq' := ((tint_rest ..).mp h1).2
          rw [←heq,side_get] at hax; rw [←heq',side_get] at hby
          obtain ⟨_,hax⟩ := (maskAt_mem X s x i).mp hax
          obtain ⟨_,hby⟩ := (maskAt_mem X s y i).mp hby
          exact C.triangle (M.reg_eq ▸ hr) hax hby
      next => contradiction

lemma EdgeName.first_arc (C : EdgeCase G reg) {p : Frame} (M : Matches X p) {s : Bool} {x y : V}
    (hx : x∈A G (R.pt s)) (hy : y∈live G) :
    (allowed p (tint X x) (tint X y)).getD false=decide (G.Adj x y) := by
  cases hh : allowed p (tint X x) (tint X y) with
  | some b => exact (X.fixed_graph C M (first_live G _ hx) hy hh).symm
  | none =>
    have h := (X.first_tint s x).mpr hx
    cases hx' : tint X x <;> cases hy' : tint X y <;> simp [hx',hy',allowed,firstAt] at h hh

end H127
