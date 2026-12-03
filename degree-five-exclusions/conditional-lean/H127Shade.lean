import H127Color
open Finset SimpleGraph
open private H35c.active_mem H35c.layers_cover H35c.mem_nbr H35c.nbr H35c.outer_second_disjoint H35c.outer_spec H35c.adj_active from H35_131c
namespace H127
open H127Twin

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {R : Roots G} (X : Arms R)

lemma Roots.root_not_second (R : Roots G) (s d : Bool) : R.point s ∉ B G (R.point d) := by
  intro h
  by_cases e : s=d
  · exact ((mem_B G).mp (e ▸ h)).1 rfl
  · have he : s=(!d) := by cases s <;> cases d <;> simp_all
    exact disjoint_left.mp (H35c.outer_second_disjoint G _) h (he ▸ R.far d)

lemma Arms.tip_adj (s d : Bool) (i j : Fin 4) :
    G.Adj (tip X s i) (tip X d j) ↔ s≠d ∧ i=j ∧ i.val<X.k := by
  cases s <;> cases d
  · simp [R.first_indep (s:=false) (X.arm false i).property (X.arm false j).property]
  · simpa using X.cross i j
  · rw [G.adj_comm,X.cross j i]
    grind
  · simp [R.first_indep (s:=true) (X.arm true i).property (X.arm true j).property]

lemma Arms.tip_second (s d : Bool) (i : Fin 4) : tip X d i ∈ B G (R.point s) ↔ d≠s ∧ i.val<X.k := by
  by_cases h : d=s
  · subst d
    simp only [ne_self_iff_false,false_and,iff_false]
    exact fun h => ((mem_B G).mp h).2.1 ((mem_A G).mp (X.arm s i).property)
  · have eq : s=(!d) := by cases d <;> cases s <;> simp_all
    rw [eq,R.cross_layer (X.arm d i).property,X.crossPos]
    simp

lemma Arms.second_shade (x : V) (s : Bool) : secondAt X.k (shade X x) s=true ↔ x ∈ B G (R.point s) := by
  cases he : shade X x with
  | root d => simp [secondAt,(X.shade_root x d).mp he,R.root_not_second]
  | spoke d i =>
    rw [(X.shade_spoke x d i).mp he,X.tip_second]
    simp [secondAt]
  | rest a b l =>
    obtain ⟨_,ha,hb,_⟩ := (X.shade_rest x a b l).mp he
    cases s <;> simp [secondAt,Color.parent,← ha,← hb,X.par_some]

lemma Arms.outer_shade (x : V) (hx : x∈live G) (s : Bool) :
    outsideAt X.k (shade X x) s=true ↔ x∈U G (R.point s) := by
  have hrt : (shade X x == .root s) = true ↔ x=R.point s := by simp [X.shade_root]
  have hxU : x∈U G (R.point s) ↔ x≠R.point s ∧ x∉A G (R.point s) ∧ x∉B G (R.point s) := by
    constructor
    · intro h
      have ht := H35c.outer_spec G h
      exact ⟨ht.1,fun ha => ht.2.1 ((mem_A G).mp ha),fun hb => disjoint_left.mp (H35c.outer_second_disjoint G _) hb h⟩
    · rintro ⟨hr,ha,hb⟩
      have hroot : R.point s ∈ live G := (H35c.active_mem G).mpr (by rw [(R.clean s).deg]; decide)
      have he : live G = _ := H35c.layers_cover G hroot
      have hh := hx
      rw [he] at hh
      simpa [hr,ha,hb] using hh
  rw [hxU]
  simp only [outsideAt,root,Bool.not_eq_true',Bool.eq_false_iff,Bool.or_eq_true_iff,hrt,X.first_shade,X.second_shade]
  simp only [ne_eq,Bool.or_eq_true_iff,hrt,X.first_shade,X.second_shade]
  tauto

def starEdge (k : Nat) (s : Bool) (i : Fin 4) : Color → Bool
  | .root d => d==s
  | .spoke d j => s != d && i==j && i.val<k
  | t@(.rest ..) => t.parent s == some i

lemma Arms.spoke_shade (x : V) (s : Bool) (i : Fin 4) :
    starEdge X.k s i (shade X x)=true ↔ G.Adj (tip X s i) x := by
  cases he : shade X x with
  | root d =>
    rw [(X.shade_root x d).mp he,G.adj_comm,← mem_A]
    simp only [starEdge,beq_iff_eq]
    constructor
    · rintro rfl; exact (X.arm d i).property
    · intro h
      by_contra hne
      have hx := R.opposite_arm (s:=s) (X.arm s i).property
      have hd : d = !s := by cases d <;> cases s <;> simp_all
      exact hx.2 ((mem_A G).mp (hd ▸ h))
  | spoke d j =>
    rw [(X.shade_spoke x d j).mp he,X.tip_adj]
    simp [starEdge,and_assoc]
  | rest a b l =>
    obtain ⟨ho,ha,hb,_⟩ := (X.shade_rest x a b l).mp he
    cases s <;> simp [starEdge,Color.parent,← ha,← hb,X.rest_adj ho]

lemma Arms.branch_shade (x : V) (s : Bool) (i : Fin 4) :
    inBranch X.k (shade X x) s i = true ↔ x ∈ nb G (B G (R.point s)) (tip X s i) := by
  simp only [nb,H35c.mem_nbr,← X.second_shade,← X.spoke_shade]
  cases he : shade X x with
  | root d => simp [inBranch,secondAt]
  | spoke d j =>
    simp only [inBranch,secondAt,starEdge,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq]
    grind
  | rest a b l =>
    cases s <;> cases a <;> cases b <;> simp [inBranch,secondAt,starEdge,Color.parent]

lemma Arms.low_shade (x : V) : (shade X x).low=true ↔ G.degree x=4 := by
  cases he : shade X x with
  | root d => rw [(X.shade_root x d).mp he,(R.clean d).deg]; simp [Color.low]
  | spoke d i =>
    rw [(X.shade_spoke x d i).mp he,((R.clean d).children _ (X.arm d i).property).2.1]
    simp [Color.low]
  | rest a b l =>
    obtain ⟨_,_,_,hc⟩ := (X.shade_rest x a b l).mp he
    simp [Color.low,← hc]

lemma Arms.shared_shade {x : V} {i j : Fin 4} : (∃ l, shade X x=.rest (some i) (some j) l) ↔
    x ∈ common G (tip X false i) (tip X true j) := by
  constructor
  · rintro ⟨l,h⟩
    obtain ⟨ho,hi,hj,_⟩ := (X.shade_rest ..).mp h
    exact (H35c.mem_nbr G).mpr ⟨(mem_A G).mpr ((X.rest_adj ho false i).mp hi),(X.rest_adj ho true j).mp hj⟩
  · intro h
    have ho := X.rest_of_cell h
    obtain ⟨hi,hj⟩ := (H35c.mem_nbr G).mp h
    exact ⟨_,(X.shade_rest ..).mpr ⟨ho,(X.rest_adj ho false i).mpr ((mem_A G).mp hi),(X.rest_adj ho true j).mpr hj,rfl⟩⟩

end H127
