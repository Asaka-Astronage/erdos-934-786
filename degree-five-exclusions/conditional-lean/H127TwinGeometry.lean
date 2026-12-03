import H127FiftyTwo

open Finset SimpleGraph
open scoped BigOperators
open private H35c.active_mem H35c.adj_active H35c.mem_nbr H35c.nbr H35c.near H35c.close_edges
  H35c.outer_spec H35c.outer H35c.cross from H35_131c
namespace H127
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

structure Roots where
  point : Bool → V
  clean : ∀ s, CleanRoot G (point s)
  far : ∀ s, point (!s) ∈ U G (point s)
  independent : ∀ s, arcs G (B G (point s)) (B G (point s))=0
  reps : ∀ s, ∀ x ∈ A G (point s), repeatsAt G x≤1

lemma outerFlip {u v : V} (hu : u ∈ live G) (hv : v ∈ U G u) : u ∈ U G v := by
  exact mem_filter.mpr ⟨hu,by rw [G.edist_comm]; exact (mem_filter.mp hv).2⟩

lemma chooseRoots (hf : Admissible G) (hd : ∀ x, G.degree x≤5) (hm : 127≤G.edgeFinset.card)
    (hm' : G.edgeFinset.card≤129) (hn : (live G).card=52) : Nonempty (Roots G) := by
  have ht := handshake G hd
  have hmin := minDegree127 G hf hd hm
  have hlow := lowCount G hd hmin (live G) (Subset.rfl)
  obtain ⟨u,hu⟩ := card_pos.mp (by change 0 < ((live G).filter (fun z => G.degree z=4)).card; omega)
  obtain ⟨huL,hu⟩ := mem_filter.mp hu
  obtain ⟨_,_,_,hA,_,hB⟩ := cleanTotals G hf hd hm hn hu
  have hpart := deficitPartition G huL
  have hB' : deficitOn G (B G u) ≤ 1 := by
    by_cases hh : G.edgeFinset.card≤128
    · exact (noInner127128 G hf hd hm hh hn hu).2
    · rw [lowSecondZero G hf hd (by omega) hn hu]; decide
  have hzero := fun (hh : 128 ≤ G.edgeFinset.card) => lowSecondZero G hf hd hh hn hu
  have hU := lowCount G hd hmin (U G u) (outer_live G u)
  obtain ⟨v,hv⟩ := card_pos.mp (by change 0 < ((U G u).filter (fun z => G.degree z=4)).card; by_cases h : 128≤G.edgeFinset.card <;> first | (have := hzero h; omega) | omega)
  obtain ⟨hvU,hv⟩ := mem_filter.mp hv
  let p : Bool → V := fun s => if s then v else u
  have hd4 (s : Bool) : G.degree (p s)=4 := by cases s <;> simp [p,hu,hv]
  refine ⟨⟨p,fun s => clean52 G hf hd hm hn (hd4 s),?_,?_,?_⟩⟩
  · intro s; cases s
    · exact hvU
    · exact outerFlip G huL hvU
  · intro s
    by_cases hh : G.edgeFinset.card≤128
    · exact (noInner127128 G hf hd hm hh hn (hd4 s)).1
    · exact noInner129 G hf hd (by omega) hn (hd4 s)
  · intro s x hx
    have he := (mem_A G).mp hx
    exact (repeatCap52 G hf hd hm hn (H35c.adj_active G he.symm)).2.2.1 _ (hd4 s) he.symm

variable {G} (R : Roots G)

lemma Roots.first_indep {s : Bool} {x y : V} (hx : x ∈ A G (R.point s)) (hy : y ∈ A G (R.point s)) : ¬G.Adj x y := by
  intro he
  have hz : y ∈ G.neighborFinset x := by simpa using he
  rw [((R.clean s).children x hx).2.2] at hz
  rcases mem_insert.mp hz with hh|hh
  · exact G.irrefl (hh ▸ (mem_A G).mp hy)
  · exact ((mem_B G).mp ((H35c.mem_nbr G).mp hh).1).2.1 ((mem_A G).mp hy)

lemma Roots.second_indep {s : Bool} {x y : V} (hx : x ∈ B G (R.point s)) (hy : y ∈ B G (R.point s)) : ¬G.Adj x y := by
  intro he
  have hy' : 0 < (nb G (B G (R.point s)) x).card := card_pos.mpr ⟨y,(H35c.mem_nbr G).mpr ⟨hy,he⟩⟩
  have h := single_le_sum (f:=fun w => (nb G (B G (R.point s)) w).card) (fun _ _ => Nat.zero_le _) hx
  change _ ≤ arcs G _ _ at h
  rw [R.independent s] at h
  omega

lemma Roots.opposite_arm {s : Bool} {x : V} (hx : x ∈ A G (R.point s)) :
    R.point (!s) ≠ x ∧ ¬G.Adj (R.point (!s)) x := by
  have h := H35c.outer_spec G (R.far s)
  refine ⟨fun e => h.2.1 (e ▸ (mem_A G).mp hx),fun hox => h.2.2 x ((mem_A G).mp hx) hox.symm⟩

lemma Roots.cross_layer {s : Bool} {x : V} (hx : x ∈ A G (R.point s)) :
    x ∈ B G (R.point (!s)) ↔ (nb G (A G (R.point (!s))) x).Nonempty := by
  have h := R.opposite_arm hx
  exact ⟨fun hy => ((mem_B G).mp hy).2.2,fun hy => (mem_B G).mpr ⟨h.1,h.2,hy⟩⟩

lemma Roots.cross_le {s : Bool} {x : V} (hx : x ∈ A G (R.point s)) :
    (nb G (A G (R.point (!s))) x).card≤1 := by
  by_cases h : (nb G (A G (R.point (!s))) x).Nonempty
  · exact ((R.clean (!s)).parent x ((R.cross_layer hx).mpr h)).le
  · simp [not_nonempty_iff_eq_empty.mp h]

lemma common_symm (x y : V) : common G x y = common G y x := by
  ext z; simp only [common,nb,H35c.mem_nbr,mem_A,and_comm]

lemma Roots.cell_second {s : Bool} {x y z : V} (hx : x ∈ A G (R.point s)) (hy : y ∈ A G (R.point (!s)))
    (hz : z ∈ common G x y) : z ∈ B G (R.point s) := by
  obtain ⟨hxz,hyz⟩ := (H35c.mem_nbr G).mp hz
  have hxz := (mem_A G).mp hxz
  have hz' : z ∈ G.neighborFinset x := by simpa using hxz
  rw [((R.clean s).children x hx).2.2] at hz'
  rcases mem_insert.mp hz' with e|h
  · have ho := R.opposite_arm hy
    simp only [Bool.not_not] at ho
    exact (ho.2 (e ▸ hyz.symm)).elim
  · exact ((H35c.mem_nbr G).mp h).1

lemma Roots.cell_empty_of_link {s : Bool} {x y : V} (hx : x ∈ A G (R.point s)) (hy : y ∈ A G (R.point (!s)))
    (hm : (nb G (A G (R.point (!s))) x).Nonempty) : common G x y=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have h := R.cell_second hy (by simpa using hx) ((common_symm (G:=G) x y) ▸ hz)
  exact R.second_indep ((R.cross_layer hx).mpr hm) h ((mem_A G).mp ((H35c.mem_nbr G).mp hz).1)

lemma Roots.cell_nonempty (hf : Admissible G) {s : Bool} {x y : V} (hx : x ∈ A G (R.point s))
    (hy : y ∈ A G (R.point (!s))) (hx0 : ¬(nb G (A G (R.point (!s))) x).Nonempty)
    (hy0 : ¬(nb G (A G (R.point s)) y).Nonempty) : (common G x y).Nonempty := by
  have heq := R.opposite_arm hx
  have heq' := R.opposite_arm hy
  simp only [Bool.not_not] at heq'
  have hxy : ¬G.Adj x y := fun h => hx0 ⟨y,(H35c.mem_nbr G).mpr ⟨hy,h⟩⟩
  have hn (u v : V) (h : u≠v) (ha : ¬G.Adj u v) (hc : ¬(common G u v).Nonempty) : ¬G.edist u v<3 := by
    intro he
    rcases H35c.near G he with e|h'|⟨w,hw,hw'⟩
    · exact h e
    · exact ha h'
    · exact hc ⟨w,(H35c.mem_nbr G).mpr ⟨(mem_A G).mpr hw,hw'.symm⟩⟩
  obtain ⟨a,ha,b,hb,h⟩ := H35c.close_edges G hf ((mem_A G).mp hx) ((mem_A G).mp hy)
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> subst a <;> subst b
  · exact (not_lt_of_ge (mem_filter.mp (R.far s)).2 h).elim
  · exact (hn _ _ heq'.1 heq'.2 hy0 h).elim
  · rw [G.edist_comm] at h
    exact (hn _ _ heq.1 heq.2 hx0 h).elim
  · have hne : x≠y := fun e => heq.2 (e ▸ (mem_A G).mp hy)
    by_contra hc
    exact hn _ _ hne hxy hc h

lemma Roots.cell_cap {s : Bool} {x y : V} (hx : x ∈ A G (R.point s))
    (hy : y ∈ A G (R.point (!s))) : (common G x y).card ≤ 2 := by
  by_cases link : (nb G (A G (R.point (!s))) x).Nonempty
  · simp [R.cell_empty_of_link hx hy link]
  by_contra! h
  have hyn : x≠y := fun he => (R.opposite_arm hx).2 (he ▸ (mem_A G).mp hy)
  have hyb : y ∈ B G x := (mem_B G).mpr ⟨hyn,fun h => link ⟨y,(H35c.mem_nbr G).mpr ⟨hy,h⟩⟩,
    card_pos.mp (by omega)⟩
  have hs := single_le_sum (f:=fun z => (common G x z).card-1) (fun _ _ => Nat.zero_le _) hyb
  rw [repeatSum] at hs
  have := R.reps s x hx
  omega

lemma Roots.double_unique {s : Bool} {x y z : V} (hx : x ∈ A G (R.point s))
    (hy : y ∈ A G (R.point (!s))) (hz : z ∈ A G (R.point (!s)))
    (hy2 : (common G x y).card=2) (hz2 : (common G x z).card=2) : y=z := by
  by_contra he
  have hB (v : V) (hv : v ∈ A G (R.point (!s))) (hc : (common G x v).card=2) : v ∈ B G x := by
    have hne : x≠v := fun e => (R.opposite_arm hx).2 (e ▸ (mem_A G).mp hv)
    have hna : ¬G.Adj x v := by
      intro h
      rw [R.cell_empty_of_link hx hv ⟨v,(H35c.mem_nbr G).mpr ⟨hv,h⟩⟩,card_empty] at hc
      omega
    exact (mem_B G).mpr ⟨hne,hna,card_pos.mp (by omega)⟩
  have hh := twinSum (fun v => (common G x v).card-1) (hB y hy hy2) (hB z hz hz2) he
  rw [repeatSum,hy2,hz2] at hh
  have := R.reps s x hx
  omega

end H127
#print axioms H127.chooseRoots
#print axioms H127.Roots.double_unique
