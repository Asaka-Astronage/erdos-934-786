import H127Tight

open Finset SimpleGraph
open scoped BigOperators
open private H35c.active_mem H35c.adj_active H35c.mem_nbr H35c.nbr H35c.firstLayer H35c.secondLayer
  H35c.outer_spec H35c.outer_second_disjoint H35c.outer_neighbor H35c.layers_cover H35c.outer_degree
  H35c.directions H35c.near H35c.close_edges H35c.cover_card H35c.cross from H35_131c
namespace H127
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def missed (u x : V) :=
  (A G u \ dirs G u x).biUnion (fun i => H35c.branch G u i)

def quiet (u x : V) := ∀ z ∈ nb G (B G u) x, ∀ p ∈ B G u, ¬ G.Adj p z

lemma missed_card {u x : V} (R : CleanRoot G u) :
    (missed G u x).card = 4*(4-directionCount G u x) := by
  unfold missed
  rw [card_biUnion]
  · unfold H35c.branch
    rw [sum_congr rfl (fun i hi => (R.children i (mem_sdiff.mp hi).1).1)]
    simp [card_sdiff_of_subset (H35c.dir_subset G u x),show (A G u).card=4 from R.deg,directionCount,Nat.mul_comm]
  · intro i hi j hj hne
    refine disjoint_left.mpr fun z hz hz' => hne ?_
    obtain ⟨hzB,hiz⟩ := (H35c.mem_nbr G).mp hz
    obtain ⟨_,hjz⟩ := (H35c.mem_nbr G).mp hz'
    exact card_le_one.mp (R.parent z hzB).le _ ((H35c.mem_nbr G).mpr ⟨(mem_sdiff.mp hi).1,hiz.symm⟩)
      _ ((H35c.mem_nbr G).mpr ⟨(mem_sdiff.mp hj).1,hjz.symm⟩)

lemma missed_sub (u x : V) : missed G u x ⊆ B G u := by
  intro p hp
  obtain ⟨_,_,hp⟩ := mem_biUnion.mp hp
  exact ((H35c.mem_nbr G).mp hp).1

lemma parent_not_missed {u x z : V} (hz : z ∈ nb G (B G u) x) : z ∉ missed G u x := by
  intro h
  obtain ⟨i,hi,hip⟩ := mem_biUnion.mp h
  exact (mem_sdiff.mp hi).2 (H35c.in_dir G (mem_sdiff.mp hi).1 ((H35c.mem_nbr G).mp hz).1
    ((H35c.mem_nbr G).mp hip).2 ((H35c.mem_nbr G).mp hz).2)

/-- Compare ip and zx simultaneously for every child p of a missing direction.
Only the parents of x need to have no second-layer neighbors. -/
lemma missingCover (hf : Admissible G) {u x z : V} (R : CleanRoot G u)
    (hx : x ∈ U G u) (hzx : z ∈ nb G (B G u) x) (hq : quiet G u x) :
    missed G u x ⊆ (((nb G (U G u) z).erase x) ∪ nb G (U G u) x).biUnion
      (fun w => nb G (missed G u x) w) := by
  obtain ⟨hz,hxz⟩ := (H35c.mem_nbr G).mp hzx
  intro p hpm
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hpm
  obtain ⟨hi,hmiss⟩ := mem_sdiff.mp hi
  obtain ⟨hpB,hip⟩ := (H35c.mem_nbr G).mp hp
  have hui := (mem_A G).mp hi
  have hni : ¬G.Adj i z := fun h => hmiss (H35c.in_dir G hi hz h hxz)
  have hpx : ¬G.Adj p x := fun h => hmiss (H35c.in_dir G hi hpB hip h.symm)
  have first_n {w : V} (hw : G.Adj i w) : w=u ∨ w ∈ H35c.branch G u i := by
    have hh : w ∈ G.neighborFinset i := by simpa using hw
    rw [(R.children i hi).2.2] at hh
    exact mem_insert.mp hh
  have farz (hn : G.edist i z < 3) : False := by
    rcases H35c.near G hn with e | h | ⟨w,hiw,hwz⟩
    · exact ((mem_B G).mp hz).2.1 (e ▸ hui)
    · exact hni h
    · rcases first_n hiw with rfl | hw
      · exact ((mem_B G).mp hz).2.1 hwz
      · exact hq z hzx w ((H35c.mem_nbr G).mp hw).1 hwz
  have farx (hn : G.edist i x < 3) : False := by
    rcases H35c.near G hn with e | h | ⟨w,hiw,hwx⟩
    · exact (H35c.outer_spec G hx).2.1 (e ▸ hui)
    · exact (H35c.outer_spec G hx).2.2 i hui h
    · rcases first_n hiw with rfl | hw
      · exact (H35c.outer_spec G hx).2.1 hwx
      · exact hmiss (H35c.in_dir G hi ((H35c.mem_nbr G).mp hw).1 hiw hwx.symm)
  have via {w : V} (hw : w ∈ (nb G (U G u) z).erase x ∪ nb G (U G u) x) (hwp : G.Adj w p) :
      p ∈ ((nb G (U G u) z).erase x ∪ nb G (U G u) x).biUnion (fun y => nb G (missed G u x) y) :=
    mem_biUnion.mpr ⟨w,hw,(H35c.mem_nbr G).mpr ⟨hpm,hwp⟩⟩
  obtain ⟨a,ha,b,hb,hn⟩ := H35c.close_edges G hf hip hxz.symm
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> subst a <;> subst b
  · exact (farz hn).elim
  · exact (farx hn).elim
  · rcases H35c.near G hn with e|h|⟨w,hpw,hwz⟩
    · exact (hni (e ▸ hip)).elim
    · exact (hq z hzx p hpB h).elim
    · have hw := H35c.adj_active G hwz
      rw [H35c.layers_cover G (H35c.adj_active G hui)] at hw
      rcases mem_insert.mp hw with rfl|hw
      · exact (((mem_B G).mp hz).2.1 hwz).elim
      rcases mem_union.mp hw with hw|hw
      · rcases mem_union.mp hw with hw|hw
        · have e := card_le_one.mp (R.parent p hpB).le i ((H35c.mem_nbr G).mpr ⟨hi,hip.symm⟩)
              w ((H35c.mem_nbr G).mpr ⟨hw,hpw⟩)
          exact (hni (e ▸ hwz)).elim
        · exact (hq z hzx w hw hwz).elim
      · exact via (mem_union_left _ (mem_erase.mpr ⟨fun e => hpx (e ▸ hpw),
            (H35c.mem_nbr G).mpr ⟨hw,hwz.symm⟩⟩)) hpw.symm
  · rcases H35c.near G hn with e|h|⟨w,hpw,hwx⟩
    · exact (disjoint_left.mp (H35c.outer_second_disjoint G u) hpB (e ▸ hx)).elim
    · exact (hpx h).elim
    · rcases H35c.outer_neighbor G hx hwx.symm with hw|hw
      · exact (hq w ((H35c.mem_nbr G).mpr ⟨hw,hwx.symm⟩) p hpB hpw).elim
      · exact via (mem_union_right _ ((H35c.mem_nbr G).mpr ⟨hw,hwx.symm⟩)) hpw.symm

lemma quietLowImpossible (hf : Admissible G) (hd : ∀ v, G.degree v≤5) {u x : V}
    (R : CleanRoot G u) (hx : x ∈ U G u) (h4 : G.degree x=4) (h2 : parents G u x=2)
    (hall : ∀ y ∈ U G u, parents G u y ≤ 2) (hq : quiet G u x) : False := by
  obtain ⟨z,hz⟩ := card_pos.mp (by change 0 < parents G u x; omega)
  obtain ⟨hzB,hxz⟩ := (H35c.mem_nbr G).mp hz
  let D := missed G u x
  let S := (nb G (U G u) z).erase x
  let T := nb G (U G u) x
  let F := fun w => nb G D w
  have hset := missingCover G hf R hx hz hq
  have hs (y : V) (hy : y ∈ S) : (F y).card ≤ 1 := by
    obtain ⟨_,hy⟩ := mem_erase.mp hy
    obtain ⟨hyU,hzy⟩ := (H35c.mem_nbr G).mp hy
    have hsub : insert z (F y) ⊆ nb G (B G u) y := by
      apply insert_subset
      · exact (H35c.mem_nbr G).mpr ⟨hzB,hzy.symm⟩
      · intro p hp
        obtain ⟨hp,hyp⟩ := (H35c.mem_nbr G).mp hp
        exact (H35c.mem_nbr G).mpr ⟨missed_sub G u x hp,hyp⟩
    have hz' : z ∉ F y := fun h => parent_not_missed G hz ((H35c.mem_nbr G).mp h).1
    have := card_le_card hsub
    rw [card_insert_of_notMem hz'] at this
    have hb := hall y hyU
    change (F y).card+1 ≤ parents G u y at this
    omega
  have ht (y : V) (hy : y ∈ T) : (F y).card ≤ 2 := by
    apply le_trans (card_le_card (t:=nb G (B G u) y) ?_) (hall y ((H35c.mem_nbr G).mp hy).1)
    intro p hp
    obtain ⟨hp,hyp⟩ := (H35c.mem_nbr G).mp hp
    exact (H35c.mem_nbr G).mpr ⟨missed_sub G u x hp,hyp⟩
  change D ⊆ (S ∪ T).biUnion F at hset
  rw [union_biUnion] at hset
  have hcount := (card_le_card hset).trans (card_union_le _ _)
  have hS := H35c.cover_card S F 1 hs
  have hT := H35c.cover_card T F 2 ht
  have hD := missed_card G (x:=x) R
  have hdir := directions_le G R x
  have hTC := H35c.outer_degree G hx
  change parents G u x + T.card = G.degree x at hTC
  have hSC : S.card ≤ 3 := by
    have h1 : (nb G (U G u) z).card + 1 ≤ G.degree z := by
      obtain ⟨i,hi⟩ := card_pos.mp (by rw [R.parent z hzB]; decide)
      obtain ⟨hi,hzi⟩ := (H35c.mem_nbr G).mp hi
      have hsub : insert i (nb G (U G u) z) ⊆ G.neighborFinset z := by
        apply insert_subset
        · simpa using hzi
        · intro y hy; simpa using ((H35c.mem_nbr G).mp hy).2
      have hn : i ∉ nb G (U G u) z := fun h => disjoint_left.mp (layerDisjoint G u) hi ((H35c.mem_nbr G).mp h).1
      simpa [card_insert_of_notMem hn] using card_le_card hsub
    have hl := hd z
    change ((nb G (U G u) z).erase x).card ≤ 3
    rw [card_erase_of_mem ((H35c.mem_nbr G).mpr ⟨hx,hxz.symm⟩)]
    change (nb G (U G u) z).card - 1 ≤ 3
    omega
  change D.card = _ at hD
  omega

end H127
#print axioms H127.quietLowImpossible
