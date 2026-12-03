import H35Exceptional
import H35Numbering

namespace H35FreeGraph
open H35 H35Chart H35Enum Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

def leaves (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :=
  (outer G u).filter (fun x => (nbr G (level G u 1) x).Nonempty)
def rest (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) := level G u 4 \ leaves G u
def mate (G : SimpleGraph V) [DecidableRel G.Adj] (u x : V) : V :=
  if h : (nbr G (outer G u) x).card=1 then (card_eq_one.mp h).choose else u
def satellites (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :=
  (rest G u).filter (fun x => a G u (mate G u x)≠4)
def joined (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :=
  (rest G u).filter (fun x => a G u (mate G u x)=4)

def lone (S : Finset (Fin 5)) : Fin 5 := if h : S.card=1 then (card_eq_one.mp h).choose else 0
def missing (F : Frame G u) (x : V) := lone (univ \ F.dirset x)
def centerDir (F : Frame G u) (x : V) := lone (F.dirset x)
def satCode (F : Frame G u) (x : V) := 20*(missing F x).val + F.tag (mate G u x)

theorem lone_eq {S : Finset (Fin 5)} (h : S.card=1) : S={lone S} := by
  simp only [lone,dif_pos h]; exact (card_eq_one.mp h).choose_spec

structure Geometry (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Prop where
  hb : B G u=0
  root_degree : G.degree u=5
  histogram :
    (I G u=2 ∧ nj G u 1=0 ∧ ((nj G u 4=0 ∧ nj G u 5=1) ∨
      (nj G u 4=1 ∧ nj G u 5=0) ∨ (nj G u 4=2 ∧ nj G u 5=0))) ∨
    (I G u=1 ∧ ((nj G u 1=0 ∧ nj G u 4=2 ∧ nj G u 5=1) ∨
      (nj G u 1=0 ∧ nj G u 4=0 ∧ nj G u 5=2) ∨ (nj G u 1=1 ∧ nj G u 4=4 ∧ nj G u 5=0) ∨
      (nj G u 1=1 ∧ nj G u 4=5 ∧ nj G u 5=0)))
  nonzero : ∀ x∈outer G u,1≤a G u x
  degree : ∀ x∈outer G u,a G u x+b G u x=5
  distinct_dirs : ∀ x∈outer G u, duplicates G u x=0
  cover : ∀ x∈outer G u, ∀ y∈outer G u,G.Adj x y → 5≤a G u x+a G u y
  coverDirs : ∀ (F : Frame G u), ∀ x∈outer G u, ∀ y∈outer G u,G.Adj x y → F.dirset x ∪ F.dirset y=univ

theorem geometry_of_root (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135)
    (hB : ∀v,B G v=0) (hu : G.degree u=5) (hi : I G u=1 ∨ I G u=2) (hmax : ∀v,I G v≤I G u) : Geometry G u := by
  have hh := free_max_histograms G hf hd hm hB hu hmax
  refine ⟨hB _,hu,hi.elim (fun h => Or.inr ⟨h,hh.2 h⟩) (fun h => Or.inl ⟨h,hh.1 h⟩),
    fun _ hx => outer_has_parent G hf hd hm hu hx, fun _ hx => ab_eq G hf hd hm hx,?_,?_,
    (fun F _ hx _ hy => F.union_dirs hf hx hy)⟩
  · intro x hx
    simp [duplicates,weight_of_B_zero G (hB u),free_directions_card G hf hd hm hB hx,a]
  · intro x hx y hy he
    simpa [weight_of_B_zero G (hB u)] using weight_cover G hf hu hx hy he

namespace Geometry
variable (H : Geometry G u)
include H

theorem small : nj G u 1≤1 ∧ nj G u 4-4*nj G u 1≤2 := by have := H.histogram; omega
theorem dir_card (F : Frame G u) {x : V} (hx : x∈outer G u) : (F.dirset x).card=a G u x := by
  have h := F.dir_size H.hb x
  rw [H.distinct_dirs _ hx,Nat.add_zero] at h
  exact h

theorem four_mate {x : V} (hx : x∈level G u 4) :
    nbr G (outer G u) x={mate G u x} := by
  obtain ⟨hxu,ha⟩ := mem_filter.mp hx
  have hh := H.degree x hxu
  have hcard : (nbr G (outer G u) x).card=1 := (show b G u x=1 by omega)
  simp only [mate,dif_pos hcard]; exact (card_eq_one.mp hcard).choose_spec

theorem mate_adj {x : V} (hx : x∈level G u 4) : mate G u x∈outer G u ∧ G.Adj x (mate G u x) :=
  (mem_nbr G).mp ((H.four_mate hx) ▸ mem_singleton_self _)

theorem neighbor_mate {x y : V} (hx : x∈level G u 4) (hy : y∈outer G u) (he : G.Adj x y) : y=mate G u x := by
  have h := (mem_nbr G).mpr ⟨hy,he⟩
  rwa [H.four_mate hx,mem_singleton] at h

theorem five_isolated {x y : V} (hx : x∈level G u 5) (hy : y∈outer G u) : ¬G.Adj x y := by
  intro he
  have hh := H.degree x (mem_filter.mp hx).1
  have ha := (mem_filter.mp hx).2
  have hp : 0<b G u x := card_pos.mpr ⟨y,(mem_nbr G).mpr ⟨hy,he⟩⟩
  omega

theorem center_neighbors {x y : V} (hx : x∈level G u 1) (hy : y∈outer G u) (he : G.Adj x y) : y∈level G u 4 := by
  have h := H.cover _ (mem_filter.mp hx).1 _ hy he
  have ha := (mem_filter.mp hx).2
  have hn := H.degree _ hy
  have hpos : 0<b G u y := card_pos.mpr ⟨x,(mem_nbr G).mpr ⟨(mem_filter.mp hx).1,he.symm⟩⟩
  exact mem_filter.mpr ⟨hy,by omega⟩

theorem leaf_four : leaves G u ⊆ level G u 4 := by
  intro y hy
  obtain ⟨hy,⟨c,hc⟩⟩ := mem_filter.mp hy
  obtain ⟨hc,he⟩ := (mem_nbr G).mp hc
  exact H.center_neighbors hc hy he.symm

theorem leaf_count : (leaves G u).card=4*nj G u 1 := by
  have hc := H.small.1
  by_cases hz : nj G u 1=0
  · have he := card_eq_zero.mp hz
    simp [leaves,he,hz,nbr]
  · obtain ⟨c,he⟩ := card_eq_one.mp (show nj G u 1=1 by omega)
    have hh : leaves G u=nbr G (outer G u) c := by
      ext x
      simp only [leaves,he,nbr,mem_filter,Finset.Nonempty,mem_singleton]
      constructor
      · rintro ⟨hx,y,rfl,h⟩; exact ⟨hx,h.symm⟩
      · rintro ⟨hx,h⟩; exact ⟨hx,c,rfl,h.symm⟩
    have ha := mem_filter.mp (he ▸ mem_singleton_self c : c∈level G u 1)
    have hdeg := H.degree c ha.1
    rw [hh]
    change b G u c=_
    omega

theorem remaining : (rest G u).card=nj G u 4-4*nj G u 1 := by
  rw [rest,card_sdiff_of_subset H.leaf_four,H.leaf_count]; rfl

theorem sat_neighbor {x : V} (hx : x∈satellites G u) :
    a G u (mate G u x)=2 ∨ a G u (mate G u x)=3 := by
  obtain ⟨hr,h4⟩ := mem_filter.mp hx
  obtain ⟨hx4,hl⟩ := mem_sdiff.mp hr
  obtain ⟨hy,he⟩ := H.mate_adj hx4
  have hmin := H.nonzero _ hy
  have hmax := H.degree _ hy
  have hpos : 0<b G u (mate G u x) := card_pos.mpr ⟨x,(mem_nbr G).mpr ⟨(mem_filter.mp hx4).1,he.symm⟩⟩
  have h1 : a G u (mate G u x)≠1 := fun h => hl (mem_filter.mpr ⟨(mem_filter.mp hx4).1,
    ⟨_,(mem_nbr G).mpr ⟨mem_filter.mpr ⟨hy,h⟩,he⟩⟩⟩)
  omega

theorem joined_pair {x : V} (hx : x∈joined G u) :
    let y := mate G u x
    x≠y ∧ joined G u={x,y} ∧ rest G u={x,y} ∧ mate G u y=x := by
  let y := mate G u x
  obtain ⟨hr,ha⟩ := mem_filter.mp hx
  obtain ⟨hx4,hnl⟩ := mem_sdiff.mp hr
  obtain ⟨hyu,he⟩ := H.mate_adj hx4
  have hy4 : y∈level G u 4 := mem_filter.mpr ⟨hyu,ha⟩
  have hm : mate G u y=x := (H.neighbor_mate hy4 (mem_filter.mp hx4).1 he.symm).symm
  have hr' : y∈rest G u := by
    apply mem_sdiff.mpr
    refine ⟨hy4,?_⟩
    intro h
    obtain ⟨c,hc⟩ := (mem_filter.mp h).2
    obtain ⟨hc,hec⟩ := (mem_nbr G).mp hc
    have hh := H.neighbor_mate hy4 (mem_filter.mp hc).1 hec
    have hat := (mem_filter.mp hx4).2
    rw [hm] at hh
    have hac := (mem_filter.mp hc).2
    rw [hh] at hac
    omega
  have hjy : y ∈ joined G u := mem_filter.mpr ⟨hr',hm ▸ (mem_filter.mp hx4).2⟩
  have hsub : ({x,y} : Finset V) ⊆ joined G u := insert_subset hx (singleton_subset_iff.mpr hjy)
  have hle : (rest G u).card≤2 := H.remaining ▸ H.small.2
  have hsub' : joined G u ⊆ rest G u := filter_subset _ _
  have hEq : rest G u={x,y} := (eq_of_subset_of_card_le (hsub.trans hsub') (by rw [card_pair (show x≠y from he.ne)]; exact hle)).symm
  exact ⟨he.ne,(eq_of_subset_of_card_le hsub (by rw [← hEq]; exact card_le_card hsub')).symm,hEq,hm⟩

theorem missing_set (F : Frame G u) {x : V} (hx : x∈level G u 4) :
    F.dirset x=univ\{missing F x} := by
  have hh := H.dir_card F (mem_filter.mp hx).1
  have h4 := (mem_filter.mp hx).2
  have hsz : (univ\F.dirset x).card=1 := by simp [card_sdiff_of_subset,hh,h4]
  have he := lone_eq hsz
  change univ\F.dirset x={missing F x} at he
  rw [← he]; simp

theorem sat_code_valid (F : Frame G u) {x : V} (hx : x∈satellites G u) :
    satCode F x∈H35Free.sourceSats := by
  have hx4 := (mem_sdiff.mp (mem_filter.mp hx).1).1
  obtain ⟨hy,he⟩ := H.mate_adj hx4
  have ha := H.sat_neighbor hx
  have ht := F.tag_ordinary H.hb ha (H.distinct_dirs _ hy)
  have hc := H.coverDirs F _ (mem_filter.mp hx4).1 _ hy he
  rw [H.missing_set F hx4,ht.2.1] at hc
  let m := missing F x
  let t := F.tag (mate G u x)
  have hm : m∈Frame.maskTag t := by
    have hh : m∈(univ\{m})∪Frame.maskTag t := by change (univ\{m})∪Frame.maskTag t=univ at hc; rw [hc]; exact mem_univ _
    simpa using hh
  have hq := (Frame.mask_mem ht.1 m).mp hm
  change (if t<10 then hasDir t m.val else !(hasDir (t-10) m.val))=true at hq
  have ht' : t<20 := ht.1
  have hsum : satCode F x=20*m.val+t := rfl
  rw [hsum]
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (by omega),?_⟩
  have h1 : (20*m.val+t)/20=m.val := by omega
  have h2 : (20*m.val+t)%20=t := by omega
  have h3 : (20*m.val+t)%10=t%10 := by omega
  simp only [h1,h2,h3,beq_iff_eq]
  by_cases h : t<10
  · simpa [h,Nat.mod_eq_of_lt h] using hq
  · have he : t%10=t-10 := by omega
    simpa [h,he] using hq

end Geometry
end
end H35FreeGraph
