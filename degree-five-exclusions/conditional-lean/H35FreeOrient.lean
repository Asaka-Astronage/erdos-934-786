import H35FreeGeometry
namespace H35FreeGraph
open H35 H35Chart H35Chart.Frame H35Enum Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

def reframe (F : Frame G u) (p : Fin 5 ≃ Fin 5) : Frame G u := ⟨p.trans F.equiv⟩
theorem reframe_mem (F : Frame G u) (p : Fin 5 ≃ Fin 5) (v : Fin 5) (x : V) :
    v∈(reframe F p).dirset x ↔ p v ∈ F.dirset x := by simp only [Frame.dirset,mem_filter,mem_univ,true_and]; rfl

def standardSet (a : Nat) := if a=2 then pair 0 else maskTag 14

def color3 (m : Fin 5) (T : Finset (Fin 5)) (v : Fin 5) : Fin 3 :=
  if v=m then 0 else if v∈T then 1 else 2

theorem orient_set (m : Fin 5) (T : Finset (Fin 5)) (hm : m∈T) (hs : T.card=2 ∨ T.card=3) :
    ∃ p : Fin 5 ≃ Fin 5, p 0=m ∧ ∀ v, p v∈T ↔ v∈standardSet T.card := by
  have hc : ∀ (m : Fin 5) (T : Finset (Fin 5)), m∈T → (T.card=2 ∨ T.card=3) →
      ∀ c : Fin 3, Fintype.card {v : Fin 5 // color3 0 (standardSet T.card) v=c} =
                   Fintype.card {v : Fin 5 // color3 m T v=c} := by decide +kernel
  obtain ⟨p,hp⟩ := H35Label.equiv_of_populations _ _ (hc m T hm hs)
  have hzero : p 0=m := by
    have hh := hp 0
    by_contra hne
    simp [color3,hne] at hh
    split at hh <;> contradiction
  have hz : (0 : Fin 5)∈standardSet T.card := by rcases hs with h|h <;> rw [h] <;> decide
  refine ⟨p,hzero,?_⟩
  intro v
  by_cases hv : v=0
  · subst v; simp [hzero,hm,hz]
  · have hv' : p v≠m := fun h => hv (p.injective (h.trans hzero.symm))
    have hh := hp v
    by_cases h1 : p v∈T <;> by_cases h2 : v∈standardSet T.card <;> simp_all [color3]

theorem orient_two (x y : Fin 5) (hne : x≠y) : ∃ p : Fin 5 ≃ Fin 5, p 0=x ∧ p 1=y := by
  let q := Equiv.swap 0 x
  let b := q.symm y
  have hb : b≠0 := by
    intro he
    have hh : q b=q 0 := congrArg q he
    simpa [q,b,hne.symm] using hh
  let p := (Equiv.swap 1 b).trans q
  exact ⟨p,by simp [p,q,Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 5)≠1) hb.symm],
    by simp [p,b]⟩

theorem mask_unique : ∀ a b : Fin 20, maskTag a=maskTag b → a=b := by decide +kernel

theorem reframe_missing (H : Geometry G u) {F : Frame G u} {p : Fin 5 ≃ Fin 5} {x : V} (hx : x∈level G u 4)
    {v : Fin 5} (hv : p v=missing F x) : missing (reframe F p) x=v := by
  have ht : (reframe F p).dirset x=univ\{v} := by
    ext w
    rw [reframe_mem,H.missing_set F hx,← hv]
    simp
  have h := H.missing_set (reframe F p) hx
  rw [ht] at h
  have hh := congrArg (fun s : Finset (Fin 5) => univ\s) h
  simpa [eq_comm] using hh

structure Standard (F : Frame G u) : Prop where
  center : ∀ c∈level G u 1, centerDir F c=0
  sat : nj G u 1=0 → (satellites G u).Nonempty → ∃ x∈satellites G u,satCode F x=0 ∨ satCode F x=14
  joint : (joined G u).Nonempty → ∃ x y,x≠y ∧ joined G u={x,y} ∧ missing F x=0 ∧ missing F y=1

theorem no_joint_with_star (H : Geometry G u) (hc : nj G u 1≠0) : ¬(joined G u).Nonempty := by
  rintro ⟨x,hx⟩
  obtain ⟨hne,_,hr,_⟩ := H.joined_pair hx
  have h := H.remaining
  rw [hr,card_pair hne] at h
  have hh := H.histogram
  omega

theorem joint_no_satellite (H : Geometry G u) (h : (joined G u).Nonempty) : ¬(satellites G u).Nonempty := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨_,h1,h2,_⟩ := H.joined_pair hx
  rintro ⟨y,hy⟩
  obtain ⟨hr,hn⟩ := mem_filter.mp hy
  have hmem : y∈joined G u := h1 ▸ h2 ▸ hr
  exact hn (mem_filter.mp hmem).2

theorem standard_exists (H : Geometry G u) : ∃ F : Frame G u, Standard F := by
  let F : Frame G u := ⟨Fintype.equivOfCardEq (show Fintype.card (Fin 5)=Fintype.card ↥(firstLayer G u) by
    rw [Fintype.card_fin,Fintype.card_coe]; exact H.root_degree.symm)⟩
  by_cases hc : nj G u 1=0
  · have hnc (F : Frame G u) : ∀ c ∈ level G u 1,centerDir F c=0 := by
      intro c h; exact (notMem_empty c (card_eq_zero.mp hc ▸ h)).elim
    by_cases hj : (joined G u).Nonempty
    · obtain ⟨x,hx⟩ := hj
      obtain ⟨hne,hj',hr,hm⟩ := H.joined_pair hx
      have hx4 := (mem_sdiff.mp (mem_filter.mp hx).1).1
      let y := mate G u x
      have hy4 : y∈level G u 4 := mem_filter.mpr ⟨(H.mate_adj hx4).1,(mem_filter.mp hx).2⟩
      have hxy := H.coverDirs F x (mem_filter.mp hx4).1 y (mem_filter.mp hy4).1 (H.mate_adj hx4).2
      have hne' : missing F x≠missing F y := by
        intro he
        have hh : missing F x ∈ F.dirset x ∪ F.dirset y := hxy ▸ mem_univ _
        rw [H.missing_set F hx4,H.missing_set F hy4,he] at hh
        simp at hh
      obtain ⟨p,h0,h1⟩ := orient_two _ _ hne'
      exact ⟨reframe F p,hnc _,fun _ h => (joint_no_satellite H ⟨x,hx⟩ h).elim,
        fun _ => ⟨x,y,hne,hj',reframe_missing H hx4 h0,reframe_missing H hy4 h1⟩⟩
    · by_cases hs : (satellites G u).Nonempty
      · obtain ⟨x,hx⟩ := hs
        let y := mate G u x
        have hx4 := (mem_sdiff.mp (mem_filter.mp hx).1).1
        obtain ⟨hy,he⟩ := H.mate_adj hx4
        have ha := H.sat_neighbor hx
        have hsy := H.dir_card F hy
        have hcov := H.coverDirs F _ (mem_filter.mp hx4).1 _ hy he
        rw [H.missing_set F hx4] at hcov
        have hm : missing F x ∈ F.dirset y := by
          have hh : missing F x ∈ (univ\{missing F x})∪F.dirset y := by rw [hcov]; exact mem_univ _
          simpa using hh
        obtain ⟨p,h0,ht⟩ := orient_set (missing F x) (F.dirset y) hm (hsy ▸ ha)
        let F' := reframe F p
        have hm' : missing F' x=0 := reframe_missing H hx4 h0
        have hstd : F'.dirset y=standardSet (a G u y) := by
          ext i; rw [reframe_mem,← hsy]; exact ht i
        have htag := F'.tag_ordinary H.hb ha (H.distinct_dirs _ hy)
        refine ⟨F',hnc _,fun _ _ => ⟨x,hx,?_⟩,fun h => (hj h).elim⟩
        change 20*(missing F' x).val + F'.tag y=0 ∨ 20*(missing F' x).val + F'.tag y=14
        simp only [hm',Fin.val_zero,Nat.mul_zero,Nat.zero_add]
        rcases ha with h2|h3
        · left
          have hm : maskTag (F'.tag y)=maskTag 0 := by rw [← htag.2.1,hstd,h2]; rfl
          exact congrArg Fin.val (mask_unique ⟨_,htag.1⟩ 0 hm)
        · right
          have hm : maskTag (F'.tag y)=maskTag 14 := by rw [← htag.2.1,hstd,h3]; rfl
          exact congrArg Fin.val (mask_unique ⟨_,htag.1⟩ 14 hm)
      · exact ⟨F,hnc _,fun _ h => (hs h).elim,fun h => (hj h).elim⟩
  · obtain ⟨x,hx⟩ := card_eq_one.mp (show nj G u 1=1 by have := H.small.1; omega)
    have h1 := mem_filter.mp (hx ▸ mem_singleton_self x : x∈level G u 1)
    let m := centerDir F x
    let p := Equiv.swap 0 m
    let F' := reframe F p
    have hsize : (F.dirset x).card=1 := (H.dir_card _ h1.1).trans h1.2
    have hs : F.dirset x={m} := lone_eq hsize
    have hs' : F'.dirset x={0} := by
      ext v
      rw [reframe_mem,hs,mem_singleton,mem_singleton,← show p 0=m by simp [p],p.injective.eq_iff]
    have hm : centerDir F' x=0 := by
      have h := lone_eq (show (F'.dirset x).card=1 by simp [hs'])
      change F'.dirset x={centerDir F' x} at h
      simpa [hs'] using h.symm
    exact ⟨F',fun c h => (mem_singleton.mp (hx ▸ h)) ▸ hm, fun h => (hc h).elim,fun h => (no_joint_with_star H hc h).elim⟩
end
end H35FreeGraph
