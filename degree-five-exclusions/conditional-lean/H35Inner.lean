import H35Chart

/-! Partition of the active vertices. The shared second-layer vertex is
removed from its two direction classes and given its own class. -/
namespace H35Chart
open H35 Finset SimpleGraph
open scoped BigOperators
noncomputable section
inductive Site where
  | root | dir (v : Fin 5) | shared | child (v : Fin 5) | outside (t : Nat)
  deriving DecidableEq, Inhabited, Repr

def Site.code : Site → Nat
  | .root => 0 | .dir v => 1+v.val | .shared => 6 | .child v => 7+v.val | .outside t => 12+t

theorem Site.code_inj : Function.Injective Site.code := by
  intro a b h
  cases a <;> cases b <;> simp only [code] at h <;> first | rfl | omega | congr 1; first | exact Fin.ext (by omega) | omega

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

structure Inner (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) extends Frame G u where
  shared : Finset V
  second : shared ⊆ secondLayer G u
  single : ∀ x∈secondLayer G u, x∉shared → (nbr G (firstLayer G u) x).card=1
  clean : ∀ z∈shared, ∀ x∈secondLayer G u, ¬G.Adj z x

namespace Inner
variable (A : Inner G u)

def child (v : Fin 5) := nbr G (secondLayer G u) (A.toFrame.coord v) \ A.shared
def region (tag : V → Nat) : Site → Finset V
  | .root => {u} | .dir v => {A.toFrame.coord v} | .shared => A.shared
  | .child v => A.child v | .outside t => (outer G u).filter (fun x => tag x=t)

theorem mem_child {v : Fin 5} {x : V} :
    x ∈ A.child v ↔ x ∈ secondLayer G u ∧ G.Adj (A.toFrame.coord v) x ∧ x∉A.shared := by
  simp [child,mem_nbr,and_assoc]

theorem first_adj (v : Fin 5) : G.Adj u (A.toFrame.coord v) := by
  simpa [firstLayer] using A.toFrame.coord_mem v

theorem one_child {x : V} (hx : x∈secondLayer G u) (hz : x∉A.shared) :
    ∃! v : Fin 5, x∈A.child v := by
  obtain ⟨p,hp⟩ := card_eq_one.mp (A.single x hx hz)
  have hp' := (mem_nbr G).mp (hp ▸ mem_singleton_self p : p∈nbr G (firstLayer G u) x)
  let v := A.equiv.symm ⟨p,hp'.1⟩
  have he : A.toFrame.coord v=p := by simp [Frame.coord,v]
  refine ⟨v,A.mem_child.mpr ⟨hx,he ▸ hp'.2.symm,hz⟩,?_⟩
  intro w hw
  apply A.toFrame.coord_injective
  rw [he,← mem_singleton,← hp]
  exact (mem_nbr G).mpr ⟨A.toFrame.coord_mem _,(A.mem_child.mp hw).2.1.symm⟩

theorem region_active (hu : G.degree u=5) (tag : V → Nat) (s : Site) : A.region tag s ⊆ active G := by
  intro x hx
  cases s with
  | root => obtain rfl := mem_singleton.mp hx; exact (active_mem G).mpr (by omega)
  | dir v => obtain rfl := mem_singleton.mp hx; exact adj_active G (A.first_adj v).symm
  | shared => exact (mem_filter.mp (A.second hx)).1
  | child v => exact (mem_filter.mp (A.mem_child.mp hx).1).1
  | outside t => exact (mem_filter.mp (mem_filter.mp hx).1).1

theorem region_disjoint (tag : V → Nat) {x : V} {s t : Site}
    (hs : x∈A.region tag s) (ht : x∈A.region tag t) : s=t := by
  have root_first (v : Fin 5) : A.toFrame.coord v≠u := (A.first_adj v).ne.symm
  have second_spec {y : V} (h : y∈secondLayer G u) := (mem_filter.mp h).2
  have f_not_second (v : Fin 5) (h : A.toFrame.coord v∈secondLayer G u) := (second_spec h).2.1 (A.first_adj v)
  have o_not_first (v : Fin 5) (h : A.toFrame.coord v∈outer G u) := (outer_spec G h).2.1 (A.first_adj v)
  have so {y : V} (h : y∈secondLayer G u) (h' : y∈outer G u) := disjoint_left.mp (outer_second_disjoint G u) h h'
  have cc {v w : Fin 5} (h : x∈A.child v) (h' : x∈A.child w) : v=w :=
    (A.one_child (A.mem_child.mp h).1 (A.mem_child.mp h).2.2).unique h h'
  cases s <;> cases t <;> simp only [region,mem_singleton,mem_filter] at hs ht <;> try rfl
  all_goals first
    | exact congrArg Site.dir (A.toFrame.coord_injective (hs.symm.trans ht))
    | exact congrArg Site.child (cc hs ht)
    | exact congrArg Site.outside (hs.2.symm.trans ht.2)
    | subst x; exact False.elim (root_first _ (by assumption))
    | subst x; exact False.elim (root_first _ (Eq.symm (by assumption)))
    | subst x; exact False.elim ((second_spec (A.second (by assumption))).1 rfl)
    | subst x; exact False.elim ((second_spec (A.mem_child.mp (by assumption)).1).1 rfl)
    | subst x; exact False.elim ((outer_spec G (And.left (by assumption))).1 rfl)
    | subst x; exact False.elim (f_not_second _ (A.second (by assumption)))
    | subst x; exact False.elim (f_not_second _ (A.mem_child.mp (by assumption)).1)
    | subst x; exact False.elim (o_not_first _ (And.left (by assumption)))
    | exact False.elim ((A.mem_child.mp (by assumption)).2.2 (by assumption))
    | exact False.elim (so (A.second (by assumption)) (And.left (by assumption)))
    | exact False.elim (so (A.mem_child.mp (by assumption)).1 (And.left (by assumption)))

theorem covered (hu : G.degree u=5) (tag : V → Nat) {x : V} (hx : x∈active G) :
    ∃ s, x∈A.region tag s := by
  rw [layers_cover G ((active_mem G).mpr (by omega : 0<G.degree u))] at hx
  rcases mem_insert.mp hx with he | h
  · exact ⟨.root,mem_singleton.mpr he⟩
  rcases mem_union.mp h with h|h
  · rcases mem_union.mp h with h|h
    · exact ⟨.dir (A.equiv.symm ⟨x,h⟩),by simp [region,Frame.coord]⟩
    · by_cases hz : x∈A.shared
      · exact ⟨.shared,hz⟩
      · obtain ⟨v,hv,_⟩ := A.one_child h hz
        exact ⟨.child v,hv⟩
  · exact ⟨.outside (tag x),mem_filter.mpr ⟨h,rfl⟩⟩

def site (hu : G.degree u=5) (tag : V → Nat) (x : V) :=
  if h : x∈active G then (A.covered hu tag h).choose else .root
def color (hu : G.degree u=5) (tag : V → Nat) (x : V) := (A.site hu tag x).code

theorem site_mem (hu : G.degree u=5) (tag : V → Nat) {x : V} (hx : x∈active G) :
    x∈A.region tag (A.site hu tag x) := by simp only [site,dif_pos hx]; exact (A.covered hu tag hx).choose_spec

theorem site_of_region (hu : G.degree u=5) (tag : V → Nat) {x : V} {s : Site} (hx : x∈A.region tag s) :
    A.site hu tag x=s := A.region_disjoint tag (A.site_mem hu tag (A.region_active hu tag s hx)) hx

theorem color_eq_region (hu : G.degree u=5) (tag : V → Nat) (s : Site) :
    (active G).filter (fun x => A.color hu tag x=s.code)=A.region tag s := by
  ext x
  constructor
  · rintro h
    obtain ⟨hx,he⟩ := mem_filter.mp h
    exact Site.code_inj he ▸ A.site_mem hu tag hx
  · intro hx
    exact mem_filter.mpr ⟨A.region_active hu tag s hx,congrArg Site.code (A.site_of_region hu tag hx)⟩

theorem at_child {v : Fin 5} {x : V} (hx : x∈A.child v) (w : Fin 5) :
    G.Adj (A.toFrame.coord w) x ↔ w=v := by
  obtain ⟨hx',_,hz⟩ := A.mem_child.mp hx
  exact ⟨fun h => (A.one_child hx' hz).unique (A.mem_child.mpr ⟨hx',h,hz⟩) hx,
    fun h => h ▸ (A.mem_child.mp hx).2.1⟩

theorem siblings (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135)
    {v : Fin 5} {x y : V} (hx : x∈A.child v) (hy : y∈A.child v) : ¬G.Adj x y :=
  no_triangle G hf hd hm.ge (A.mem_child.mp hx).2.1 (A.mem_child.mp hy).2.1

theorem inc_eq (v : Fin 5) : A.toFrame.inc v=cross G (A.child v) (secondLayer G u) := by
  let S := nbr G (secondLayer G u) (A.toFrame.coord v)
  change cross G S _=_
  unfold cross
  apply (sum_subset (sdiff_subset (t := A.shared)) ?_).symm
  intro x hx hn
  have hz : x∈A.shared := by
    by_contra h
    exact hn (mem_sdiff.mpr ⟨hx,h⟩)
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr (fun y hy => (A.clean _ hz _ ((mem_nbr G).mp hy).1) ((mem_nbr G).mp hy).2)

theorem inc_pos {v : Fin 5} {x y : V} (hx : x∈A.child v) (hy : y∈secondLayer G u) (he : G.Adj x y) :
    0<A.toFrame.inc v := by
  rw [A.inc_eq]
  have h := single_le_sum (f := fun z => (nbr G (secondLayer G u) z).card) (fun _ _ => Nat.zero_le _) hx
  have hp := card_pos.mpr ⟨y,(mem_nbr G).mpr ⟨hy,he⟩⟩
  exact hp.trans_le h

def ofZero (F : Frame G u) (hb : B G u=0) : Inner G u :=
  { toFrame := F, shared := ∅, second := empty_subset _, single := fun _ hx _ => parents_of_B_zero G hb hx,
    clean := fun _ h => (notMem_empty _ h).elim }

end Inner
end
end H35Chart
#print axioms H35Chart.Inner.color_eq_region
