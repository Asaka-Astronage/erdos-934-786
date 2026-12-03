import H35Models
import H35_135

/-! Transport from an arbitrary finite simple graph, including isolated vertices,
to the 54 names of the common CNF encoder. -/
open SimpleGraph Finset
open scoped BigOperators

namespace H35
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The entries with indices below 54 list exactly the positive-degree vertices. -/
structure Naming where
  vertex : Nat → V
  live : ∀ i < 54, vertex i ∈ active G
  inj : ∀ i < 54, ∀ j < 54, vertex i = vertex j → i=j
  onto : ∀ v ∈ active G, ∃ i < 54, vertex i = v

def naming_of_equiv (e : Fin 54 ≃ ↥(active G)) : Naming G where
  vertex := fun n => (e ⟨n%54,Nat.mod_lt _ (by decide)⟩).val
  live := fun i _ => (e ⟨i%54,_⟩).property
  inj := by
    intro i hi j hj h
    have h' := congrArg Fin.val (e.injective (Subtype.ext h))
    simpa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using h'
  onto := by
    intro v hv
    let i := e.symm ⟨v,hv⟩
    exact ⟨i.val,i.isLt,by simp [Nat.mod_eq_of_lt i.isLt,i]⟩

theorem naming_exists (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀ v,G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) : Nonempty (Naming G) := by
  have hc : Fintype.card ↥(active G)=54 := by simpa using active_card_135 G hf hd hm
  exact ⟨naming_of_equiv G (Fintype.equivFinOfCardEq hc).symm⟩

namespace Naming
variable {G} (L : Naming G)
def graph : H35SAT.GraphBits := fun i j => decide (G.Adj (L.vertex i) (L.vertex j))
theorem graph_edge (i j : Nat) : H35SAT.edge L.graph i j = decide (G.Adj (L.vertex i) (L.vertex j)) := by
  unfold H35SAT.edge graph
  rcases le_total i j with h | h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact G.adj_comm _ _)

theorem cert_degree (i : Nat) : H35SAT.all.countP (H35SAT.edge L.graph i) = G.degree (L.vertex i) := by
  let t := H35SAT.all.filter (H35SAT.edge L.graph i)
  have hv (j : Nat) : j ∈ t ↔ j < 54 ∧ G.Adj (L.vertex i) (L.vertex j) := by
    simp [t,H35SAT.mem_all,L.graph_edge]
  have ht : t.Nodup := List.Nodup.filter _ (List.nodup_range' ..)
  have hmap : (t.map L.vertex).Nodup :=
    ht.map_on (fun x hx y hy hh => L.inj _ ((hv _).mp hx).1 _ ((hv _).mp hy).1 hh)
  have he : (t.map L.vertex).toFinset = G.neighborFinset (L.vertex i) := by
    ext v
    simp only [List.mem_toFinset,List.mem_map,SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨j,hj,rfl⟩; exact ((hv _).mp hj).2
    · intro ha
      obtain ⟨j,hj,rfl⟩ := L.onto v (endpoint_active G ha.symm)
      exact ⟨j,(hv _).mpr ⟨hj,ha⟩,rfl⟩
  have hc := congrArg Finset.card he
  rw [List.toFinset_card_of_nodup hmap,List.length_map,card_neighborFinset_eq_degree] at hc
  exact (List.countP_eq_length_filter).trans hc

private theorem near_name {i j : Nat} (hi : i<54) (hj : j<54) (hne : i ≠ j)
    (h : L.vertex i = L.vertex j ∨ G.Adj (L.vertex i) (L.vertex j) ∨
      ∃ z, G.Adj (L.vertex i) z ∧ G.Adj z (L.vertex j)) : H35SAT.nearby L.graph i j = true := by
  simp only [H35SAT.nearby,L.graph_edge,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,H35SAT.mem_all]
  rcases h with he | he | ⟨z,hi',hj'⟩
  · exact (hne (L.inj _ hi _ hj he)).elim
  · exact Or.inl he
  · obtain ⟨t,ht,rfl⟩ := L.onto z (endpoint_active G hi'.symm)
    exact Or.inr ⟨t,ht,hi',hj'.symm⟩

/-- Canonical cyclic ordering reconstructed from the two opposite pairs. -/
def orientSquare (a c b d : Nat) : H35SAT.Quad :=
  if min a c < min b d then ⟨min a c,min b d,max a c,max b d⟩
  else ⟨min b d,min a c,max b d,max a c⟩

theorem orient_swap (a c b d : Nat) : orientSquare a c d b = orientSquare a c b d := by
  simp only [orientSquare,min_comm d b,max_comm d b]

private theorem square_description {q : H35SAT.Quad} (hq : q.valid) (hp : q.present L.graph=true)
    {x : Nat} (hx : x ∈ q.corners) :
    ∃ z < 54, ∃ b < 54, ∃ d < 54, b ≠ d ∧
      H35.SquareAt G (L.vertex x) (L.vertex z) {L.vertex b,L.vertex d} ∧ q=orientSquare x z b d := by
  obtain ⟨hab,hac,hbd,hbound⟩ := hq
  have ha := hbound q.a (by simp [H35SAT.Quad.corners])
  have hb := hbound q.b (by simp [H35SAT.Quad.corners])
  have hc := hbound q.c (by simp [H35SAT.Quad.corners])
  have hd := hbound q.d (by simp [H35SAT.Quad.corners])
  simp only [H35SAT.Quad.present,L.graph_edge,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hp
  have sq {x z b d : Nat} (hx : x<54) (hz : z<54) (hb : b<54) (hd : d<54)
      (hxz : x ≠ z) (hbd : b ≠ d)
      (h1 : G.Adj (L.vertex x) (L.vertex b)) (h2 : G.Adj (L.vertex z) (L.vertex b))
      (h3 : G.Adj (L.vertex x) (L.vertex d)) (h4 : G.Adj (L.vertex z) (L.vertex d)) :
      SquareAt G (L.vertex x) (L.vertex z) {L.vertex b,L.vertex d} := by
    have hv := fun h => hbd (L.inj _ hb _ hd h)
    refine ⟨fun he => hxz (L.inj _ hx _ hz he.symm),Finset.card_pair hv,?_⟩
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl <;> exact ⟨by assumption,by assumption⟩
  simp only [H35SAT.Quad.corners,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · refine ⟨_,hc,_,hb,_,hd,hbd.ne,sq ha hc hb hd hac.ne hbd.ne h1 h2.symm h4.symm h3,?_⟩
    simp [orientSquare,min_eq_left hac.le,max_eq_right hac.le,min_eq_left hbd.le,max_eq_right hbd.le,hab]
  · refine ⟨_,hd,_,ha,_,hc,hac.ne,sq hb hd ha hc hbd.ne hac.ne h1.symm h4 h2 h3.symm,?_⟩
    simp [orientSquare,min_eq_left hac.le,max_eq_right hac.le,min_eq_left hbd.le,max_eq_right hbd.le,
      Nat.not_lt.mpr hab.le]
  · refine ⟨_,ha,_,hb,_,hd,hbd.ne,sq hc ha hb hd hac.ne.symm hbd.ne h2.symm h1 h3 h4.symm,?_⟩
    simp [orientSquare,min_eq_right hac.le,max_eq_left hac.le,min_eq_left hbd.le,max_eq_right hbd.le,hab]
  · refine ⟨_,hb,_,ha,_,hc,hac.ne,sq hd hb ha hc hbd.ne.symm hac.ne h4 h1.symm h3.symm h2,?_⟩
    simp [orientSquare,min_eq_left hac.le,max_eq_right hac.le,min_eq_right hbd.le,max_eq_left hbd.le,
      Nat.not_lt.mpr hab.le]

theorem good_graph (hf : ¬ Erdos934.HasFarEdges G 3) (hd : ∀ v,G.degree v ≤ 5)
    (hm : G.edgeFinset.card = 135) (free : Bool) (hB : free=true → ∀ v, B G v=0) :
    H35SAT.GoodGraph free L.graph := by
  refine ⟨fun i hi => (L.cert_degree _).trans (regular_of_large G hf hd hm.ge _ (L.live _ hi)),?_,?_,?_,?_⟩
  · intro a b c
    simp only [L.graph_edge,decide_eq_true_eq,decide_eq_false_iff_not]
    exact no_triangle G hf hd hm.ge
  · intro q r hq hr hp hpr x hx hy
    obtain ⟨z,hz,b,hb,d,hd',hbd,h1,hq'⟩ := L.square_description hq hp hx
    obtain ⟨z',hz',b',hb',d',hd'',hb'd',h2,hr'⟩ := L.square_description hr hpr hy
    obtain ⟨hzv,he⟩ := squares_vertex_disjoint G hf hd hm h1 h2
    obtain rfl := L.inj _ hz _ hz' hzv
    have ha : L.vertex b ∈ ({L.vertex b',L.vertex d'} : Finset V) := he ▸ mem_insert_self ..
    have hbv : L.vertex d ∈ ({L.vertex b',L.vertex d'} : Finset V) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert,mem_singleton] at ha hbv
    rcases ha with ha | ha <;> rcases hbv with hh | hh
    · exact (hbd (L.inj _ hb _ hd' (ha.trans hh.symm))).elim
    · obtain rfl := L.inj _ hb _ hb' ha
      obtain rfl := L.inj _ hd' _ hd'' hh
      exact hq'.trans hr'.symm
    · obtain rfl := L.inj _ hb _ hd'' ha
      obtain rfl := L.inj _ hd' _ hb' hh
      exact hq'.trans ((orient_swap ..).trans hr'.symm)
    · exact (hbd (L.inj _ hb _ hd' (ha.trans hh.symm))).elim
  · intro hfree q hq
    apply Bool.eq_false_iff.mpr
    intro hp
    obtain ⟨_,_,_,_,_,_,_,h,_⟩ := L.square_description hq hp (show q.a ∈ q.corners by simp [H35SAT.Quad.corners])
    exact ((square_iff_B G hf hd hm _).mp ⟨_,_,h⟩) (hB hfree _)
  · intro a b c d ha hb hc hd' hac had hbc hbd
    simp only [L.graph_edge,decide_eq_true_eq]
    intro h1 h2
    obtain ⟨v,hv,w,hw,hN⟩ := endpoints_near G hf h1 h2
    simp only [mem_insert,mem_singleton] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact Or.inl (L.near_name ha hc hac hN)
    · exact Or.inr (Or.inl (L.near_name ha hd' had hN))
    · exact Or.inr (Or.inr (Or.inl (L.near_name hb hc hbc hN)))
    · exact Or.inr (Or.inr (Or.inr (L.near_name hb hd' hbd hN)))

/-- The remaining classification problem has only local data and numbering in
its statement. The extension to all clauses is provided by the encoder proof. -/
theorem to_model (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀ v,G.degree v ≤ 5) (hm : G.edgeFinset.card=135)
    (k : Fin 50) (hB : (H35SAT.profile k).free=true → ∀ v,B G v=0)
    (h : H35SAT.LabelFits (H35SAT.profile k) L.graph) : H35SAT.TypeK k :=
  H35SAT.typeK_of_labelled_graph k _ (L.good_graph hf hd hm _ hB) h

end Naming
end
end H35
#print axioms H35.Naming.to_model
