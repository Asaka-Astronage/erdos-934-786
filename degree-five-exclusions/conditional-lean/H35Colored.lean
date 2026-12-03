import H35DemandProof
import H35LocalModel

/-! Number-free graph obligations. A class-pair count is a count of actual
edges; a count with an anchored endpoint holds for every vertex of that color. -/
namespace H35Label
open H35 H35SAT H35Recipe Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem agree_vertex {k : Fin 50} {tag : V → Nat} (e : Fin 54 ≃ ↥(active G))
    (h : ∀ i, tag (e i).val=coordName (rootRecipe k) i.val) {i : Nat} (hi : i<54) :
    tag ((naming_of_equiv G e).vertex i)=coordName (rootRecipe k) i := by
  simpa [naming_of_equiv,Nat.mod_eq_of_lt hi] using h ⟨i,hi⟩

private theorem side_points {k : Fin 50} {tag : V → Nat} (e : Fin 54 ≃ ↥(active G))
    (h : ∀ i, tag (e i).val=coordName (rootRecipe k) i.val) (s : Side) :
    (((s.names (coordName (rootRecipe k))).map (naming_of_equiv G e).vertex).toFinset=
        s.points G tag (naming_of_equiv G e).vertex) ∧
    ((s.names (coordName (rootRecipe k))).map (naming_of_equiv G e).vertex).Nodup := by
  let L := naming_of_equiv G e
  cases s with
  | atName i => simp [Side.names,Side.points]
  | colors ts =>
    constructor
    · ext y
      simp only [Side.names,Side.points,List.mem_toFinset,List.mem_map,List.mem_filter,List.contains_iff_mem,
        mem_all,mem_filter]
      constructor
      · rintro ⟨i,⟨hi,ht⟩,rfl⟩
        exact ⟨L.live i hi,(agree_vertex G e h hi) ▸ ht⟩
      · rintro ⟨hy,hc⟩
        obtain ⟨i,hi,rfl⟩ := L.onto _ hy
        exact ⟨i,⟨hi,(agree_vertex G e h hi) ▸ hc⟩,rfl⟩
    · apply List.Nodup.map_on
      · intro a ha b hb he
        exact L.inj _ (mem_all.mp (List.mem_filter.mp ha).1) _ (mem_all.mp (List.mem_filter.mp hb).1) he
      · exact (List.nodup_range' ..).filter _

private theorem count_cross (L : Naming G) (a b : List Nat) (ha : (a.map L.vertex).Nodup) (hb : (b.map L.vertex).Nodup) :
    (a.product b).countP (fun p => H35SAT.edge L.graph p.1 p.2)=cross G (a.map L.vertex).toFinset (b.map L.vertex).toFinset := by
  have hr (i : Nat) : b.countP (fun j => H35SAT.edge L.graph i j) =
      (nbr G (b.map L.vertex).toFinset (L.vertex i)).card := by
    rw [show b.countP (fun j => H35SAT.edge L.graph i j)=(b.map L.vertex).countP (fun v => decide (G.Adj (L.vertex i) v)) by
      rw [List.countP_map]; apply List.countP_congr; intro x _; simp [Function.comp_def,L.graph_edge]]
    let f := fun v => decide (G.Adj (L.vertex i) v)
    rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup (hb.filter _)]
    congr 1
    ext x
    simp [nbr]
  rw [cross,List.sum_toFinset _ ha,List.map_map]
  induction a with
  | nil => simp
  | cons x xs ih =>
    rw [show (x::xs).product b=(b.map (Prod.mk x))++xs.product b from rfl]
    simp only [List.countP_append,List.countP_map,List.map_cons,List.sum_cons]
    rw [← ih (List.nodup_cons.mp ha).2]
    exact congrArg (· + _) (hr x)

theorem weak_of_colors (hc : ∀ k, cellsCheck k=true) (hdem : ∀ k, demandsCheck k=true) {k : Fin 50} {tag : V → Nat} (h : LocalModel G k tag)
    (e : Fin 54 ≃ ↥(active G)) (he : ∀ i, tag (e i).val=coordName (rootRecipe k) i.val) :
    WeakFits (profile k) (naming_of_equiv G e).graph := by
  let L := naming_of_equiv G e
  have hva (i : Nat) (hi : i<54) : L.vertex i ∈ active G ∧ tag (L.vertex i)=coordName (rootRecipe k) i :=
    ⟨L.live _ hi,agree_vertex G e he hi⟩
  constructor
  · intro a ha b hb
    rw [matrix_by_class_of_check hc k ha hb]
    have hh := h.fixed _ (L.live _ ha) _ (L.live _ hb)
    rw [(hva a ha).2,(hva b hb).2] at hh
    unfold expectBit
    split at hh
    · next hs =>
        rw [hs]
        change false = H35SAT.edge L.graph a b
        simp [L.graph_edge,hh]
    · next hs =>
        rw [hs]
        change true = H35SAT.edge L.graph a b
        simp [L.graph_edge,hh]
    · next hs => rw [hs,eval_edgeLit]
  · intro p hp ell hl
    obtain ⟨d,hd,heq,hperm⟩ := demand_of_limit_of_check hdem k (List.mem_flatMap.mpr ⟨p,hp,hl⟩)
    let read := fun (q : H35SAT.Edge) => H35SAT.edge L.graph q.1 q.2
    have hn (q : H35SAT.Edge) : read (unordered q)=read q := by
      rcases le_total q.1 q.2 with h|h
      · simp [read,unordered,min_eq_left h,max_eq_right h]
      · simp [read,unordered,min_eq_right h,max_eq_left h,H35SAT.edge_symm]
    have hp' := hperm.countP_congr (p := read) (p' := read) (fun _ _ => rfl)
    simp only [List.countP_map,Function.comp_def,hn] at hp'
    change ell.1.countP read=ell.2
    rw [hp',heq]
    obtain ⟨hL,hnL⟩ := side_points G e he d.left
    obtain ⟨hR,hnR⟩ := side_points G e he d.right
    rw [Demand.pairs,count_cross G L _ _ hnL hnR,hL,hR]
    exact h.number d hd L.vertex hva

/-- The remaining input refers to class populations, fixed adjacency and
counts of ordinary graph edges. Every ordering and every Boolean witness is
constructed by the conclusion. -/
theorem model_of_colors_of_checks (hc : ∀ k, cellsCheck k=true) (hdem : ∀ k, demandsCheck k=true) {k : Fin 50} {tag : V → Nat} (H : LocalModel G k tag)
    (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135)
    (hB : (profile k).free=true → ∀ v, B G v=0) : TypeK k := by
  obtain ⟨L,hL⟩ := ordered_numbering G k tag H.population (weak_of_colors G hc hdem H)
  exact L.to_model hf hd hm k hB hL

end
end H35Label
#print axioms H35Label.model_of_colors_of_checks
