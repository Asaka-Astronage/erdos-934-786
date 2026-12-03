import H35FreeBag

namespace H35FreeGraph
open H35 H35Chart H35Enum Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

def aTag (t : Nat) := if t<10 then 2 else if t<20 then 3 else if t=24 then 1 else if t=26 then 5 else 4
def cost (e : Nat×Nat) := aTag e.1+aTag e.2-5
def starEdge (a b : Nat) := (a=24 ∧ b=25) ∨ (a=25 ∧ b=24)

theorem multi_complete (ys xs : List Nat) (hy : ys.Pairwise (·≤·)) (hx : xs.Pairwise (·<·)) (hb : ∀ v∈ys,v∈xs) :
    ys∈H35Free.multisets ys.length xs := by
  induction ys generalizing xs with
  | nil => simp [H35Free.multisets]
  | cons a as ih =>
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem (hb a List.mem_cons_self)
    have hj : (a,i)∈xs.zipIdx := List.mem_iff_getElem.mpr ⟨i,by simpa using hi,by simp [he]⟩
    apply List.mem_flatMap.mpr
    refine ⟨(a,i),hj,List.mem_map.mpr ⟨as,ih _ (List.pairwise_cons.mp hy).2 (hx.sublist (List.drop_sublist ..)) ?_,rfl⟩⟩
    intro y h
    obtain ⟨j,hj,hyj⟩ := List.getElem_of_mem (hb y (List.mem_cons_of_mem a h))
    have ha := (List.pairwise_cons.mp hy).1 y h
    have hij : i≤j := by
      by_contra! hn
      have hh := List.pairwise_iff_getElem.mp hx j i hj hi hn
      omega
    exact List.mem_iff_getElem.mpr ⟨j-i,by simp; omega,by simp [show i+(j-i)=j by omega,hyj]⟩

theorem good_rr_index : ∀ e∈edgeTypes,e/10<10 ∧ e%10<10 := by decide +kernel
theorem sat_bounds : ∀ t∈H35Free.sourceSats, t<100 := by decide +kernel

namespace Layout
variable {F : Frame G u} (L : Layout F)

theorem info (H : Geometry G u) {x : V} (hx : x∈outer G u) : L.tag x<27 ∧ a G u x=aTag (L.tag x) := by
  obtain ⟨_,hle⟩ := L.lengths H
  rcases L.categories H hx with ho|hc|hi|hl|hj|hs
  · obtain ⟨h,h20,_,h10⟩ := L.ordinary H hx ho
    unfold aTag; split_ifs <;> omega
  · simp [L.center_tag hc,aTag,(mem_filter.mp hc).2]
  · simp [L.iso_tag hi,aTag,(mem_filter.mp hi).2]
  · simp [L.leaf_tag H hl,aTag,(mem_filter.mp (H.leaf_four hl)).2]
  · have ha := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp ((L.mem_joint _).mp hj)).1).1).2
    have hi := List.idxOf_lt_length_of_mem hj
    rw [L.joint_tag hj]
    unfold aTag; split_ifs <;> omega
  · have ha := (mem_filter.mp (L.sat_data H hs).1).2
    have hi := List.idxOf_lt_length_of_mem hs
    rw [L.sat_tag hs]
    unfold aTag; split_ifs <;> omega

theorem zero_mix (H : Geometry G u) {x y : V} (hx : x∈outer G u) (hy : y∈outer G u)
    (he : G.Adj x y) (hn : orient x y∉positiveEdges G u) : normalMix (L.tag x) (L.tag y) ∨ starEdge (L.tag x) (L.tag y) := by
  have hz : ¬0<edgeExcess G u (orient x y) := fun h => hn (mem_filter.mpr ⟨orient_mem G hx hy he,h⟩)
  rw [orient_excess,weight_of_B_zero G H.hb,weight_of_B_zero G H.hb] at hz
  have hmin := H.cover _ hx _ hy he
  have hxp := H.nonzero _ hx
  have hyp := H.nonzero _ hy
  by_cases h1 : a G u x=1
  · have hc : x∈level G u 1 := mem_filter.mpr ⟨hx,h1⟩
    have hl : y∈leaves G u := mem_filter.mpr ⟨hy,⟨_,(mem_nbr G).mpr ⟨hc,he.symm⟩⟩⟩
    exact Or.inr (Or.inl ⟨L.center_tag hc,L.leaf_tag H hl⟩)
  by_cases h2 : a G u y=1
  · have hc : y∈level G u 1 := mem_filter.mpr ⟨hy,h2⟩
    have hl : x∈leaves G u := mem_filter.mpr ⟨hx,⟨_,(mem_nbr G).mpr ⟨hc,he⟩⟩⟩
    exact Or.inr (Or.inr ⟨L.leaf_tag H hl,L.center_tag hc⟩)
  obtain ⟨_,htx,hMx,hax⟩ := L.ordinary H hx (by omega)
  obtain ⟨_,hty,hMy,hay⟩ := L.ordinary H hy (by omega)
  have hc := H.coverDirs F _ hx _ hy he
  rw [hMx,hMy] at hc
  exact Or.inl (ordinary_check ⟨_,htx⟩ ⟨_,hty⟩ hc (by dsimp; omega))

include L in
theorem rr_valid (H : Geometry G u) (hf : ¬Erdos934.HasFarEdges G 3) {n : Nat} (hn : n∈F.rrNumbers) : n∈edgeTypes := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ((List.mergeSort_perm ..).mem_iff.mp hn)
  apply F.rr_valid hf (mem_toList.mp he)
  intro x hx ht
  by_cases h2 : a G u x=2
  · exact (F.tag_ordinary H.hb (Or.inl h2) (H.distinct_dirs _ hx)).2.1
  · by_cases h3 : a G u x=3
    · exact (F.tag_ordinary H.hb (Or.inr h3) (H.distinct_dirs _ hx)).2.1
    · simp [Frame.tag,h2,h3] at ht

theorem budget (H : Geometry G u) : 2*((expected L.config).map cost).sum=twiceSlack G u := by
  have ht := undirected_slack G u
  let U := outer G u
  let P := positiveEdges G u
  have h0 (e : V×V) (_ : e∈edgesIn G U) (h : e∉P) : edgeExcess G u e=0 := by
    by_contra! hn
    exact h (mem_filter.mpr ⟨by assumption,by omega⟩)
  change 2*(∑ e∈edgesIn G U,edgeExcess G u e)=_ at ht
  rw [← sum_subset (show P ⊆ edgesIn G U from filter_subset _ _) h0] at ht
  have hr (e : V×V) (he : e∈P) : edgeExcess G u e=cost (L.eTag e) := by
    obtain ⟨hx,hy,_,_⟩ := (mem_edgesIn G).mp (mem_filter.mp he).1
    unfold edgeExcess
    rw [weight_of_B_zero G H.hb,weight_of_B_zero G H.hb,(L.info H hx).2,(L.info H hy).2]
    rcases le_total (L.tag e.1) (L.tag e.2) with h|h <;>
      simp [cost,eTag,min_eq_left,min_eq_right,max_eq_left,max_eq_right,h,Nat.add_comm]
  have hp := ((L.bag H).map cost).sum_eq
  rw [List.map_map] at hp
  rw [← hp,← List.sum_toFinset _ P.nodup_toList]
  rw [sum_congr rfl hr] at ht
  simpa [Function.comp_def] using ht

theorem cost_formula (H : Geometry G u) (hf : ¬Erdos934.HasFarEdges G 3) :
    ((expected L.config).map cost).sum = F.rrNumbers.length +
      (L.config.sat.map (fun t => 1+(t%20)/10)).sum + (if L.config.joint=[] then 0 else 3) := by
  have hr : (F.rrNumbers.map (cost ∘ rrDecode)).sum=F.rrNumbers.length := by
    have he : F.rrNumbers.map (cost ∘ rrDecode)=F.rrNumbers.map (fun _ => 1) := by
      apply List.map_congr_left
      intro e he
      have h := good_rr_index e (L.rr_valid H hf he)
      unfold Function.comp rrDecode cost aTag; dsimp; split_ifs <;> omega
    rw [he]; simp
  have hslen : L.config.sat.length≤2 := by have := L.lengths H; simp [config]; omega
  have hs : (L.config.sat.zipIdx.map (fun (t,i) => cost (t%20,20+i)))=
      L.config.sat.map (fun t => 1+(t%20)/10) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i<L.config.sat.length := by simpa using h2
      have hh : L.config.sat[i]%20<20 := Nat.mod_lt _ (by decide)
      simp only [List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
      unfold cost aTag; dsimp; split_ifs <;> omega
  unfold expected satPairs jointPair
  simp only [List.map_append,List.sum_append,List.map_map]
  change (F.rrNumbers.map (cost ∘ rrDecode)).sum + (L.config.sat.zipIdx.map (fun (t,i) => cost (t%20,20+i))).sum + _=_
  rw [hs,hr]
  split <;> simp [cost,aTag]

theorem in_search (H : Geometry G u) (hs : Standard F) (hf : ¬Erdos934.HasFarEdges G 3)
    (hd : ∀v,G.degree v≤5) (hm : G.edgeFinset.card=135) : L.config∈H35Free.shapes (I G u) := by
  let j := I G u
  let r := nj G u 1
  let x := nj G u 4
  let y := nj G u 5
  let budget := 18-5*j-2*(r+x)-6*y
  let paid := (L.config.sat.map (fun t => 1+(t%20)/10)).sum + (if L.config.joint=[] then 0 else 3)
  let base := {L.config with rr:=[]}
  have hh := free_budget G hf hd hm H.root_degree H.hb
  have hc := L.budget H
  rw [L.cost_formula H hf] at hc
  have hpay : paid ≤ budget := by dsimp [paid,budget,j,r,x,y]; omega
  have hrem : F.rrNumbers.length=budget-paid := by dsimp [paid,budget,j,r,x,y]; omega
  have hhist : (r,x,y) ∈ (if j=2 then [(0,0,1),(0,1,0),(0,2,0)] else [(0,2,1),(0,0,2),(1,4,0),(1,5,0)] : List (Nat×Nat×Nat)) := by
    dsimp [r,x,y,j]
    rcases H.histogram with ⟨h,hr,hxy⟩|⟨h,hcases⟩
    · rcases hxy with a|a|a <;> simp [h,hr,a]
    · rcases hcases with a|a|a|a <;> simp [h,a]
  have star' : (if r=1 then 0 else 5)=star G u := by dsimp [r,star]; have := H.small.1; split_ifs <;> omega
  have hbase : (base,budget-paid) ∈ H35Free.baseShapes j := by
    apply List.mem_flatMap.mpr
    refine ⟨(r,x,y),hhist,List.mem_filterMap.mpr ⟨(L.config.sat,L.config.joint),?_,?_⟩⟩
    · simpa [star',r,x] using L.sat_choices H hs
    · simp [base,config,j,r,x,y,budget,paid,star']
      simpa [budget,paid,config,j,r,x,y] using hpay
  apply List.mem_flatMap.mpr
  refine ⟨(base,budget-paid),hbase,List.mem_map.mpr ⟨F.rrNumbers,?_,rfl⟩⟩
  rw [← hrem]
  exact multi_complete _ _ (List.pairwise_mergeSort' ..) (by decide +kernel) (fun _ he => L.rr_valid H hf he)

end Layout
end
end H35FreeGraph
