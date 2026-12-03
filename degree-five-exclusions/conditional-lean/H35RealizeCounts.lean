import H35Realize

namespace H35Label.Realizes
open H35 H35SAT H35Recipe H35Chart Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable {A : Inner G u} {k : Fin 50} {tag : V → Nat} (R : Realizes A (rootRecipe k) tag)

theorem code_surj : Function.Surjective Site.code := by
  intro c
  by_cases h0 : c=0
  · exact ⟨.root,h0.symm⟩
  by_cases h1 : c<6
  · exact ⟨.dir ⟨c-1,by omega⟩,by simp only [Site.code]; omega⟩
  by_cases h2 : c=6
  · exact ⟨.shared,h2.symm⟩
  by_cases h3 : c<12
  · exact ⟨.child ⟨c-7,by omega⟩,by simp only [Site.code]; omega⟩
  exact ⟨.outside (c-12),by simp only [Site.code]; omega⟩

include R in
theorem pop_region (c : Site) : (A.region tag c).card=expectedPop (rootRecipe k) c.code := by
  cases c with
  | root => rfl
  | dir v => simp [Inner.region,Site.code,expectedPop,show 1+v.val<6 by omega]
  | shared => exact R.shared_card
  | child v =>
    simp only [Inner.region,Site.code,expectedPop,show ¬7+v.val<6 by omega,if_false,
      show 7+v.val≠6 by omega,show 7+v.val<12 by omega,if_true]
    rw [R.child_card]
    fin_cases v <;> cases hs : (rootRecipe k).square <;> rfl
  | outside t =>
    simp only [Site.code,expectedPop,show ¬12+t<6 by omega,show 12+t≠6 by omega,
      show ¬12+t<12 by omega,if_false,Nat.add_sub_cancel_left,Inner.region]
    exact R.outer_card t

private theorem subtype_card {α : Type*} [DecidableEq α] (S : Finset α) (f : α → Nat) (c : Nat) :
    Fintype.card {x : ↥S // f x.val=c}=(S.filter (fun x => f x=c)).card := by
  let e : {x : ↥S // f x.val=c} ≃ ↥(S.filter (fun x => f x=c)) :=
    ⟨fun x => ⟨x.val.val,mem_filter.mpr ⟨x.val.property,x.property⟩⟩,
      fun y => ⟨⟨y.val,(mem_filter.mp y.property).1⟩,(mem_filter.mp y.property).2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_coe]

private theorem names_count (f : Nat → Nat) (c : Nat) :
    Fintype.card {i : Fin 54 // f i.val=c}=(all.map f).count c := by
  let e : {i : Fin 54 // f i.val=c} ≃ ↥((range 54).filter (fun i => f i=c)) :=
    ⟨fun i => ⟨i.val.val,mem_filter.mpr ⟨mem_range.mpr i.val.isLt,i.property⟩⟩,
      fun y => ⟨⟨y.val,mem_range.mp (mem_filter.mp y.property).1⟩,(mem_filter.mp y.property).2⟩,fun _ => rfl,fun _ => rfl⟩
  have hn : all.Nodup := List.nodup_range' ..
  rw [Fintype.card_congr e,Fintype.card_coe,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hn.filter _)]
  congr 1
  ext i
  simp [all,vertices,Function.comp_def]

include R in
theorem population (hu : G.degree u=5) (c : Nat) :
    Fintype.card {i : Fin 54 // coordName (rootRecipe k) i.val=c} =
    Fintype.card {v : ↥(active G) // A.color hu tag v.val=c} := by
  obtain ⟨site,rfl⟩ := code_surj c
  rw [names_count,subtype_card,A.color_eq_region,R.pop_region,(facts (k:=k)).2.2.1]

private theorem colors_out (hu : G.degree u=5) (ts : List Nat) (anchor : Nat → V) :
    (Side.colors (ts.map (12+·))).points G (A.color hu tag) anchor=groups G u tag ts := by
  ext x
  simp only [Side.points,groups,mem_filter,List.mem_map]
  constructor
  · rintro ⟨hx,t,ht,he⟩
    have h : (Site.outside t).code=(A.site hu tag x).code := he
    have hh := A.site_mem hu tag hx
    rw [← Site.code_inj h] at hh
    exact ⟨(mem_filter.mp hh).1,(mem_filter.mp hh).2 ▸ ht⟩
  · rintro ⟨hx,ht⟩
    have hz : x∈A.region tag (.outside (tag x)) := mem_filter.mpr ⟨hx,rfl⟩
    exact ⟨A.region_active hu tag _ hz,tag x,ht,congrArg Site.code (A.site_of_region hu tag hz).symm⟩

private theorem colors_one (hu : G.degree u=5) (s : Site) (anchor : Nat → V) :
    (Side.colors [s.code]).points G (A.color hu tag) anchor=A.region tag s := by
  simpa only [Side.points,List.mem_singleton] using A.color_eq_region hu tag s

include R in
private theorem incident_demand (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5)
    (hm : G.edgeFinset.card=135) (hu : G.degree u=5) (v : Fin 5) (anchor : Nat → V) :
    let s := rootRecipe k
    let left := if s.incidence[v.val]! != 0 then [7+v.val] else []
    let right := ((List.range 5).filter (fun w => w != v.val && s.incidence[w]! != 0)).map (7+·)
    cross G ((Side.colors left).points G (A.color hu tag) anchor)
      ((Side.colors right).points G (A.color hu tag) anchor)=s.incidence[v.val]! := by
  let s := rootRecipe k
  let W := ((List.range 5).filter (fun w => w != v.val && s.incidence[w]! != 0)).map (7+·)
  let T := (Side.colors W).points G (A.color hu tag) anchor
  by_cases hi : s.incidence[v.val]! ≠ 0
  · have hne : (s.incidence[v.val]! != 0)=true := bne_iff_ne.mpr hi
    change cross G ((Side.colors (if s.incidence[v.val]! != 0 then [7+v.val] else [])).points G (A.color hu tag) anchor) T=s.incidence[v.val]!
    rw [if_pos hne]
    change cross G ((Side.colors [(Site.child v).code]).points G (A.color hu tag) anchor) T=_
    rw [colors_one,← R.inc,A.inc_eq]
    unfold cross
    apply sum_congr rfl
    intro x hx
    congr 1
    ext y
    simp only [mem_nbr]
    apply and_congr_left
    intro he
    constructor
    · intro hy
      obtain ⟨hy,hw⟩ := mem_filter.mp hy
      obtain ⟨j,hj,he'⟩ := List.mem_map.mp hw
      let w : Fin 5 := ⟨j,List.mem_range.mp (List.mem_filter.mp hj).1⟩
      have hs : (Site.child w).code=(A.site hu tag y).code := he'
      have h := A.site_mem hu tag hy
      rw [← Site.code_inj hs] at h
      exact (A.mem_child.mp h).1
    · intro hy
      have hn : y∉A.shared := fun h => A.clean _ h _ (A.mem_child.mp hx).1 he.symm
      obtain ⟨w,hw,_⟩ := A.one_child hy hn
      have hne' : w≠v := fun hh => A.siblings hf hd hm hx (hh ▸ hw) he
      have hpos := A.inc_pos hw (A.mem_child.mp hx).1 he.symm
      rw [R.inc] at hpos
      have hcol := congrArg Site.code (A.site_of_region hu tag (s:=.child w) hw)
      exact mem_filter.mpr ⟨(mem_filter.mp hy).1,List.mem_map.mpr ⟨w.val,List.mem_filter.mpr
        ⟨List.mem_range.mpr w.isLt, Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (fun he => hne' (Fin.ext he)),
        bne_iff_ne.mpr (Nat.ne_of_gt hpos)⟩⟩,hcol.symm⟩⟩
  · have hh : s.incidence[v.val]! ≠ 0 → False := hi
    have hz : s.incidence[v.val]! = 0 := by omega
    simp [s] at hz
    simp [hz,Side.points,cross]

include R in
theorem number (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5)
    (hm : G.edgeFinset.card=135) (hu : G.degree u=5) (d : Demand) (h : d∈demands (rootRecipe k))
    (anchor : Nat → V) (ha : ∀ i<54,anchor i∈active G ∧ A.color hu tag (anchor i)=coordName (rootRecipe k) i) :
    cross G (d.left.points G (A.color hu tag) anchor) (d.right.points G (A.color hu tag) anchor)=d.n := by
  let s := rootRecipe k
  obtain ⟨_,_,_,hn,hp,_⟩ := facts (k:=k)
  unfold demands at h
  rcases List.mem_append.mp h with h|h
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact R.incident_demand hf hd hm hu ⟨v,List.mem_range.mp hv⟩ anchor
    · obtain ⟨⟨b,ns⟩,hb,h⟩ := List.mem_flatMap.mp h
      obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨v,n⟩,hvn,rfl⟩ := List.mem_map.mp h
      obtain ⟨h54,hcode,heq⟩ := hn b ns hb i hi
      have hbm : b∈s.bins := by
        have eq : (named s).map Prod.fst=s.bins := by
          unfold named
          generalize s.boundary=n
          generalize s.bins=bs
          induction bs generalizing n with
          | nil => rfl
          | cons z zs ih => simp [H35Recipe.attach,ih]
        rw [← eq]
        exact List.mem_map.mpr ⟨(b,ns),hb,rfl⟩
      obtain ⟨hv,_,hlist⟩ := hp b hbm v n hvn
      let w : Fin 5 := ⟨v,hv⟩
      have he : (A.site hu tag (anchor i)).code=(Site.outside b.tag).code := (ha i h54).2.trans hcode
      have hh := A.site_mem hu tag (ha i h54).1
      rw [Site.code_inj he] at hh
      obtain ⟨hxo,hxt⟩ := mem_filter.mp hh
      change cross G {anchor i} ((Side.colors [(Site.child w).code]).points G (A.color hu tag) anchor)=n
      rw [colors_one,cross,sum_singleton]
      change (nbr G (A.child w) (anchor i)).card=n
      rw [R.parent_count _ hxo,hxt]
      have hew : (⟨v%5,Nat.mod_lt v (by decide)⟩ : Fin 5)=w := Fin.ext (Nat.mod_eq_of_lt hv)
      exact hew ▸ hlist
  · obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp h
    cases hn : r.count with
    | none => simp [hn] at he
    | some n =>
      simp only [hn,Option.map_some,Option.some.injEq] at he
      subst d
      rw [show _=groups G u tag r.left from colors_out hu r.left anchor,
        show _=groups G u tag r.right from colors_out hu r.right anchor]
      exact R.cross_count r hr n hn

include R in
theorem localModel (hf : ¬Erdos934.HasFarEdges G 3) (hd : ∀v,G.degree v≤5)
    (hm : G.edgeFinset.card=135) (hu : G.degree u=5) :
    LocalModel G k (A.color hu tag) := by
  refine ⟨R.population hu,?_,R.number hf hd hm hu⟩
  intro x hx y hy
  have h := R.fixed hf hd hm (facts (k:=k)).2.2.2.2.2 hu hx hy
  exact h

end
end H35Label.Realizes
