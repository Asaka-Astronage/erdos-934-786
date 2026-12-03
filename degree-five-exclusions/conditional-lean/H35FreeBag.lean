import H35FreeLayout
import H35Mix

namespace H35FreeGraph
open H35 H35Chart H35Enum Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

def satPairs (s : H35Free.Shape) := s.sat.zipIdx.map (fun (t,i) => (t%20,20+i))
def jointPair (s : H35Free.Shape) : List (Nat×Nat) := if s.joint=[] then [] else [(22,23)]
def expected (s : H35Free.Shape) := s.rr.map rrDecode ++ satPairs s ++ jointPair s

theorem orient_swap (x y : V) : orient x y=orient y x := by
  by_cases h : x=y
  · simp [h]
  · have hn : rank x≠rank y := fun he => h (rank_injective he)
    unfold orient
    split <;> split <;> first | rfl | omega

namespace Layout
variable {F : Frame G u} (L : Layout F)

def eTag (e : V×V) := (min (L.tag e.1) (L.tag e.2), max (L.tag e.1) (L.tag e.2))
def satEdges := L.sat.map (fun x => orient x (mate G u x))
def jointEdges : List (V×V) := match L.joint with
  | x::y::_ => [orient x y]
  | _ => []
def posList := F.rrSet.toList ++ L.satEdges ++ L.jointEdges

theorem eTag_orient (x y : V) : L.eTag (orient x y)=L.eTag (x,y) := by
  unfold orient; split <;> simp [eTag,min_comm,max_comm]

theorem rr_tags (H : Geometry G u) {e : V×V} (he : e∈F.rrSet) :
    a G u e.1=3 ∧ a G u e.2=3 ∧ L.eTag e=F.tagEdge e := by
  obtain ⟨he,h1,h2,h3,h4⟩ := mem_filter.mp he
  obtain ⟨hx,hy,hadj,ho⟩ := (mem_edgesIn G).mp (mem_filter.mp he).1
  have hax : a G u e.1=3 := by
    by_contra hn
    by_cases h2' : a G u e.1=2
    · have ht := F.tag_ordinary H.hb (Or.inl h2') (H.distinct_dirs _ hx); omega
    · simp [Frame.tag,hn,h2'] at h2
  have hay : a G u e.2=3 := by
    by_contra hn
    by_cases h2' : a G u e.2=2
    · have ht := F.tag_ordinary H.hb (Or.inl h2') (H.distinct_dirs _ hy); omega
    · simp [Frame.tag,hn,h2'] at h4
  exact ⟨hax,hay,by simp [eTag,Frame.tagEdge,(L.ordinary H hx (Or.inr hax)).1,(L.ordinary H hy (Or.inr hay)).1]⟩

theorem sat_data (H : Geometry G u) {x : V} (hx : x∈L.sat) :
    x∈level G u 4 ∧ mate G u x∈outer G u ∧ G.Adj x (mate G u x) ∧
    (a G u (mate G u x)=2 ∨ a G u (mate G u x)=3) := by
  have hm := (L.mem_sat _).mp hx
  have hx4 := (mem_sdiff.mp (mem_filter.mp hm).1).1
  exact ⟨hx4,(H.mate_adj hx4).1,(H.mate_adj hx4).2,H.sat_neighbor hm⟩

theorem joint_data (H : Geometry G u) {x y : V} (hj : L.joint=[x,y]) :
    x∈level G u 4 ∧ y∈level G u 4 ∧ G.Adj x y ∧ x≠y ∧ mate G u x=y := by
  have hx := (L.mem_joint x).mp (by simp [hj])
  have hy := (L.mem_joint y).mp (by simp [hj])
  have hx4 := (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hy4 := (mem_sdiff.mp (mem_filter.mp hy).1).1
  have hne : x≠y := by have := L.joint_nodup; simpa [hj] using this
  have hh := H.joined_pair hx
  have hy' : y∈({x,mate G u x} : Finset _) := hh.2.1 ▸ hy
  have he : y=mate G u x := mem_singleton.mp ((mem_insert.mp hy').resolve_left hne.symm)
  exact ⟨hx4,hy4,he ▸ (H.mate_adj hx4).2,hne,he.symm⟩

theorem endpoints_sat (H : Geometry G u) {e : V×V} (he : e∈L.satEdges) :
    (a G u e.1=4 ∧ (a G u e.2=2 ∨ a G u e.2=3)) ∨
    (a G u e.2=4 ∧ (a G u e.1=2 ∨ a G u e.1=3)) := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  obtain ⟨hx4,_,_,hy⟩ := L.sat_data H hx
  have hh := (mem_filter.mp hx4).2
  unfold orient; split <;> simp_all

theorem endpoints_joint (H : Geometry G u) {e : V×V} (he : e∈L.jointEdges) :
    a G u e.1=4 ∧ a G u e.2=4 := by
  rcases L.joint_form with hj|⟨x,y,hj,_⟩
  · simp [jointEdges,hj] at he
  · have h := L.joint_data H hj
    obtain rfl : e=orient x y := by simpa [jointEdges,hj] using he
    have hx := (mem_filter.mp h.1).2
    have hy := (mem_filter.mp h.2.1).2
    unfold orient; split <;> simp_all

theorem nodup_pos (H : Geometry G u) : L.posList.Nodup := by
  have hs : L.satEdges.Nodup := by
    apply List.Nodup.map_on _ L.sat_nodup
    intro x hx y hy he
    rcases orient_eq_iff he with h|h
    · exact h.1
    · have h4 := (mem_filter.mp (L.sat_data H hx).1).2
      have h23 := (L.sat_data H hy).2.2.2
      rw [h.1] at h4
      omega
  have hj : L.jointEdges.Nodup := by rcases L.joint_form with h|⟨x,y,h,_⟩ <;> simp [jointEdges,h]
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨F.rrSet.nodup_toList,hs,?_⟩,hj,?_⟩
  · intro x hx y hy he
    subst y
    have h1 := L.rr_tags H (mem_toList.mp hx)
    have h2 := L.endpoints_sat H hy
    omega
  · intro x hx y hy he
    subst y
    have h1 := L.endpoints_joint H hy
    rcases List.mem_append.mp hx with hr|hs
    · have hh := L.rr_tags H (mem_toList.mp hr); omega
    · have hh := L.endpoints_sat H hs; omega

theorem pos_mem (H : Geometry G u) (e : V×V) : e∈L.posList ↔ e∈positiveEdges G u := by
  have posAt {x y : V} (hx : x∈outer G u) (hy : y∈outer G u) (he : G.Adj x y) :
      orient x y ∈ positiveEdges G u ↔ 5<a G u x+a G u y := by
    simp [positiveEdges,orient_mem G hx hy he,orient_excess,weight_of_B_zero G H.hb]
  have special_link {x y : V} (hx : x∈level G u 4) (hy : y∈outer G u) (he : G.Adj x y) (hy2 : 2≤a G u y) :
      orient x y ∈ L.satEdges ∨ orient x y ∈ L.jointEdges := by
    have heq := H.neighbor_mate hx hy he
    have hnl : x∉leaves G u := by
      rintro h
      obtain ⟨c,hc⟩ := (mem_filter.mp h).2
      obtain ⟨hc,hxc⟩ := (mem_nbr G).mp hc
      have hc' := H.neighbor_mate hx (mem_filter.mp hc).1 hxc
      have ha := (mem_filter.mp hc).2
      rw [← heq] at hc'; rw [hc'] at ha; omega
    have hr : x∈rest G u := mem_sdiff.mpr ⟨hx,hnl⟩
    by_cases hy4 : a G u y=4
    · right
      have hj := (L.mem_joint _).mpr (mem_filter.mpr ⟨hr,heq ▸ hy4⟩)
      rcases L.joint_form with h|⟨w,z,h,hne,_⟩
      · simp [h] at hj
      · have hh := L.joint_data H h
        simp only [h,List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with hj|hj
        · subst x
          simp [jointEdges,h,heq.trans hh.2.2.2.2]
        · subst x
          have hy' : y=w := heq.trans (H.neighbor_mate hh.2.1 (mem_filter.mp hh.1).1 hh.2.2.1.symm).symm
          simp [jointEdges,h,hy',orient_swap z w]
    · left
      have hs := (L.mem_sat _).mpr (mem_filter.mpr ⟨hr,heq ▸ hy4⟩)
      exact List.mem_map.mpr ⟨x,hs,by rw [heq]⟩
  simp only [posList,List.mem_append,mem_toList]
  constructor
  · rintro ((h|h)|h)
    · exact (mem_filter.mp h).1
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      obtain ⟨hx4,hy,he,h23⟩ := L.sat_data H hx
      have ha := (mem_filter.mp hx4).2
      exact (posAt (mem_filter.mp hx4).1 hy he).mpr (by omega)
    · rcases L.joint_form with hj|⟨x,y,hj,_⟩
      · simp [jointEdges,hj] at h
      · obtain rfl : e=orient x y := by simpa [jointEdges,hj] using h
        obtain ⟨hx,hy,he,_⟩ := L.joint_data H hj
        have ha := (mem_filter.mp hx).2
        have hb := (mem_filter.mp hy).2
        exact (posAt (mem_filter.mp hx).1 (mem_filter.mp hy).1 he).mpr (by omega)
  · intro hp
    obtain ⟨hx,hy,he,ho⟩ := (mem_edgesIn G).mp (mem_filter.mp hp).1
    have hor : orient e.1 e.2=e := by simp [orient,ho]
    have hn := (posAt hx hy he).mp (by rw [hor]; exact hp)
    have hxpos : 0<b G u e.1 := card_pos.mpr ⟨_,(mem_nbr G).mpr ⟨hy,he⟩⟩
    have hypos : 0<b G u e.2 := card_pos.mpr ⟨_,(mem_nbr G).mpr ⟨hx,he.symm⟩⟩
    have hxa := H.degree _ hx
    have hya := H.degree _ hy
    by_cases hx4 : a G u e.1=4
    · have h := special_link (mem_filter.mpr ⟨hx,hx4⟩) hy he (by omega)
      rw [hor] at h; tauto
    by_cases hy4 : a G u e.2=4
    · have h := special_link (mem_filter.mpr ⟨hy,hy4⟩) hx he.symm (by omega)
      rw [orient_swap,hor] at h; tauto
    have h3x : a G u e.1=3 := by omega
    have h3y : a G u e.2=3 := by omega
    have ha := F.tag_ordinary H.hb (Or.inr h3x) (H.distinct_dirs _ hx)
    have hb := F.tag_ordinary H.hb (Or.inr h3y) (H.distinct_dirs _ hy)
    exact Or.inl (Or.inl (mem_filter.mpr ⟨hp,by omega⟩))

theorem pos_perm (H : Geometry G u) : L.posList.Perm (positiveEdges G u).toList :=
  (List.perm_ext_iff_of_nodup (L.nodup_pos H) (positiveEdges G u).nodup_toList).mpr
    (fun e => (L.pos_mem H e).trans mem_toList.symm)

theorem bag (H : Geometry G u) : ((positiveEdges G u).toList.map L.eTag).Perm (expected L.config) := by
  apply ((L.pos_perm H).symm.map L.eTag).trans
  simp only [posList,List.map_append,expected]
  apply List.Perm.append
  · apply List.Perm.append
    · have hh : F.rrSet.toList.map L.eTag=F.rrSet.toList.map F.tagEdge :=
        List.map_congr_left (fun e he => (L.rr_tags H (mem_toList.mp he)).2.2)
      rw [hh]; exact F.rr_bag
    · apply List.Perm.of_eq
      apply List.ext_getElem
      · simp [satEdges,satPairs,config]
      · intro i h1 h2
        have hi : i<L.sat.length := by simpa [satEdges] using h1
        let x := L.sat[i]
        have hx : x∈L.sat := List.getElem_mem hi
        obtain ⟨_,hy,_,h23⟩ := L.sat_data H hx
        have htag := L.ordinary H hy h23
        have hidx : L.sat.idxOf x=i := L.sat_nodup.idxOf_getElem ..
        have hcode : satCode F x%20=F.tag (mate G u x) := by unfold satCode; omega
        have hst := L.sat_tag hx
        simp [satEdges,satPairs,config,List.getElem_map,List.getElem_zipIdx,L.eTag_orient]
        change (min (L.tag x) (L.tag (mate G u x)),max (L.tag x) (L.tag (mate G u x)))=_
        rw [hst,hidx,htag.1]
        have hle : F.tag (mate G u x) ≤ 20+i := by omega
        simpa [min_eq_right hle,max_eq_left hle] using congrArg (fun n => (n,20+i)) hcode.symm
  · rcases L.joint_form with hj|⟨x,y,hj,hne,_⟩
    · simp [jointEdges,jointPair,config,hj]
    · have hx := L.joint_tag (x:=x) (by simp [hj])
      have hy := L.joint_tag (x:=y) (by simp [hj])
      have hv : L.eTag (orient x y)=(22,23) := by
        rw [L.eTag_orient]; simp [eTag,hx,hy,hj,hne,hne.symm]
      simp [jointEdges,jointPair,config,hj,hv]

end Layout
end
end H35FreeGraph
