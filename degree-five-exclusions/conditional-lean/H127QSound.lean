import H127QState
namespace H127Q
open H127Circuit H127SAT H127Fine H35Gadgets
variable {q : Family} {W : State} (H : Witness q W)
lemma guarded {g : Nat→Bool} {a : Wire} {c : Row}
    (h : val g a=true → clauseTrue (Node.read g) c) : clauseTrue (Node.read g) (a.neg::c) := by
  apply (row_iff ..).mpr
  by_cases ha : val g a=true
  · obtain ⟨l,hl,hv⟩ := (row_iff ..).mp (h ha)
    exact ⟨l,List.mem_cons_of_mem _ hl,hv⟩
  · exact ⟨_,List.mem_cons_self,simp_val ha⟩
where simp_val {g : Nat→Bool} {a : Wire} (ha : ¬val g a=true) : val g a.neg=true := by simp [ha]

include H
lemma edges_sound : ∀ c∈edgeRows q,clauseTrue (Node.read W.assignment) c := by
  rintro c hc
  obtain ⟨x,hx,hc⟩ := List.mem_flatMap.mp hc
  rcases List.mem_append.mp hc with hc|hc
  · rcases List.mem_append.mp hc with hc|hc
    · have he : (external q x).countP (val W.assignment)=5-deg q x := by
        simp only [external,List.countP_append,List.countP_map,Function.comp_def,edge_eval,countP_flat,flow_count H x hx]
        exact H.ex_degree x hx
      exact bounds_sound (by omega) (by omega) c hc
    · obtain ⟨y,hy,hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨hy,hlt⟩ := List.mem_filter.mp hy
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
      apply guarded; intro ha
      change val W.assignment (edgeBit x y)=true at ha
      have hh := H.adjacent x hx y hy (of_decide_eq_true hlt) (by simpa only [edge_eval,directed] using ha) i
      simpa [row_iff,sel_eval W _ x _ (H.belong x hx),sel_eval W _ y _ (H.belong y hy)] using hh
  · obtain ⟨j,_,hc⟩ := List.mem_flatMap.mp hc
    rcases List.mem_append.mp hc with hc|hc
    · exact mono_sound _ _ (link_eval W x j) c hc
    · obtain ⟨⟨b,k⟩,hb,hc⟩ := List.mem_flatMap.mp hc
      have hk := List.mk_mem_zipIdx_iff_getElem?.mp hb
      have h' : k<5-deg q x := by
        by_contra! h
        simp [flow,List.getElem?_eq_none,h] at hk
      have he : b=linkBit x j k := by simpa [flow,h'] using hk.symm
      subst b
      rcases List.mem_append.mp hc with hc|hc
      · obtain rfl := List.mem_singleton.mp hc
        apply guarded; intro h
        have h1 : k<W.link x j := by simpa using h
        simp [row_iff,unit_eval W j k (H.sizes j),h1.trans_le (H.link_size x hx j)]
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
        have hi' := of_decide_eq_true (List.mem_filter.mp hi).2
        apply guarded; intro h
        have h1 : k<W.link x j := by simpa using h
        have pos := H.link_cover x hx j (by omega) i hi'
        simp [row_iff,sel_eval W _ x _ (H.belong x hx),pos]

lemma group_sound : ∀ c∈groupRows q,clauseTrue (Node.read W.assignment) c := by
  intro c hc
  rcases List.mem_append.mp hc with hc|hc
  · obtain ⟨j,_,hc⟩ := List.mem_flatMap.mp hc
    rcases List.mem_append.mp hc with hc|hc
    · exact mono_sound _ _ (pair_eval W j) c hc
    · obtain ⟨a,_,hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨b,_,hc⟩ := List.mem_filterMap.mp hc
      split at hc
      next => obtain rfl := Option.some.inj hc
              apply guarded; intro ha; apply guarded; intro hb
              have h1 : W.n j=a := by simpa using ha
              have h2 : W.n (opp j)=b := by simpa using hb
              have lim := H.pair_product j
              rw [h1,h2] at lim
              simp [row_iff,pair_eval,not_lt_of_ge lim]
      next => contradiction
  · obtain ⟨j,_,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨n,_,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
    apply guarded; intro h
    have hn : W.n j=n := by simpa using h
    have cnt : (incoming q j++mate j).countP (val W.assignment)=3*n := by
      rw [List.countP_append,mate_count H,incoming,countP_flat]
      have he : ((picks q).map (fun x => (flow q x j).countP (val W.assignment))).sum=inCount q W j := by
        apply congrArg List.sum
        apply List.map_congr_left
        exact fun x hx => flow_count H x hx j
      rw [he,H.group_degree,hn]
    exact bounds_sound (by omega) (by omega) l hl

lemma avoids_sound (p : Configuration) (hp : p∈blocks q) (hn : current q W≠p) :
    clauseTrue (Node.read W.assignment) (avoid p) := by
  obtain ⟨hv,hns⟩ := of_decide_eq_true (List.mem_filter.mp hp).2
  apply (row_iff ..).mpr
  by_contra! hm
  apply hn
  have h1 (i : Nat) (hi : i<p.vectors.length) : W.vec i=p.vectors[i] := by
    have ha : (vecBit i p.vectors[i]).neg ∈ avoid p := List.mem_append_left _ <|
      List.mem_map.mpr ⟨(p.vectors[i],i),List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [hi]),rfl⟩
    simpa using hm _ ha
  have h2 (j : Group) : W.n j=p.populations[j.val]?.getD 0 := by
    have ha : (nBit j (p.populations[j.val]?.getD 0)).neg∈avoid p := List.mem_append_right _ <|
      List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
    simpa using hm _ ha
  cases p with
  | mk vs ns =>
    simp only [current,Configuration.mk.injEq]
    constructor
    · apply List.ext_getElem (by simp [picks,hv])
      intro i hi hj
      simpa [picks] using h1 i hj
    · apply List.ext_getElem (by simp [groups,hns])
      intro i hi hj
      have hi' : i<6 := by simpa [groups] using hi
      simpa [groups,hj] using h2 ⟨i,hi'⟩

theorem state_covered (unsat : ¬∃ σ,Satisfies (formulaFor q) σ) : current q W∈configs q := by
  by_contra hn
  apply unsat
  apply H127Circuit.model _ W.assignment
  intro c hc
  rcases List.mem_append.mp hc with hc|hc
  · rcases List.mem_append.mp hc with hc|hc
    · rcases List.mem_append.mp hc with hc|hc
      · rcases List.mem_append.mp hc with hc|hc
        · exact domain_sound H c hc
        · exact capacity_sound H c hc
      · exact edges_sound H c hc
    · exact group_sound H c hc
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    exact avoids_sound H p hp (fun h => hn (h ▸ (List.mem_filter.mp hp).1))
end H127Q
#print axioms H127Q.state_covered
