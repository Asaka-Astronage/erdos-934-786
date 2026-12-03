import H35SquareMap

namespace H35SquareMap
open H35Enum H35Label H35Recipe H35SquareGraph
theorem zero_pairs {d : H35Sq.Shape} {x y : Nat} (h : H35Sq.zeroOK d x y=true) :
    (x,y)∈zeros d ∨ (y,x)∈zeros d := by
  obtain ⟨q,hq,⟨hx,hy⟩|⟨hx,hy⟩⟩ := H35Sq.zero_pair.mp h
  · exact Or.inl (List.mem_flatMap.mpr ⟨q,List.mem_range.mpr hq,List.mem_product.mpr ⟨hx,hy⟩⟩)
  · exact Or.inr (List.mem_flatMap.mpr ⟨q,List.mem_range.mpr hq,List.mem_product.mpr ⟨hy,hx⟩⟩)

theorem unpack (r : Fin 5) (w : H35Sq.Rename) (hw : H35Sq.validRename w=true) :
    let rep := H35Sq.cert.reps[r.val]!
    let p := H35Enum.cert.perms[w.1]!
    let o := H35Sq.cert.orders[w.2]!
    let d := H35Sq.mapped p o rep.cfg
    let s := square rep
    let ks := digits p rep.counts
    let f := back p o
    let g := fwd p o
    (∀ t<24,f t<24 ∧ g t<24 ∧ f (g t)=t ∧ g (f t)=t ∧ pop d ks t=(bin s (f t)).size ∧ (bin s (f t)).shared=H35Sq.special t) ∧
    (∀ v : Fin 5, let j := H35I3Map.dir p v
      (j.val<2 ↔ v.val<2) ∧ (if j.val<2 then 15 else 16)-used d ks j.val=s.incidence[v.val]! ∧
      ∀ t<24, pop d ks t=0 ∨ pathVec (H35Sq.description d t) j.val-(H35Sq.special t && j.val<2).toNat=listed s (f t) v) ∧
    (∀ x y, H35Sq.zeroOK d x y=true → outerMix s (f x) (f y)=true) ∧
    (∀ e∈d.es,outerMix s (f (e/24)) (f (e%24))=true) ∧
    (∀ z∈s.rules, ∀ n, z.count=some n → (∀ x y,H35Sq.zeroOK d x y=true → H35I3Map.ruleWeight f z x y=0) ∧
      (d.es.map (fun e => H35I3Map.ruleWeight f z (e/24) (e%24))).sum=n) ∧
    (∀ b∈s.bins,b.tag<24) := by
  have h := table_for r w hw
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    true_implies,List.mem_range,beq_iff_eq,decide_eq_decide] at h
  obtain ⟨⟨⟨⟨⟨ht,hd⟩,hz⟩,hp⟩,hr⟩,hb⟩ := h
  refine ⟨?_,?_,?_,hp,?_,hb⟩
  · intro t h; obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ht t h
    exact ⟨a,b,c,d,e,f⟩
  · intro v; obtain ⟨⟨a,b⟩,c⟩ := hd v; exact ⟨by simpa using a,b,c⟩
  · intro x y h; rcases zero_pairs h with h|h
    · exact hz _ h
    · exact (outerMix_comm ..).trans (hz _ h)
  · intro z h n hn; have hh := hr z h
    simp only [hn,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at hh
    refine ⟨?_,hh.2⟩
    intro x y he; rcases zero_pairs he with h|h
    · exact hh.1 _ h
    · exact (H35I3Map.ruleWeight_comm ..).trans (hh.1 _ h)
end H35SquareMap
