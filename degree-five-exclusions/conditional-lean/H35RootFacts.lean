import H35DemandDefs
import H35Inner

namespace H35Label
open H35 H35SAT H35Recipe H35Chart Finset SimpleGraph
open scoped BigOperators

def listed (s : Recipe) (t : Nat) (v : Fin 5) :=
  (((bin s t).parents.find? (fun z => z.1==v.val)).map Prod.snd).getD 0
def outerMix (s : Recipe) (t z : Nat) :=
  s.rules.any (fun r => (r.left.contains t && r.right.contains z) || (r.left.contains z && r.right.contains t))
theorem outerMix_comm (s : Recipe) (t z : Nat) : outerMix s t z=outerMix s z t := by
  simp only [outerMix,Bool.or_comm]

def expectedPop (s : Recipe) (c : Nat) :=
  if c<6 then 1 else if c=6 then s.square.toNat else if c<12 then
    if s.square && c<9 then 3 else 4 else (bin s (c-12)).size

def factsCheck (k : Fin 50) : Bool :=
  let s := rootRecipe k
  let ts := all.map (coordName s)
  ts.all (· < 39) && s.bins.all (fun b => b.tag<27) &&
    (List.range 39).all (fun c => ts.count c == expectedPop s c) &&
    (named s).all (fun (b,ns) => ns.all fun i => i<54 && coordName s i == 12+b.tag && decide (bin s b.tag=b)) &&
    s.bins.all (fun b => b.parents.all (fun (v,n) => v<5 && n != 0 && listed s b.tag ⟨v%5,by omega⟩==n)) &&
    (List.range 27).all (fun t => (List.finRange 5).all fun v =>
      ((bin s t).parents.any (fun z => z.1==v.val)) == (listed s t v != 0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem facts_checked : ∀ k, factsCheck k=true := by decide +kernel

theorem facts {k : Fin 50} :
    let s := rootRecipe k
    (∀ i<54, coordName s i<39) ∧ (∀ b∈s.bins,b.tag<27) ∧
    (∀ c, (all.map (coordName s)).count c=expectedPop s c) ∧
    (∀ b ns, (b,ns)∈named s → ∀ i∈ns,i<54 ∧ coordName s i=12+b.tag ∧ bin s b.tag=b) ∧
    (∀ b∈s.bins, ∀ v n, (v,n)∈b.parents → v<5 ∧ n≠0 ∧ listed s b.tag ⟨v%5,by omega⟩=n) ∧
    (∀ t (v : Fin 5), ((bin s t).parents.any (fun z => z.1==v.val))=(listed s t v != 0)) := by
  let s := rootRecipe k
  have h := facts_checked k
  simp only [factsCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq,List.mem_range,
    List.mem_finRange,true_implies] at h
  obtain ⟨⟨⟨⟨⟨hc,hb⟩,hcount⟩,hn⟩,hp⟩,hl⟩ := h
  have hc' (i : Nat) (hi : i<54) : coordName s i<39 := hc _ (List.mem_map.mpr ⟨i,mem_all.mpr hi,rfl⟩)
  have hout (t : Nat) (ht : 27≤t) : bin s t=default := by
    have hh : s.bins.find? (fun b => b.tag==t)=none := by
      apply List.find?_eq_none.mpr
      intro b hm
      have := hb b hm
      simp [show b.tag ≠ t by omega]
    simp [bin,hh]
  refine ⟨hc',hb,?_,(fun b ns hbn => fun i hi => and_assoc.mp (hn _ hbn i hi)),(fun b hbn v n hpn => and_assoc.mp (hp b hbn _ hpn)),?_⟩
  · intro c
    by_cases hh : c<39
    · exact hcount c hh
    · have hnot : c∉all.map (coordName s) := by
        rintro hm
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
        exact hh (hc' i (mem_all.mp hi))
      have hc0 := List.count_eq_zero.mpr hnot
      have hbin := hout (c-12) (by omega)
      simpa [expectedPop,show ¬c<6 by omega,show c≠6 by omega,show ¬c<12 by omega,hbin,s,show (default : Bin).size=0 by rfl] using hc0
  · intro t v
    by_cases ht : t<27
    · exact hl t ht v
    · have hbin := hout t (by omega)
      change ((bin s t).parents.any _) = (listed s t v != 0)
      unfold listed
      rw [hbin]
      rfl

end H35Label
