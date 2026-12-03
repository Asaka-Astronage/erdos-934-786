import H35SquareDegree
import H35SquareSides
namespace H35SquareGraph.Root
open H35 H35Chart H35Enum H35Sq H35Label Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (R : Root G u)

theorem cross_reverse (S T : Finset V) : cross G S T=cross G T S := by
  simp only [cross,nbr,card_filter]
  rw [sum_comm]; simp only [G.adj_comm]

theorem sum_groups (ts : List Nat) (hn : ts.Nodup) (f : V → Nat) :
    (∑ x∈groups G u R.tag ts,f x)=(ts.map (fun t => ∑ x∈R.fiber t,f x)).sum := by
  induction ts with
  | nil => simp [groups]
  | cons t ts ih =>
    have he : groups G u R.tag (t::ts)=R.fiber t ∪ groups G u R.tag ts := by
      ext x; simp [groups,fiber,and_or_left]
    have hd : Disjoint (R.fiber t) (groups G u R.tag ts) :=
      disjoint_left.mpr (fun x hx hy => (List.nodup_cons.mp hn).1 ((mem_filter.mp hx).2 ▸ (mem_filter.mp hy).2))
    rw [he,sum_union hd,ih (List.nodup_cons.mp hn).2]; rfl

def block (q : Nat) (r : Bool) := groups G u R.tag (side R.base q r)
def stub (t : Nat) := 5-pa (description R.base t)-H35Sq.degree R.edgeList t

theorem zero_degree (H : Hyp G u) {q t : Nat} {r : Bool} (hq : q<10) (ht : t∈side R.base q r) :
    cross G (R.fiber t) (R.block q (!r)) + H35Sq.degree R.edgeList t=R.count t*(5-pa (description R.base t)) := by
  rw [cross,R.degree_sum H,← sum_add_distrib]
  have hh (x : V) (hx : x∈R.fiber t) :
      (nbr G (R.block q (!r)) x).card+(posNbr (G:=G) (u:=u) x).card=5-pa (description R.base t) := by
    obtain ⟨hu,htx⟩ := mem_filter.mp hx
    let N := nbr G (outer G u) x
    have he : nbr G (R.block q (!r)) x=N.filter (fun y => orient x y∉positiveEdges G u) := by
      ext y
      simp only [mem_nbr,block,groups,mem_filter,N]
      constructor
      · rintro ⟨⟨hy,hs⟩,ha⟩
        have hz := (opposite hq (htx.symm ▸ ht)).mpr hs
        have hh := ((R.available H hu hy ha).2.2 hz).1
        refine ⟨⟨hy,ha⟩,fun hp => ?_⟩
        have h := (mem_filter.mp hp).2
        rw [orient_excess,hh] at h; omega
      · rintro ⟨⟨hy,ha⟩,hn⟩
        have hz := (R.available H hu hy ha).2.1 hn
        exact ⟨⟨hy,(opposite hq (htx.symm ▸ ht)).mp hz⟩,ha⟩
    have hc := card_filter_add_card_filter_not (s:=N) (p:=fun y => orient x y∈positiveEdges G u)
    rw [he,← htx,R.a_at H hu]
    change _ + (N.filter _).card=_
    change (N.filter _).card+(N.filter _).card=b G u x at hc
    have hb := ab_eq G H.near H.max_degree H.edges hu
    omega
  rw [sum_congr rfl hh]; simp [count]

theorem extra_one (H : Hyp G u) {q t : Nat} {r : Bool} (ht : t∈extraSide R.base q r) : R.count t=1 := by
  have hh := extra_side_mem ht
  rw [count,show t=20+(t-20) by omega,R.sp_fiber H _ (by omega),card_singleton]

theorem block_card (H : Hyp G u) {q : Nat} (hq : q<10) (r : Bool) :
    (R.block q r).card=R.count (principal q r)+(extraSide R.base q r).length := by
  have hh := R.sum_groups _ (side_nodup R.base hq r) (fun _ => 1)
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one,side_cons,List.map_cons,List.sum_cons] at hh
  rw [← side_cons R.base q r] at hh
  change (R.block q r).card=R.count _+_ at hh
  rw [hh]; congr 1
  change ((extraSide R.base q r).map R.count).sum=_
  rw [List.map_congr_left (l:=extraSide R.base q r) (g:=fun _ => 1) (fun t ht => R.extra_one H ht)]
  simp

theorem extra_cross (H : Hyp G u) {q : Nat} (hq : q<10) (r : Bool) :
    cross G (groups G u R.tag (extraSide R.base q r)) (R.block q (!r))=((extraSide R.base q r).map R.stub).sum := by
  rw [cross,R.sum_groups _ (extra_nodup ..)]
  apply congrArg List.sum; apply List.map_congr_left
  intro t ht
  have hs := R.zero_degree H hq (r:=r) (t:=t) (side_cons .. ▸ List.mem_cons_of_mem _ ht)
  rw [R.extra_one H ht,one_mul] at hs
  change cross G (R.fiber t) _=_
  unfold stub; omega

theorem extra_bound (H : Hyp G u) {q : Nat} (hq : q<10) (r : Bool) :
    ((extraSide R.base q r).map R.stub).sum≤(R.block q (!r)).card := by
  rw [← R.extra_cross H hq r,cross_reverse,cross]
  calc
    _ ≤ ∑ _x∈R.block q (!r),1 := by
      apply sum_le_sum; intro x hx
      apply le_trans (card_le_card (t:=nbr G R.X x) ?_) ((square_budget G H.near H.max_degree H.edges R.square).one_neighbor _ (mem_filter.mp hx).1)
      intro y hy; obtain ⟨hy,ha⟩ := (mem_nbr G).mp hy
      obtain ⟨hu,ht⟩ := mem_filter.mp hy
      have hh := extra_side_mem ht
      exact (mem_nbr G).mpr ⟨(R.tag_info H hu).2.2.mp (by simp [H35Sq.special,hh.1,hh.2]),ha⟩
    _ = _ := by simp

theorem side_balance (H : Hyp G u) {q : Nat} (hq : q<10) (r : Bool) :
    cross G (R.block q r) (R.block q (!r)) + H35Sq.degree R.edgeList (principal q r) =
      (if r then 2 else 3)*R.count (principal q r)+((extraSide R.base q r).map R.stub).sum := by
  have hc := R.sum_groups _ (side_nodup R.base hq r) (fun x => (nbr G (R.block q (!r)) x).card)
  change cross G (R.block q r) (R.block q (!r))=_ at hc
  rw [side_cons,List.map_cons,List.sum_cons] at hc
  have hs := R.sum_groups _ (extra_nodup R.base q r) (fun x => (nbr G (R.block q (!r)) x).card)
  change cross G _ _=_ at hs
  rw [← hs,R.extra_cross H hq r] at hc
  have hp := R.zero_degree H hq (side_cons R.base q r ▸ List.mem_cons_self)
  have hpa : 5-pa (description R.base (principal q r))=(if r then 2 else 3) := by
    cases r
    · have hh := (ordinary_checked ⟨q,by omega⟩).1
      simpa [principal,description,show q<20 by omega,hq] using congrArg (5-·) hh
    · have hh := (ordinary_checked ⟨10+q,by omega⟩).1
      simpa [principal,description,show 10+q<20 by omega] using congrArg (5-·) hh
  rw [hpa,Nat.mul_comm] at hp
  change cross G _ _=cross G _ _+_ at hc
  omega

theorem group_fits (H : Hyp G u) {q : Nat} (hq : q<10) :
    let k := R.count q
    let l := R.count (10+q)
    let g := group R.cfg q
    numberRight g k=l ∧ fits g k=true := by
  let g := group R.cfg q
  let k := R.count q
  let l := R.count (10+q)
  let L := R.block q false
  let T := R.block q true
  let z := cross G L T
  have hL : z+g.leftPos=3*k+g.leftStub := R.side_balance H hq false
  have hR := R.side_balance H hq true
  change cross G T L+g.rightPos=2*l+g.rightStub at hR
  rw [cross_reverse] at hR
  have hLe := R.zero_degree H hq (r:=false) (left_mem.mpr (Or.inl rfl) : q∈side R.base q false)
  have hRe := R.zero_degree H hq (r:=true) (right_mem.mpr (Or.inl rfl) : 10+q∈side R.base q true)
  have hpL : pa (description R.base q)=2 := by
    simpa [description,show q<20 by omega,hq] using (ordinary_checked ⟨q,by omega⟩).1
  have hpR : pa (description R.base (10+q))=3 := by
    simpa [description,show 10+q<20 by omega] using (ordinary_checked ⟨10+q,by omega⟩).1
  rw [hpL] at hLe; rw [hpR] at hRe
  have h0 : g.leftPos≤3*k := by change H35Sq.degree R.edgeList q≤3*R.count q; omega
  have h1 : g.rightPos≤2*l := by change H35Sq.degree R.edgeList (10+q)≤2*R.count (10+q); omega
  change z+g.rightPos=2*l+g.rightStub at hR
  have hN : numberRight g k=l := by unfold numberRight; omega
  have hm : L.card=k+g.nl := R.block_card H hq false
  have hn : T.card=l+g.nr := R.block_card H hq true
  have hls : g.leftStub≤T.card := R.extra_bound H hq false
  have hrs : g.rightStub≤L.card := R.extra_bound H hq true
  have ha := group_pairs_square G H.near H.max_degree H.edges L T
  have hb := group_pairs_square G H.near H.max_degree H.edges T L
  rw [cross_reverse] at hb
  have hprod : z≤L.card*T.card := by
    have h := sum_le_sum (s:=L) (fun x _ => card_le_card (filter_subset (G.Adj x) T))
    simpa [z,cross,nbr] using h
  rw [Nat.choose_two_right] at ha hb
  change z≤_ at ha hb
  rw [hm,hn] at ha hb hprod
  rw [hm] at hrs; rw [hn] at hls
  refine ⟨hN,?_⟩
  change fits g k=true
  simp only [fits,hN,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  omega

end
end H35SquareGraph.Root
