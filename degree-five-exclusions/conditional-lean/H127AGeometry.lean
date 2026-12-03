import H127AColor
open Finset SimpleGraph
open private H35c.mem_nbr H35c.outer_spec H35c.outer_degree H35c.second_degree_eq H35c.directions_cover
  H35c.nbr H35c.cross from H35_131c
namespace H127A
open H127 H127Number H127SAT H127Fine H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
variable (C : Context G u) (D : Naming G u) {f : Spec} (e : Id f.base ≃ ↥(live G))

structure Aligned : Prop where
  size : f.base.labels.size=51
  low : f.base.lowSecond=0
  tri : f.base.triangleFree=false
  inn : f.base.innerArcs=arcs G (B G u) (B G u)
  root : ∀ x, tag f.base x=.root ↔ vertex G e x=u
  arm : ∀ x i, tag f.base x=.spoke i ↔ vertex G e x=(D i).val
  kid : ∀ x i, (tag f.base x).branch i=true ↔ vertex G e x∈kids D i
  layer : ∀ x, (tag f.base x).second=true ↔ vertex G e x∈B G u
  outer : ∀ x, (tag f.base x).outer=true ↔ vertex G e x∈U G u
  parents : ∀ x, (tag f.base x).outer=true → get f x=counts D (vertex G e x)
  ordinary : ∀ x ds, tag f.base x=.ordinary ds → ∀ i,get f x i=(decide (i∈ds)).toNat
  noLow : ∀ x, tag f.base x≠.low

variable {D e} (L : Aligned D e)
include L
lemma outside_iff (x : Id f.base) : x∈outside f.base ↔ vertex G e x∈U G u := by
  simp [outside,sites,L.outer]
lemma second_iff (x : Id f.base) : x∈H127SAT.second f.base ↔ vertex G e x∈B G u := by
  simp [H127SAT.second,sites,L.layer]
lemma kid_iff (x : Id f.base) (i : Fin 4) : x∈children f.base i ↔ vertex G e x∈kids D i := by
  simp [children,sites,L.kid]

omit L in
lemma portion' {s : Shape} (e' : Id s ≃ ↥(live G)) (q : Id s→Bool)
    (S : Finset V) (hS : S⊆live G) (hq : ∀ i,q i=true ↔ vertex G e' i∈S)
    (x : Id s) : ((sites s).filter q).countP (matrix G e' x)=(nb G S (vertex G e' x)).card := by
  rw [List.countP_filter]
  apply named_count G e' _ _ (fun z hz => hS ((H35c.mem_nbr G).mp hz).1)
  intro i
  simp [H35c.mem_nbr,hq,and_comm]

lemma directions (x : Id f.base) (hx : x∈outside f.base) (i : Fin 4) :
    (children f.base i).countP (matrix G e x)=get f x i := by
  rw [L.parents x (List.mem_filter.mp hx).2]
  exact portion' e _ _ (fun z h => second_live G u ((H35c.mem_nbr G).mp h).1) (L.kid · i) x

lemma oc (x : Id f.base) : (outside f.base).countP (matrix G e x)=inside G u (vertex G e x) :=
  portion' e _ _ (outer_live G u) L.outer x

include C in
lemma covers {x y : Id f.base} (hx : x∈outside f.base) (hy : y∈outside f.base)
    (hxy : matrix G e x y=true) (i : Fin 4) : 0<get f x i ∨ 0<get f y i := by
  rw [L.parents x (List.mem_filter.mp hx).2,L.parents y (List.mem_filter.mp hy).2]
  have hc : dirs G u (vertex G e x) ∪ dirs G u (vertex G e y)=A G u :=
    H35c.directions_cover G C.candidate.far ((outside_iff L x).mp hx) ((outside_iff L y).mp hy)
      ((matrix_true ..).mp hxy)
  have hm := mem_union.mp (hc.symm ▸ (D i).property : (D i).val∈dirs G u (vertex G e x) ∪ dirs G u (vertex G e y))
  exact hm.imp (branch_presence (D i).property).mpr (branch_presence (D i).property).mpr

lemma kid_vector {x y : Id f.base} {i : Fin 4} (hx : (tag f.base x).branch i=true)
    (hy : (tag f.base y).outer=true) (ha : G.Adj (vertex G e x) (vertex G e y)) : 0<get f y i := by
  rw [L.parents y hy]
  exact card_pos.mpr ⟨vertex G e x,(H35c.mem_nbr G).mpr ⟨(L.kid x i).mp hx,ha.symm⟩⟩

omit L in
lemma independent {S : Finset V} (hz : arcs G S S=0) {x y : V} (hx : x∈S) (hy : y∈S) :
    ¬G.Adj x y := by
  intro had
  have hp := card_pos.mpr ⟨y,(H35c.mem_nbr G).mpr ⟨hy,had⟩⟩
  have hh := single_le_sum (f:=fun z => (nb G S z).card) (fun _ _ => Nat.zero_le _) hx
  change (nb G S x).card≤arcs G S S at hh
  exact (Nat.not_lt_of_ge (hh.trans hz.le)) (show 0<(nb G S x).card from hp)

end H127A
