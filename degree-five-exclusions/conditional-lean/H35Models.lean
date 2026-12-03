import H35CNF
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

/-! A labelled 54-vertex graph extends to a model of its rooted formula.
The geometric constraints use ordinary adjacency, counts and lexicographic
ordering. The witnesses for paths, squares and distances are constructed. -/
namespace H35SAT
open H35Gadgets
abbrev GraphBits := Nat → Nat → Bool

def edge (g : GraphBits) (a b : Nat) := g (min a b) (max a b)
theorem edge_symm (g : GraphBits) (a b : Nat) : edge g b a = edge g a b := by
  simp [edge,min_comm b a,max_comm b a]

def nearby (g : GraphBits) (a b : Nat) :=
  edge g a b || all.any (fun z => edge g a z && edge g b z)

theorem nearby_symm (g : GraphBits) (a b : Nat) : nearby g b a = nearby g a b := by
  simp [nearby,edge_symm g b a,Bool.and_comm]

def Quad.present (g : GraphBits) (q : Quad) :=
  edge g q.a q.b && edge g q.b q.c && edge g q.c q.d && edge g q.d q.a
def Quad.valid (q : Quad) := q.a < q.b ∧ q.a < q.c ∧ q.b < q.d ∧ ∀ v ∈ q.corners, v < 54

def readGraph (g : GraphBits) : Public → Bool
  | .edge a b => edge g a b
  | .square q => q.present g
  | .path a z b => edge g a z && edge g b z
  | .near a b => nearby g a b

@[simp] theorem eval_edgeLit (g : GraphBits) (p : Edge) :
    (edgeLit p).eval (readGraph g) = edge g p.1 p.2 := by
  simp [edgeLit,edgeName,Lit.eval,readGraph,edge]

def BoolOrder : List (Bool × Bool) → Prop
  | [] => True
  | (x,y)::ps => (y=true → x=true) ∧ (x=y → BoolOrder ps)

theorem ordered_iff (e : Public → Bool) (ps : List (Bit × Bit)) :
    ordered e ps ↔ BoolOrder (ps.map fun (x,y) => (x.eval e,y.eval e)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨x,y⟩; simp [ordered,BoolOrder,ih]

/-- Global graph properties. The square is written starting at its smallest
name and in the orientation with the smaller of its two neighbors first. -/
structure GoodGraph (free : Bool) (g : GraphBits) : Prop where
  degree : ∀ x < 54, all.countP (edge g x) = 5
  triangle : ∀ a b c, edge g a b = true → edge g a c = true → edge g b c = false
  square_unique : ∀ q r : Quad, q.valid → r.valid → q.present g = true → r.present g = true →
    ∀ x ∈ q.corners, x ∈ r.corners → q=r
  square_free : free = true → ∀ q : Quad, q.valid → q.present g = false
  close : ∀ a b c d, a < 54 → b < 54 → c < 54 → d < 54 →
    a ≠ c → a ≠ d → b ≠ c → b ≠ d → edge g a b = true → edge g c d = true →
    nearby g a c = true ∨ nearby g a d = true ∨ nearby g b c = true ∨ nearby g b d = true

/-- Requirements on the numbering of the local layers and of each ordinary
group. Fixed entries in the published adjacency matrix must agree with the
graph, and all permitted edge lists have their specified cardinalities. -/
structure LabelFits (s : Profile) (g : GraphBits) : Prop where
  matrix_eq : ∀ a < 54, ∀ b < 54, (adj (matrix s) a b).eval (readGraph g) = edge g a b
  limits : ∀ p ∈ parts s, ∀ z ∈ p.limits, z.1.countP (fun (a,b) => edge g a b) = z.2
  rows : ∀ row ∈ (slots s.square).toList, ∀ (p : Edge), p ∈ consecutive row →
    BoolOrder (s.outer.map fun x => (edge g p.1 x,edge g p.2 x))
  columns : ∀ col ∈ s.groups.toList, ∀ (p : Edge), p ∈ consecutive col.toList →
    BoolOrder (s.second.map fun x => (edge g x p.1,edge g x p.2))

theorem mem_all {n : Nat} : n ∈ all ↔ n < 54 := by simp [all,vertices,List.mem_range']
theorem mem_vertices {lo hi n : Nat} (h : lo ≤ hi) : n ∈ vertices lo hi ↔ lo ≤ n ∧ n < hi := by
  simp only [vertices,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨x,hx,rfl⟩; omega
  · rintro ⟨hl,hh⟩; exact ⟨n-lo,by omega,by omega⟩

private theorem count_neg (xs : List Bit) (e : Public → Bool) :
    countTrue e xs + countTrue e (xs.map Lit.neg) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [countTrue,List.map_cons,List.countP_cons,Lit.eval_neg,List.length_cons] at *
    cases h : x.eval e <;> simp_all only [Bool.not_true,Bool.not_false,ite_true,ite_false, Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true] <;> omega

theorem exactly_holds (e : Public → Bool) (xs : List Bit) (n : Nat) (he : countTrue e xs=n) :
    ∀ cmd ∈ exactly xs n, cmd.Holds e := by
  have hh := count_neg xs e
  intro cmd hc
  simp only [exactly,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> change (_ : Int) ≤ _ <;> omega

theorem parts_hold (s : Profile) (g : GraphBits) (h : LabelFits s g) :
    ∀ cmd ∈ (parts s).flatMap partCode, cmd.Holds (readGraph g) := by
  intro c hc
  obtain ⟨p,hp,hc⟩ := List.mem_flatMap.mp hc
  rcases List.mem_append.mp hc with hin | hlim
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hin
    trivial
  · obtain ⟨⟨qs,n⟩,hz,hc⟩ := List.mem_flatMap.mp hlim
    apply exactly_holds _ _ n _ c hc
    simpa [countTrue,List.countP_map,Function.comp_def] using h.limits p hp (qs,n) hz

private theorem gate_all_filter (xs : List Bit) (e : Public → Bool) :
    (xs.filter (fun l => decide (l ≠ .fixed true))).all (Lit.eval e) = xs.all (Lit.eval e) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : x = .fixed true <;> simp_all [List.filter_cons]

/-- Truth for the AND witness, including its constant and single-literal forms. -/
theorem witness_spec (e : Public → Bool) (v : Public) (xs : List Bit) (exact : Bool)
    (he : e v = xs.all (Lit.eval e)) :
    (∀ c ∈ (witness v xs exact).code, c.Holds e) ∧ (witness v xs exact).result.eval e = e v := by
  unfold witness
  split
  next h =>
    have hh : xs.all (Lit.eval e) = false := by
      apply Bool.eq_false_iff.mpr
      intro h'
      have := List.all_eq_true.mp h' (.fixed false) h
      contradiction
    simp [hh,he]
  next =>
    have h := gate_all_filter xs e
    split
    next hnil => rw [hnil] at h; exact ⟨by simp, h.trans he.symm⟩
    next l hsingle => rw [hsingle] at h; exact ⟨by simp, (by simpa only [List.all_cons,List.all_nil,Bool.and_true,List.any_cons,List.any_nil,Bool.or_false] using h.trans he.symm)⟩
    next l j ls hrest =>
      rw [hrest] at h
      constructor
      · intro c hc
        obtain rfl := List.mem_singleton.mp hc
        exact he.trans h.symm
      · simp [Lit.eval]

private theorem gate_any_filter (xs : List Bit) (e : Public → Bool) :
    ((xs.filter (fun l => decide (l ≠ .fixed false))).eraseDups).any (Lit.eval e) =
      xs.any (Lit.eval e) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_eraseDups,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨l,⟨hl,_⟩,he⟩; exact ⟨l,hl,he⟩
  · rintro ⟨l,hl,he⟩
    exact ⟨l,⟨hl,fun hn => by subst l; contradiction⟩,he⟩

theorem disj_spec (e : Public → Bool) (v : Public) (xs : List Bit) (he : e v = xs.any (Lit.eval e)) :
    (∀ c ∈ (disj v xs).code, c.Holds e) ∧ (disj v xs).result.eval e = e v := by
  unfold disj
  split
  next h =>
    have hh : xs.any (Lit.eval e) = true := List.any_eq_true.mpr ⟨_,h,rfl⟩
    simp [he,hh]
  next =>
    have h := gate_any_filter xs e
    split
    next hnil => rw [hnil] at h; exact ⟨by simp, h.trans he.symm⟩
    next l hsingle => rw [hsingle] at h; exact ⟨by simp, (by simpa only [List.all_cons,List.all_nil,Bool.and_true,List.any_cons,List.any_nil,Bool.or_false] using h.trans he.symm)⟩
    next l j ls hrest =>
      rw [hrest] at h
      constructor
      · intro c hc
        obtain rfl := List.mem_singleton.mp hc
        exact fun hh => h.trans (he.symm.trans hh)
      · simp [Lit.eval]

end H35SAT

namespace H35SAT
open H35Gadgets

abbrev graphAdj (s : Profile) := adj (matrix s)
abbrev graphPot (s : Profile) := lookup (table54 (potentials (graphAdj s)))
@[simp] theorem pot_at (s : Profile) {a : Nat} (ha : a < 54) :
    graphPot s a = potentials (graphAdj s) a := cache54_at _ ha

theorem mem_pot (s : Profile) {a z : Nat} (ha : a < 54) :
    z ∈ graphPot s a ↔ z < 54 ∧ graphAdj s a z ≠ .fixed false := by
  rw [pot_at s ha]
  simp [potentials,mem_all]

theorem Profile.outer_bounded (s : Profile) {x : Nat} (hx : x ∈ s.outer) : x < 54 := by
  have h : s.split ≤ 54 := by unfold Profile.split; split <;> decide
  exact ((mem_vertices h).mp hx).2

theorem Profile.second_bounded (s : Profile) {x : Nat} (hx : x ∈ s.second) : x < 54 := by
  have h : 6 ≤ s.split := by unfold Profile.split; split <;> decide
  have h' := ((mem_vertices h).mp hx).2
  unfold Profile.split at h'
  split at h' <;> omega

/-- Bounds on the names used by row and column permutations, checked on the table. -/
def boundedGroups (s : Profile) : Bool :=
  (slots s.square).all (fun vs => vs.all (· < 54)) && s.groups.all (fun vs => vs.all (· < 54))
theorem names_bounded : ∀ k : Fin 50, boundedGroups (profile k) = true := by decide +kernel

theorem degree_holds (s : Profile) (g : GraphBits) (H : GoodGraph s.free g) (h : LabelFits s g) :
    ∀ c ∈ degreeCode s (graphAdj s) (graphPot s), c.Holds (readGraph g) := by
  intro c hc
  obtain ⟨v,hv,hc⟩ := List.mem_flatMap.mp hc
  have hv' : v<54 := (List.mem_append.mp hv).elim s.second_bounded s.outer_bounded
  apply exactly_holds _ _ 5 _ c hc
  rw [pot_at s hv']
  unfold countTrue potentials
  rw [List.countP_map,List.countP_filter,← H.degree v hv']
  apply List.countP_congr
  intro x hx
  have eq := h.matrix_eq v hv' x (mem_all.mp hx)
  by_cases hf : graphAdj s v x = .fixed false
  · change (graphAdj s v x).eval (readGraph g) = _ at eq
    rw [hf] at eq
    simp [Function.comp_def,hf,← eq]
  · simp [Function.comp_def,hf,eq]

private theorem ordered_map (e : Public → Bool) (ws : List Nat) (x y : Nat → Bit)
    (f g : Nat → Bool) (hx : ∀ t ∈ ws, (x t).eval e = f t)
    (hy : ∀ t ∈ ws, (y t).eval e = g t) (h : BoolOrder (ws.map fun t => (f t,g t))) :
    ordered e ((ws.map x).zip (ws.map y)) := by
  rw [ordered_iff,List.zip_map',List.map_map]
  convert h using 1
  exact List.map_congr_left fun t ht => by simp [Function.comp_def,hx t ht,hy t ht]

theorem orders_hold (k : Fin 50) (g : GraphBits) (h : LabelFits (profile k) g) :
    ∀ c ∈ orderCode (profile k) (graphAdj (profile k)), c.Holds (readGraph g) := by
  let s := profile k
  have hh := names_bounded k
  unfold boundedGroups at hh
  obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp hh
  intro cmd hcmd
  rcases List.mem_append.mp hcmd with hcmd | hcmd
  · obtain ⟨row,hrow,hcmd⟩ := List.mem_flatMap.mp hcmd
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := List.mem_map.mp hcmd
    have hb := List.all_eq_true.mp (Array.all_eq_true_iff_forall_mem.mp hr row (by simpa using hrow))
    obtain ⟨hx,hy⟩ := List.of_mem_zip hp
    have hx' : x < 54 := of_decide_eq_true (hb _ hx)
    have hy' : y < 54 := of_decide_eq_true (hb _ (List.mem_of_mem_tail hy))
    exact ordered_map _ s.outer _ _ _ _ (fun t ht => h.matrix_eq x hx' t (s.outer_bounded ht))
      (fun t ht => h.matrix_eq y hy' t (s.outer_bounded ht)) (h.rows row hrow _ hp)
  · obtain ⟨col,hcol,hcmd⟩ := List.mem_flatMap.mp hcmd
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := List.mem_map.mp hcmd
    have hb := Array.all_eq_true_iff_forall_mem.mp (Array.all_eq_true_iff_forall_mem.mp hc col (by simpa using hcol))
    obtain ⟨hx,hy⟩ := List.of_mem_zip hp
    have hx' : x < 54 := of_decide_eq_true (hb _ (by simpa using hx))
    have hy' : y < 54 := of_decide_eq_true (hb _ (by simpa using List.mem_of_mem_tail hy))
    exact ordered_map _ s.second _ _ _ _ (fun t ht => h.matrix_eq t (s.second_bounded ht) x hx')
      (fun t ht => h.matrix_eq t (s.second_bounded ht) y hy') (h.columns col hcol _ hp)

structure Tables (g : GraphBits) (m : AdjBits) (p : Nat → List Nat) : Prop where
  entry : ∀ a < 54, ∀ b < 54, (m a b).eval (readGraph g) = edge g a b
  pot : ∀ {a z}, a < 54 → (z ∈ p a ↔ z < 54 ∧ m a z ≠ .fixed false)

theorem tables (s : Profile) (g : GraphBits) (h : LabelFits s g) :
    Tables g (graphAdj s) (graphPot s) := ⟨h.matrix_eq,fun ha => mem_pot s ha⟩

theorem triangles_hold {m : AdjBits} {p : Nat → List Nat} (g : GraphBits) {free : Bool} (H : GoodGraph free g) (h : Tables g m p) :
    ∀ c ∈ triangles m p, c.Holds (readGraph g) := by
  intro cmd hc
  obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hc
  obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp hp
  split at hp
  swap; simp at hp
  obtain ⟨c,hcmem,hp⟩ := List.mem_filterMap.mp hp
  split at hp
  swap; simp at hp
  obtain rfl := Option.some.inj hp
  have ha' := mem_all.mp ha
  have hb' := ((h.pot ha').mp hb).1
  have hc' := ((h.pot ha').mp hcmem).1
  simp only [Cmd.Holds,clause_cons,clause_nil,Lit.eval_neg,h.entry a ha' b hb',
    h.entry a ha' c hc', h.entry b hb' c hc',Bool.not_eq_true',or_false]
  have ht := H.triangle a b c
  by_cases h1 : edge g a b = true
  · by_cases h2 : edge g a c = true
    · exact Or.inr (Or.inr (ht h1 h2))
    · exact Or.inr (Or.inl (Bool.eq_false_iff.mpr h2))
  · exact Or.inl (Bool.eq_false_iff.mpr h1)

theorem mem_tagged {x : α} {y : β} {xs : List α} {f : α → List β} :
    (x,y) ∈ tagged xs f ↔ x ∈ xs ∧ y ∈ f x := by simp [tagged]

theorem nodup_tagged {xs : List α} {f : α → List β}
    (hx : xs.Nodup) (hy : ∀ a ∈ xs, (f a).Nodup) : (tagged xs f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun a ha => (hy a ha).map (fun _ _ h => (Prod.mk.inj h).2),?_⟩
  apply List.Pairwise.imp (l := xs) _ hx
  intro x y hxy
  apply List.disjoint_left.mpr
  intro p hp hq
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨c,_,he⟩ := List.mem_map.mp hq
  exact hxy (Prod.mk.inj he).1.symm

theorem quads_nodup (s : Profile) : (quads (graphAdj s) (graphPot s)).Nodup := by
  have hall : all.Nodup := List.nodup_range' ..
  have hn (a : Nat) (ha : a < 54) : (graphPot s a).Nodup := by
    rw [pot_at s ha]; exact hall.filter _
  apply List.Nodup.map (f := toQuad) (fun ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h => by simpa [toQuad] using h)
  apply nodup_tagged hall
  intro a ha
  apply nodup_tagged ((hn a (mem_all.mp ha)).filter _)
  intro b hb
  have hb' := ((mem_pot s (mem_all.mp ha)).mp (List.mem_filter.mp hb).1).1
  apply nodup_tagged ((hn b hb').filter _)
  intro c hc
  exact (hn c (((mem_pot s hb').mp (List.mem_filter.mp hc).1).1)).filter _

theorem quads_valid (s : Profile) {q : Quad} (hq : q ∈ quads (graphAdj s) (graphPot s)) : q.valid := by
  obtain ⟨⟨a,b,c,d⟩,ht,rfl⟩ := List.mem_map.mp hq
  simp only [mem_tagged,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,mem_all] at ht
  obtain ⟨ha,⟨hb,hab⟩,⟨hc,hac⟩,hd,hbd,_⟩ := ht
  have hb' := ((mem_pot s ha).mp hb).1
  have hc' := ((mem_pot s hb').mp hc).1
  have hd' := ((mem_pot s hc').mp hd).1
  refine ⟨hab,hac,hbd,?_⟩
  intro x hx
  simp only [toQuad,Quad.corners,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> assumption

private theorem square_gate (s : Profile) (g : GraphBits) (h : LabelFits s g) {q : Quad} (hq : q.valid) :
    let w := witness (.square q) (q.bits (graphAdj s)) true
    (∀ c ∈ w.code, c.Holds (readGraph g)) ∧ w.result.eval (readGraph g) = q.present g := by
  have hb := hq.2.2.2
  have h1 := hb q.a (by simp [Quad.corners])
  have h2 := hb q.b (by simp [Quad.corners])
  have h3 := hb q.c (by simp [Quad.corners])
  have h4 := hb q.d (by simp [Quad.corners])
  apply witness_spec
  simp [readGraph,Quad.present,Quad.bits,h.matrix_eq _ h1 _ h2,h.matrix_eq _ h2 _ h3,
    h.matrix_eq _ h3 _ h4,h.matrix_eq _ h4 _ h1,Bool.and_assoc]

private theorem count_le_one {α : Type} [DecidableEq α] {p : α → Bool} {xs : List α}
    (hn : xs.Nodup) (h : ∀ a ∈ xs, ∀ b ∈ xs, p a = true → p b = true → a=b) : xs.countP p ≤ 1 := by
  rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup (hn.filter p)]
  apply Finset.card_le_one.mpr
  simpa only [List.mem_toFinset,List.mem_filter] using
    (fun a (ha : a ∈ xs ∧ p a = true) b (hb : b ∈ xs ∧ p b = true) => h a ha.1 b hb.1 ha.2 hb.2)

theorem squares_hold (s : Profile) (g : GraphBits) (H : GoodGraph s.free g) (h : LabelFits s g) :
    ∀ c ∈ squareCode s (graphAdj s) (quads (graphAdj s) (graphPot s)), c.Holds (readGraph g) := by
  let qs := quads (graphAdj s) (graphPot s)
  let w := fun q : Quad => witness (.square q) (q.bits (graphAdj s)) true
  have hg (q : Quad) (hq : q ∈ qs) := square_gate s g h (quads_valid s hq)
  intro cmd hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨_,hh,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hh
    exact (hg q hq).1 cmd hc
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
    let atx := (((qs.map fun q => (q,w q)).filter (fun t => decide (x ∈ t.1.corners))).map fun t => t.2.result)
    let p := fun q : Quad => q.present g && decide (x ∈ q.corners)
    have heq : countTrue (readGraph g) atx = qs.countP p := by
      simp only [atx,countTrue,List.countP_map,List.countP_filter]
      apply List.countP_congr
      intro q hq
      change ((w q).result.eval _ && decide (x ∈ q.corners)) = true ↔ _
      rw [(hg q hq).2]
    change (countTrue (readGraph g) atx : Int) ≤ (if s.free then 0 else 1)
    rw [heq]
    cases hs : s.free
    · have hn : qs.countP p ≤ 1 := count_le_one (quads_nodup s) (by
        intro a ha b hb h1 h2
        obtain ⟨h1,hx⟩ := Bool.and_eq_true_iff.mp h1
        obtain ⟨h2,hy⟩ := Bool.and_eq_true_iff.mp h2
        exact H.square_unique a b (quads_valid s ha) (quads_valid s hb) h1 h2 x
          (of_decide_eq_true hx) (of_decide_eq_true hy))
      exact_mod_cast hn
    · have hz : qs.countP p = 0 := List.countP_eq_zero.mpr fun q hq hh =>
        (Bool.eq_false_iff.mp (H.square_free hs q (quads_valid s hq))) (Bool.and_eq_true_iff.mp hh).1
      rw [hz]
      decide

end H35SAT

namespace H35SAT
open H35Gadgets

theorem edgePairs_mem {a b : Nat} (hp : (a,b) ∈ edgePairs) : a < b ∧ b < 54 := by
  obtain ⟨w,hw,hh⟩ := List.mem_flatMap.mp hp
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hh
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have ha := mem_all.mp hw
  have hb := (mem_vertices (by omega : w+1 ≤ 54)).mp hv
  omega

theorem dist_gate {m : AdjBits} {p : Nat → List Nat} (g : GraphBits) (h : Tables g m p) (a b : Nat) (ha : a<54) (hb : b<54) :
    let d := distGate m p (a,b)
    (∀ c ∈ d.code, c.Holds (readGraph g)) ∧ d.result.eval (readGraph g) = nearby g a b := by
  let az := m
  let zs := (p a).filter fun z => decide (az b z ≠ .fixed false)
  let w := fun z => witness (.path a z b) [az a z,az b z] false
  let ps := az a b :: (zs.map w).map Gate.result
  have hw (z : Nat) (hz : z ∈ zs) :
      (∀ c ∈ (w z).code, c.Holds (readGraph g)) ∧
      (w z).result.eval (readGraph g) = (edge g a z && edge g b z) := by
    have hz' := ((h.pot ha).mp (List.mem_filter.mp hz).1).1
    apply witness_spec
    simp [az,readGraph,h.entry a ha z hz',h.entry b hb z hz']
  have heq : ps.any (Lit.eval (readGraph g)) = nearby g a b := by
    simp only [ps,List.any_cons,az,nearby,h.entry a ha b hb]
    apply congrArg (fun t => edge g a b || t)
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨l,hl,ht⟩
      obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hl
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg'
      exact ⟨z,mem_all.mpr (((h.pot ha).mp (List.mem_filter.mp hz).1).1), (hw z hz).2.symm.trans ht⟩
    · rintro ⟨z,hz,ht⟩
      have hh := Bool.and_eq_true_iff.mp ht
      have hn (t : Nat) (ht : t<54) (hg : edge g t z = true) : az t z ≠ .fixed false := by
        intro hfalse
        have h' := (h.entry t ht z (mem_all.mp hz)).trans hg
        change (az t z).eval _ = true at h'
        rw [hfalse] at h'
        contradiction
      have hz' : z ∈ zs := List.mem_filter.mpr ⟨(h.pot ha).mpr ⟨mem_all.mp hz,hn a ha hh.1⟩,
        decide_eq_true (hn b hb hh.2)⟩
      exact ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨z,hz',rfl⟩,rfl⟩,(hw z hz').2.trans ht⟩
  have hd := disj_spec (readGraph g) (.near a b) ps heq.symm
  refine ⟨?_,hd.2⟩
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨g',hg',hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg'
    exact (hw z hz).1 c hc
  · exact hd.1 c hc

private theorem dist_lookup {m : AdjBits} {p : Nat → List Nat} (g : GraphBits) (h : Tables g m p) {x y : Nat} (hx : x<54) (hy : y<54) :
    let dm := table54 fun a => table54 fun b => (distGate m p (min a b,max a b)).result
    (adj dm x y).eval (readGraph g) = nearby g x y := by
  let f := fun a b => (distGate m p (min a b,max a b)).result
  change (lookup (lookup (table54 fun a => table54 (f a)) x) y).eval _ = _
  rw [cache54_at _ hx,cache54_at _ hy]
  have h' := (dist_gate g h (min x y) (max x y) ((min_le_left ..).trans_lt hx) (max_lt hx hy)).2
  change (f x y).eval _ = _ at h'
  rw [h']
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy,max_eq_right hxy]
  · rw [min_eq_right hyx,max_eq_left hyx,nearby_symm]

theorem distances_hold {m : AdjBits} {p : Nat → List Nat} (g : GraphBits) {free : Bool} (H : GoodGraph free g) (h : Tables g m p) :
    ∀ c ∈ distances m p, c.Holds (readGraph g) := by
  intro cmd hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨_,hp,hcmd⟩ := List.mem_flatMap.mp hc
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hp
    have hb := edgePairs_mem hab
    exact (dist_gate g h a b (hb.1.trans hb.2) hb.2).1 cmd hcmd
  · let es := edgePairs.filter (fun (a,b) => decide (m a b ≠ .fixed false))
    obtain ⟨⟨⟨a,b⟩,i⟩,hp,hh⟩ := List.mem_flatMap.mp hc
    obtain ⟨⟨c,d⟩,hr,he⟩ := List.mem_filterMap.mp hh
    dsimp only at he
    split at he
    swap; contradiction
    next hne =>
      obtain rfl := Option.some.inj he
      have hp' : (a,b) ∈ es := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
      have hq' : (c,d) ∈ es := List.mem_of_mem_drop hr
      have h1 := edgePairs_mem (List.mem_filter.mp hp').1
      have h2 := edgePairs_mem (List.mem_filter.mp hq').1
      have ha := h1.1.trans h1.2
      have hc := h2.1.trans h2.2
      simp only [Cmd.Holds,clause_cons,Lit.eval_neg,clause_nil,or_false,
        h.entry a ha b h1.2,h.entry c hc d h2.2,dist_lookup g h ha hc,
        dist_lookup g h ha h2.2,dist_lookup g h h1.2 hc,dist_lookup g h h1.2 h2.2]
      obtain ⟨hac,had,hbc,hbd⟩ := hne
      by_cases hA : edge g a b = true
      · by_cases hC : edge g c d = true
        · exact Or.inr <| Or.inr <| H.close a b c d ha h1.2 hc h2.2 hac had hbc hbd hA hC
        · exact Or.inr <| Or.inl (by simp [Bool.eq_false_iff.mpr hC])
      · exact Or.inl (by simp [Bool.eq_false_iff.mpr hA])

/-- Any numbering which realizes the rooted profile extends to the published
DIMACS formula, including every private variable of the encoding. -/
theorem typeK_of_labelled_graph (k : Fin 50) (g : GraphBits) (H : GoodGraph (profile k).free g)
    (h : LabelFits (profile k) g) : TypeK k := by
  apply typeK_of_program k (readGraph g)
  intro c hc
  unfold program at hc
  simp only [List.mem_append] at hc
  rcases hc with (((((h₁ | h₂) | h₃) | h₄) | h₅) | h₆)
  · exact parts_hold _ g h c h₁
  · exact degree_holds _ g H h c h₂
  · exact orders_hold k g h c h₃
  · exact triangles_hold g H (tables _ g h) c h₄
  · exact squares_hold _ g H h c h₅
  · exact distances_hold g H (tables _ g h) c h₆

end H35SAT
#print axioms H35SAT.typeK_of_labelled_graph
