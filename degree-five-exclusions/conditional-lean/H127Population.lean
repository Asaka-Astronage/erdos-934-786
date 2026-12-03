import H127Census
import H127TwinModel

open Finset SimpleGraph
open scoped BigOperators
open private H35c.active_mem H35c.adj_active H35c.mem_nbr H35c.nbr from H35_131c
namespace H127
open H127Twin H127SAT H127Number
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {R : Roots G} (X : Arms R)

lemma census_eq {α β : Type*} [Fintype α] [Fintype β] (f : α → Color) (g : β → Color) (k : Nat)
    (root : ∀ s, qty f (.root s)=qty g (.root s))
    (spoke : ∀ s i, qty f (.spoke s i)=qty g (.spoke s i))
    (cellsEq : ∀ i j, pop f (isCell (some i) (some j))=pop g (isCell (some i) (some j)))
    (starsEq : ∀ s i, pop f (starEdge k s i)=pop g (starEdge k s i))
    (sizeEq : pop f (fun _ => true)=pop g (fun _ => true))
    (lowEq : ∀ a b, qty f (.rest a b true)=qty g (.rest a b true)) :
    ∀ t, qty f t=qty g t := by
  have shared (i j : Arm) :
      qty f (.rest (some i) (some j) false)=qty g (.rest (some i) (some j) false) := by
    apply pop_cancel (isCell (some i) (some j)) _ (by simp [isCell]) (cellsEq i j)
    intro c hc ht
    cases c with
    | root d | spoke d k => simp [isCell] at hc
    | rest a b l =>
      obtain ⟨rfl,rfl⟩ : a=some i ∧ b=some j := by simpa [isCell] using hc
      cases l
      · exact (ht rfl).elim
      · exact lowEq _ _
  let pure := fun (s : Bool) (i : Arm) => if s then Color.rest none (some i) false else Color.rest (some i) none false
  have single (s : Bool) (i : Arm) : qty f (pure s i)=qty g (pure s i) := by
    apply pop_cancel (starEdge k s i) _ (by cases s <;> simp [pure,starEdge,Color.parent])
      (starsEq s i)
    intro c hc ht
    cases c with
    | root d => exact root d
    | spoke d j => exact spoke d j
    | rest a b l =>
      cases l
      · cases s
        · have ha : a=some i := by simpa [starEdge,Color.parent] using hc
          subst a
          cases b with
          | none => exact (ht rfl).elim
          | some j => exact shared i j
        · have hb : b=some i := by simpa [starEdge,Color.parent] using hc
          subst b
          cases a with
          | none => exact (ht rfl).elim
          | some j => exact shared j i
      · exact lowEq a b
  have known (c : Color) (hc : c≠.rest none none false) : qty f c=qty g c := by
    cases c with
    | root s => exact root s
    | spoke s i => exact spoke s i
    | rest a b l =>
      cases l
      · cases a <;> cases b
        · exact (hc rfl).elim
        · exact single true _
        · exact single false _
        · exact shared _ _
      · exact lowEq _ _
  intro t
  by_cases h : t=.rest none none false
  · subst t
    apply pop_cancel (fun _ => true) _ rfl _ (fun c _ hc => known c hc)
    exact sizeEq
  · exact known t h

lemma Arms.populations {p : Chart} (hf : Admissible G) (hn : (live G).card=52)
    (hstat : stats p X.k X.r)
    (lowEq : ∀ a b, qty (color p) (.rest a b true)=qty (real X) (.rest a b true)) :
    ∀ t, qty (color p) t=qty (real X) t := by
  classical
  obtain ⟨hsize,hroot,hsp,hcell,hstar⟩ := hstat
  have root (s : Bool) : qty (color p) (.root s)=qty (real X) (.root s) := by
    rw [root_qty X,qty,color_pop,hroot]
  have spoke (s : Bool) (i : Arm) : qty (color p) (.spoke s i)=qty (real X) (.spoke s i) := by
    rw [spoke_qty X,qty,color_pop,hsp]
  exact census_eq (color p) (real X) X.k root spoke
    (fun i j => by rw [color_pop,hcell,shared_pop X hf])
    (fun s i => by rw [color_pop,hstar,star_pop X])
    (by simp [pop,real,Chart.shape,hsize,hn]) lowEq

lemma Arms.low_zero {a b : Option Arm} (h : a≠none ∨ b≠none) (hf : Admissible G) (hd : ∀ x, G.degree x≤5)
    (hm : 128≤G.edgeFinset.card) (hn : (live G).card=52) :
    qty (real X) (.rest a b true)=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have he : shade X y.val=.rest a b true := beq_iff_eq.mp (mem_filter.mp hy).2
  obtain ⟨_,ha,hb,h4⟩ := (X.shade_rest _ _ _ _).mp he
  have hy4 : G.degree y.val=4 := of_decide_eq_true h4
  have non (s : Bool) (hh : y.val∈B G (R.point s)) : False := by
    obtain ⟨hne,_,z,hz⟩ := (mem_B G).mp hh
    obtain ⟨hz,hz'⟩ := (H35c.mem_nbr G).mp hz
    exact noCommonLow G hf hd hm hn (R.clean s).deg hy4 hne ((mem_A G).mp hz) hz'
  rcases h with h|h
  · cases a with
    | none => exact (h rfl).elim
    | some i => exact non false ((X.par_eq ..).mp ha).1
  · cases b with
    | none => exact (h rfl).elim
    | some i => exact non true ((X.par_eq ..).mp hb).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 80000000 in
theorem checked_low : ∀ k r : Fin 5, k.val+r.val≤4 → ∀ l : Fin 3,
    (make k r l).colors.toList.countP Color.low=2+l.val := by decide +kernel

lemma Arms.smallPop (hf : Admissible G) (hd : ∀ x, G.degree x≤5) (hm : 128≤G.edgeFinset.card)
    (hm' : G.edgeFinset.card≤129) (hn : (live G).card=52) (l : Fin 3)
    (hl : 2+l.val=260-2*G.edgeFinset.card) :
    ∀ t, qty (color (make X.k X.r l)) t=qty (real X) t := by
  let k : Fin 5 := ⟨X.k,by have := X.bound; omega⟩
  let r : Fin 5 := ⟨X.r,by have := X.bound; omega⟩
  obtain ⟨hstat,hcount⟩ := checked k r X.bound (X.noDoubleAtZero hf) l
  let p := make X.k X.r l
  have hpos (a b : Option Arm) (hnon : a≠none ∨ b≠none) : qty (color p) (.rest a b true)=qty (real X) (.rest a b true) := by
    rw [X.low_zero hnon hf hd hm hn,qty,color_pop]
    exact (hcount a b).trans (if_neg (by tauto))
  apply X.populations hf hn hstat
  intro a b
  by_cases hab : a=none ∧ b=none
  · obtain ⟨rfl,rfl⟩ := hab
    apply pop_cancel Color.low _ rfl
    · have hx := X.pop_real Color.low (low G) (filter_subset _ _) (by
        intro x hx; simp [low,hx,X.low_shade])
      have hh := handshake G hd
      have hc := lowCount G hd (minDegree127 G hf hd (by omega)) (live G) (Subset.rfl)
      change deficitOn G (live G) = (low G).card at hc
      rw [color_pop,checked_low k r X.bound l,hx]; omega
    · intro c hc hne
      cases c with
      | root d => rw [root_qty X,qty,color_pop,hstat.2.1]
      | spoke d i => simp [Color.low] at hc
      | rest u v ll =>
        have hll : ll=true := hc
        subst ll
        exact hpos u v (by by_contra! hh; exact hne (by simp_all))
  · exact hpos a b (by tauto)

lemma Arms.optimal {p : Chart} (hpop : ∀ t, qty (color p) t=qty (real X) t) :
    ∃ e : Ix p ≃ ↥(live G), (∀ i, shade X (vertex G e i)=color p i) ∧
      ∀ x y, color p x=color p y → rank p (fun i j => matrix G e (Equiv.swap x y i) (Equiv.swap x y j)) ≤ rank p (matrix G e) := by
  classical
  obtain ⟨e,he⟩ := H35Label.equiv_of_populations (color p) (real X) (by
    intro t
    simpa only [qty,pop,beq_iff_eq,Fintype.card_subtype] using hpop t)
  let S := univ.filter (fun e : Ix p ≃ ↥(live G) => ∀ i, shade X (vertex G e i)=color p i)
  obtain ⟨e,he,hmax⟩ := exists_max_image S (fun e => rank p (matrix G e)) ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have hname := (mem_filter.mp he).2
  refine ⟨e,hname,?_⟩
  intro x y hxy
  let e' := (Equiv.swap x y).trans e
  apply hmax e'
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i
  change shade X (vertex G e (Equiv.swap x y i))=color p i
  rw [hname]
  by_cases hi : i=x
  · simp [hi,hxy]
  · by_cases hj : i=y
    · simp [hj,hxy]
    · simp [Equiv.swap_apply_def,hi,hj]

end H127
