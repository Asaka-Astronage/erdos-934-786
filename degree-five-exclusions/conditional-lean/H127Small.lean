import H127Population
import H127TwinTransport
open Finset SimpleGraph
open scoped BigOperators
open private H35c.mem_nbr H35c.nbr H35c.outer_degree H35c.directions_cover H35c.directions from H35_131c
namespace H127
open H127Twin H127SAT H127Fine H127Number H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {R : Roots G} (X : Arms R)

lemma allowed_root_left (k s t) : allowed k (.root s) t=some (first t s) := by cases t <;> rfl
lemma allowed_root_right (k s t) : allowed k t (.root s)=some (first t s) := by cases t <;> rfl
lemma allowed_arm_left (k s i t) : allowed k (.spoke s i) t=some (starEdge k s i t) := by
  cases t <;> simp [allowed,starEdge,first,eq_comm]
lemma allowed_arm_right (k s i t) : allowed k t (.spoke s i)=some (starEdge k s i t) := by
  cases t with
  | root d => simp [allowed,starEdge,first,eq_comm]
  | spoke d j =>
    by_cases e : i=j
    · subst j; simp [allowed,starEdge,bne_comm]
    · have h1 : (i==j)=false := by simpa using e
      have h2 : (j==i)=false := by simpa using (Ne.symm e)
      simp [allowed,starEdge,h1,h2]
  | rest a b l => rfl

lemma Arms.allowed_physical (x y : V) (b : Bool) (h : allowed X.k (shade X x) (shade X y)=some b) :
    decide (G.Adj x y)=b := by
  have rootL (s : Bool) (x y : V) (hx : shade X x=.root s) (h : first (shade X y) s=b) : decide (G.Adj x y)=b := by
    apply Bool.eq_iff_iff.mpr
    rw [← h,X.first_shade,mem_A,decide_eq_true_eq,(X.shade_root x s).mp hx]
  have armL (s : Bool) (i : Fin 4) (x y : V) (hx : shade X x=.spoke s i) (h : starEdge X.k s i (shade X y)=b) :
      decide (G.Adj x y)=b := by
    apply Bool.eq_iff_iff.mpr
    rw [← h,X.spoke_shade,decide_eq_true_eq,(X.shade_spoke x s i).mp hx]
  cases hx : shade X x with
  | root s => rw [hx,allowed_root_left] at h; exact rootL s x y hx (Option.some.inj h)
  | spoke s i => rw [hx,allowed_arm_left] at h; exact armL s i x y hx (Option.some.inj h)
  | rest a c l =>
    cases hy : shade X y with
    | root s => rw [hy,allowed_root_right] at h; apply Eq.trans (show decide (G.Adj x y)=decide (G.Adj y x) from Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact G.adj_comm x y)); exact rootL s y x hy (Option.some.inj h)
    | spoke s i => rw [hy,allowed_arm_right] at h; apply Eq.trans (show decide (G.Adj x y)=decide (G.Adj y x) from Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact G.adj_comm x y)); exact armL s i y x hy (Option.some.inj h)
    | rest a' c' l' =>
      rw [hx,hy] at h
      change (if [false,true].any (fun s => secondAt X.k (.rest a c l) s && secondAt X.k (.rest a' c' l') s)
        then some false else none)=some b at h
      split at h
      next hh =>
        obtain rfl := Option.some.inj h
        obtain ⟨s,_,hh⟩ := List.any_eq_true.mp hh
        obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hh
        rw [← hx] at ha; rw [← hy] at hb
        exact decide_eq_false (R.second_indep ((X.second_shade x s).mp ha) ((X.second_shade y s).mp hb))
      next => contradiction

lemma Arms.realizes {p : Chart} (e : Ix p ≃ ↥(live G)) (name : ∀ i, shade X (vertex G e i)=color p i)
    (maxi : ∀ x y, color p x=color p y → rank p (fun i j => matrix G e (Equiv.swap x y i) (Equiv.swap x y j)) ≤ rank p (matrix G e))
    (hk : p.matched=X.k) (hf : Admissible G) (hd : ∀ x, G.degree x≤5)
    (hm : 127≤G.edgeFinset.card) (hm' : G.edgeFinset.card≤129) (hn : (live G).card=52)
    (htri : p.triangularFree=true → 129≤G.edgeFinset.card) (hsep : p.separated=true → 128≤G.edgeFinset.card) :
    Good p (matrix G e) := by
  have hmin := minDegree127 G hf hd hm
  have low (x : Ix p) : (color p x).low=true ↔ G.degree (vertex G e x)=4 := by rw [←name,X.low_shade]
  have D (x : Ix p) : (if (color p x).low then 4 else 5)=G.degree (vertex G e x) := by
    split
    next h => exact ((low x).mp h).symm
    next h =>
      have hne := mt (low x).mpr h
      have := hmin _ (v_mem G e x); have := hd (vertex G e x); omega
  have hrep (x : Ix p) := repeatCap52 G hf hd hm hn (v_mem G e x)
  refine ⟨matrix_symm G e,matrix_diag G e,?_,?_,?_,?_,?_,?_,?_,?_,?_,maxi,named_close G e hf⟩
  · intro x y b h
    exact X.allowed_physical _ _ _ (by rwa [name,name,←hk])
  · intro x
    have hg : tag p.shape x = if (color p x).low then Site.low else .special := by simp [tag,Chart.shape,color] <;> rfl
    rw [named_degree,hg]
    cases hl : (color p x).low <;> have hd' := D x <;> simp [hl] at hd' ⊢ <;> simp [degreeRange,← hd']
  · intro s x hx y hy he i
    have ha := (named_outer X e name hk s x).mp hx
    have hb := (named_outer X e name hk s y).mp hy
    have hc : dirs G (R.point s) (vertex G e x) ∪ dirs G (R.point s) (vertex G e y)=A G (R.point s) :=
      H35c.directions_cover G hf ha hb ((matrix_true ..).mp he)
    have hmem : tip X s i ∈ A G (R.point s) := (X.arm s i).property
    rw [← hc] at hmem
    simpa [Bool.or_eq_true_iff,named_dir X e name hk,mem_union] using hmem
  · intro s x hx
    rw [named_parents X e name hk,D]
    have he := H35c.outer_degree G ((named_outer X e name hk s x).mp hx)
    change parents G (R.point s) (vertex G e x) + _ = _ at he; omega
  · intro s
    calc
      _ = ∑ v∈U G (R.point s),H127.loss G (R.point s) v := by
        apply named_sum G e (outer p s) ((List.nodup_finRange _).filter _) _ (outer_live G _) (named_outer X e name hk s)
        intro x hx
        rw [D,named_parents X e name hk,named_dirCount X e name hk]
        exact cost_eq hd hmin (R.clean s) ((named_outer X e name hk s x).mp hx)
      _ ≤ 4 := by
        have hb := lossBudget G hf hd hmin (R.clean s)
        have ht := cleanTotals G hf hd hm hn (R.clean s).deg
        have := ht.last; have := ht.parentSlots; omega
  · intro ht x y z hx hy
    have h := noTriangles129 G hf hd (htri ht) hn ((matrix_true ..).mp hx) ((matrix_true ..).mp hy)
    exact decide_eq_false h
  · intro x
    have h := named_rep G e x
    refine ⟨h.trans (hrep x).1,fun hl => Nat.eq_zero_of_le_zero (h.trans_eq ((hrep x).2.1 ((low x).mp hl))),?_,?_⟩
    · intro u hu hx; exact h.trans ((hrep x).2.2.1 _ ((low u).mp hu) ((matrix_true ..).mp hx))
    · intro ht u hu he
      have hu4 := (low u).mp hu
      by_cases heq : x=u
      · subst u; have := (hrep x).2.1 hu4; omega
      rcases (named_near G e x u).mp he with he|he
      · exact (h.trans ((hrep x).2.2.1 _ hu4 he)).trans (by decide)
      · by_cases ha : G.Adj (vertex G e x) (vertex G e u)
        · exact (h.trans ((hrep x).2.2.1 _ hu4 ha)).trans (by decide)
        · exact h.trans ((hrep x).2.2.2 (htri ht) _ hu4 ((mem_B G).mpr ⟨fun hv => heq (v_inj G e hv),ha,he⟩))
  · intro hs x y hlt hx hy
    by_contra! h
    have hx4 := (low x).mp hx; have hy4 := (low y).mp hy
    rcases (named_near G e x y).mp (by simpa using h) with he|⟨z,hz⟩
    · have hz := ((clean52 G hf hd hm hn hx4).children _ ((mem_A G).mpr he)).2.1; omega
    · obtain ⟨hz,hyz⟩ := (H35c.mem_nbr G).mp hz
      exact noCommonLow G hf hd (hsep hs) hn hx4 hy4 (fun he => hlt.ne (v_inj G e he)) ((mem_A G).mp hz) hyz
  · intro u hu x y hx hy
    have hu4 := (low u).mp hu
    have hz : arcs G (B G (vertex G e u)) (B G (vertex G e u))=0 := by
      by_cases hl : G.edgeFinset.card≤128
      · exact (noInner127128 G hf hd hm hl hn hu4).1
      · exact noInner129 G hf hd (by omega) hn hu4
    apply decide_eq_false
    intro he
    have hxB := (named_atTwo G e u x).mp hx
    have hyB := (named_atTwo G e u y).mp hy
    have hp : 0 < (nb G (B G (vertex G e u)) (vertex G e x)).card := card_pos.mpr
      ⟨_,(H35c.mem_nbr G).mpr ⟨hyB,he⟩⟩
    have h := single_le_sum (f:=fun z => (nb G (B G (vertex G e u)) z).card) (fun _ _ => Nat.zero_le _) hxB
    change _ ≤ arcs G _ _ at h
    rw [hz] at h; omega

theorem to_twin_128_129 (hf : Admissible G) (hd : ∀ x, G.degree x≤5)
    (hm : 128≤G.edgeFinset.card) (hm' : G.edgeFinset.card≤129) :
    ∃ k : Fin H127Twin.Size, ∃ σ, Satisfies (H127Twin.indexed k) σ := by
  have hsz := sizeCases G hf hd (by omega) (by omega)
  have hn : (live G).card=52 := by rcases hsz with h|h <;> omega
  obtain ⟨R⟩ := chooseRoots G hf hd (by omega) hm' hn
  obtain ⟨X⟩ := R.order_arms
  let l : Fin 3 := ⟨if G.edgeFinset.card=128 then 2 else 0,by split <;> decide⟩
  have hl : 2+l.val=260-2*G.edgeFinset.card := by dsimp [l]; split <;> omega
  obtain ⟨e,he,hmax⟩ := X.optimal (X.smallPop hf hd hm hm' hn l hl)
  have hll : l.val=0 ∨ l.val=2 := by dsimp [l]; split <;> simp
  obtain ⟨k,hk⟩ := allCharts X.bound hll
  refine ⟨k,?_⟩
  change ∃ σ, Satisfies (H127Twin.cnf (chart k)) σ
  rw [hk]
  exact H127Twin.model (X.realizes e he hmax rfl hf hd (by omega) hm' hn
    (by change decide (l.val=0)=true → _; intro h; have := of_decide_eq_true h; omega) (fun _ => hm))

end H127
#print axioms H127.to_twin_128_129
