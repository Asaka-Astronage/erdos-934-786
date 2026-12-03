import H35SquareGeometry

namespace H35SquareGraph
open H35 H35Chart H35Enum H35Sq Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

def bits (A : Finset (Fin 5)) := ∑ v∈A,2^v.val
def dirMask (d : Nat) := univ.filter (fun v : Fin 5 => has (mask d) v.val)
def pathVec (d v : Nat) := (has (mask d) v).toNat+(repDir d==v).toNat
def families := (List.range 20).map H35Sq.ordinary ++ specials ++ abnormal3 ++ abnormal4

def generic (a : Fin 5) (A : Finset (Fin 5)) (r : Fin 6) :=
  dsc a.val (bits A) r.val
theorem fields_checked : ∀ (a : Fin 5) (A : Finset (Fin 5)) (r : Fin 6),
    pa (generic a A r)=a.val ∧ dirMask (generic a A r)=A ∧ repDir (generic a A r)=r.val := by decide +kernel

theorem family_checked : ∀ (shared : Bool) (a : Fin 5) (A : Finset (Fin 5)) (r : Fin 6),
    (if shared then decide (1≤a.val ∧ a.val≤3 ∧ (0:Fin 5)∈A ∧ (1:Fin 5)∈A) else decide (2≤a.val))=true →
    A.card+(decide (r.val<5)).toNat=a.val+shared.toNat →
    (a.val+shared.toNat=2 → r.val=5) →
    (∀ v : Fin 5,r.val=v.val → v∈A ∧ 2≤v.val) →
    let d := generic a A r
    (if shared then decide (d∈specials) else if a.val=4 then decide (d∈abnormal4) else if r.val<5 then decide (d∈abnormal3) else
      decide (d=H35Sq.ordinary (if a.val=2 then Frame.index A else 10+Frame.index (univ\A))))=true := by decide +kernel

theorem ordinary_checked : ∀ t : Fin 20, pa (H35Sq.ordinary t)= (if t.val<10 then 2 else 3) ∧
    repDir (H35Sq.ordinary t)=5 ∧ dirMask (H35Sq.ordinary t)=Frame.maskTag t ∧
    (if t.val<10 then Frame.index (dirMask (H35Sq.ordinary t)) else
      10+Frame.index (univ\dirMask (H35Sq.ordinary t)))=t.val := by decide +kernel

theorem families_fields : ∀ d∈families, d≠0 ∧ repDir d≤5 ∧ (dirMask d).card +
    (decide (repDir d<5)).toNat ≤4 := by decide +kernel

namespace Root
variable (R : Root G u)

def repeatedDir (x : V) : Fin 6 := if h : duplicates G u x=1 then
  ⟨(R.toFrame.paths_one_duplicate h).choose.val, Nat.lt_succ_of_lt (R.toFrame.paths_one_duplicate h).choose.isLt⟩ else 5
def desc (x : V) := dsc (a G u x) (bits (R.dirset x)) (R.repeatedDir x).val
def ordTag (x : V) :=
  if a G u x=2 then Frame.index (R.dirset x) else 10+Frame.index (univ\R.dirset x)

include R in
theorem dup_bound (H : Hyp G u) {x : V} (hx : x∈outer G u) :
    duplicates G u x≤1 ∧ 1≤a G u x ∧ a G u x<5 := by
  obtain ⟨_,h2,h3,h4⟩ := square_exception_cases G H.near H.max_degree H.edges R.square H.pentagon
  have h := square_pentagon_types G H.near H.max_degree H.edges R.square H.pentagon
  have hw := R.weight_eq H hx
  by_cases hm : x∈R.X
  · have hh := h.inside x hm; rw [if_pos hm] at hw
    have h2' := h2 _ hx; have h3' := h3 _ hx; have h4' := h4 _ hx; omega
  · have hh := h.outside x hx hm; rw [if_neg hm] at hw
    have h2' := h2 _ hx; have h3' := h3 _ hx; have h4' := h4 _ hx; omega

theorem repeat_info (H : Hyp G u) {x : V} (hx : x∈outer G u) :
    (decide ((R.repeatedDir x).val<5)).toNat=duplicates G u x ∧
    (∀ v : Fin 5,(R.repeatedDir x).val=v.val → v∈R.dirset x ∧ 2≤v.val) ∧
    (∀ v : Fin 5,R.paths v x=(if v∈R.dirset x then 1 else 0) + (decide ((R.repeatedDir x).val=v.val)).toNat) := by
  have hb := (R.dup_bound H hx).1
  by_cases h : duplicates G u x=1
  · let m := (R.toFrame.paths_one_duplicate h).choose
    have he : (R.repeatedDir x).val=m.val := by simp [repeatedDir,h,m]
    obtain ⟨hm,hv⟩ := (R.toFrame.paths_one_duplicate h).choose_spec
    change m∈R.dirset x at hm
    have h2 : R.paths m x=2 := by simpa [hm,m] using hv m
    have hlo : 2 ≤ m.val := by by_contra! hl; have := R.no_repeat H m hl hx; omega
    refine ⟨by rw [he,h]; simp,fun v hh => (Fin.ext (he ▸ hh) : m=v) ▸ ⟨hm,hlo⟩,?_⟩
    intro v; rw [hv v,he]
    by_cases hmv : m=v
    · subst v; simp [m]
    · have hne : m.val≠v.val := fun h => hmv (Fin.ext h)
      simp [m] at hmv hne ⊢
      simp [Ne.symm hmv,hne]
  · have hz : duplicates G u x=0 := by omega
    have he : (R.repeatedDir x).val=5 := by simp [repeatedDir,h]
    refine ⟨by simp [he,hz],fun v hv => by have := v.isLt; omega,?_⟩
    intro v; rw [R.toFrame.paths_nodup hz,he]; simp [show 5≠v.val by omega]

theorem desc_info (H : Hyp G u) {x : V} (hx : x∈outer G u) :
    pa (R.desc x)=a G u x ∧ dirMask (R.desc x)=R.dirset x ∧ repDir (R.desc x)=(R.repeatedDir x).val ∧
    (∀ v : Fin 5,R.paths v x=pathVec (R.desc x) v.val) := by
  let a0 : Fin 5 := ⟨a G u x,(R.dup_bound H hx).2.2⟩
  obtain ⟨ha,hm,hr⟩ := fields_checked a0 (R.dirset x) (R.repeatedDir x)
  change pa (R.desc x)=a G u x at ha
  change dirMask (R.desc x)=R.dirset x at hm
  change repDir (R.desc x)=(R.repeatedDir x).val at hr
  refine ⟨ha,hm,hr,?_⟩
  intro v; rw [(R.repeat_info H hx).2.2 v]
  have he : (has (mask (R.desc x)) v.val=true) ↔ v∈R.dirset x := by
    rw [← hm]; simp [dirMask]
  unfold pathVec; rw [hr]
  by_cases hv : v∈R.dirset x <;> by_cases hr' : (R.repeatedDir x).val=v.val <;> simp_all [beq_iff_eq,beq_eq_false_iff_ne] <;> simp [beq_eq_false_iff_ne.mpr hr']

theorem classified (H : Hyp G u) {x : V} (hx : x∈outer G u) :
    (if x∈R.X then R.desc x∈specials else if a G u x=4 then R.desc x∈abnormal4 else
      if 0<duplicates G u x then R.desc x∈abnormal3 else R.desc x=H35Sq.ordinary (R.ordTag x)) := by
  let a0 : Fin 5 := ⟨a G u x,(R.dup_bound H hx).2.2⟩
  have info := R.repeat_info H hx
  have hs := square_pentagon_types G H.near H.max_degree H.edges R.square H.pentagon
  have hcard := directions_le_weight G u x
  have hsize : (R.dirset x).card+duplicates G u x=weight G u x := by
    rw [Frame.dir_card,duplicates]; omega
  rw [R.weight_eq H hx] at hsize
  have hval : (R.repeatedDir x).val<5 ↔ 0<duplicates G u x := by rw [← info.1]; by_cases h : (R.repeatedDir x).val<5 <;> simp [h]
  have hwt := (square_exception_cases G H.near H.max_degree H.edges R.square H.pentagon).2.1 x hx
  rw [R.weight_eq H hx] at hwt
  have hrlt := (R.repeatedDir x).isLt
  by_cases h : x∈R.X
  · have hh := family_checked true a0 (R.dirset x) (R.repeatedDir x)
      (decide_eq_true ⟨(hs.inside _ h).1,(hs.inside _ h).2,R.special_dirs H h 0 (by decide),R.special_dirs H h 1 (by decide)⟩)
      (by dsimp [a0]; rw [info.1]; simpa [h] using hsize) (by intro hh; dsimp [a0] at hh; simp [h] at hwt; omega) info.2.1
    rw [if_pos h]; exact of_decide_eq_true hh
  · have hh := family_checked false a0 (R.dirset x) (R.repeatedDir x) (decide_eq_true (hs.outside _ hx h).1)
      (by dsimp [a0]; rw [info.1]; simpa [h] using hsize) (by intro hh; dsimp [a0] at hh; simp [h] at hwt; omega) info.2.1
    by_cases a4 : a G u x=4 <;> by_cases rep : 0<duplicates G u x
    all_goals simp only [h,ite_false,a4,rep,ite_true,desc,ordTag]
    all_goals simp only [Bool.false_eq_true,ite_false,a0,generic,hval,ordTag,desc,a4,rep,ite_true] at hh
    all_goals exact of_decide_eq_true hh

theorem standard_ordinary (H : Hyp G u) {x : V} (hx : x∈outer G u) (hX : x∉R.X) (hne : x∉R.abnormal) :
    R.ordTag x<20 ∧ R.desc x=H35Sq.ordinary (R.ordTag x) ∧
    (R.ordTag x<10 ↔ a G u x=2) := by
  have ha := (square_pentagon_types G H.near H.max_degree H.edges R.square H.pentagon).outside _ hx hX
  have hz : ¬(a G u x=4 ∨ a G u x=3 ∧ 0<duplicates G u x) :=
    fun h => hne (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hX⟩,h⟩)
  have h234 := (square_exception_cases G H.near H.max_degree H.edges R.square H.pentagon).2.1 _ hx
  rw [R.weight_eq H hx,if_neg hX,Nat.add_zero] at h234
  have hd : duplicates G u x=0 := by omega
  have hh := R.classified H hx
  have he : R.desc x=H35Sq.ordinary (R.ordTag x) := by simpa [hX,show a G u x≠4 by omega,hd] using hh
  have hc := directions_le_weight G u x
  have hdup := hd
  unfold duplicates at hdup
  rw [R.weight_eq H hx,if_neg hX,Nat.add_zero] at hc hdup
  have hsize : (R.dirset x).card=a G u x := by rw [Frame.dir_card]; omega
  by_cases h2 : a G u x=2
  · have hi := (Frame.pair_checked (R.dirset x) (hsize.trans h2)).1
    exact ⟨by simp [ordTag,h2]; omega,he,by simp [ordTag,h2,hi]⟩
  · have h3 : a G u x=3 := by omega
    have hcard : (univ\R.dirset x).card=2 := by simp [card_sdiff_of_subset,hsize,h3]
    have hi := (Frame.pair_checked _ hcard).1
    exact ⟨by simp [ordTag,h2]; omega,he,by simp [ordTag,h2]⟩

end Root
end
end H35SquareGraph
