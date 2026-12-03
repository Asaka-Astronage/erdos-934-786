import H35Models

/-! Simultaneous lexicographic ordering of the interchangeable rows and columns.
The argument applies to any finite set of permitted numberings closed under
the indicated transpositions. -/
namespace H35Order
open H35SAT

def value : List Bool → Nat
  | [] => 0
  | b::xs => b.toNat * 2^xs.length + value xs

private theorem value_bound (xs : List Bool) : value xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih => cases b <;> simp only [value,List.length_cons,Nat.pow_succ,Bool.toNat_false,
      Bool.toNat_true,Nat.zero_mul,Nat.zero_add,Nat.one_mul] <;> omega

def Better (xs ys : List Bool) :=
  ∃ pre a b : List Bool, xs=pre ++ false::a ∧ ys=pre ++ true::b

private theorem value_lt {xs ys : List Bool} (h : Better xs ys) (hl : xs.length=ys.length) :
    value xs < value ys := by
  obtain ⟨pre,a,b,rfl,rfl⟩ := h
  induction pre with
  | nil =>
    have hh := value_bound a
    simp only [List.nil_append,List.length_cons,Nat.succ.injEq] at hl
    simp [value,← hl]
    omega
  | cons c cs ih =>
    simp only [List.cons_append,List.length_cons,Nat.succ.injEq] at hl
    change c.toNat * 2^(cs++false::a).length + value (cs++false::a) <
      c.toNat * 2^(cs++true::b).length + value (cs++true::b)
    rw [hl]
    exact Nat.add_lt_add_left (ih hl) _

private theorem context {u v : List Bool} (h : Better u v) (front a b : List Bool) :
    Better (front ++ (u++a)) (front ++ (v++b)) := by
  obtain ⟨p,l,r,rfl,rfl⟩ := h
  exact ⟨front++p,l++a,r++b,by simp,by simp⟩

private theorem first_bad {α : Type} (rs : List α) (f g : α → Bool)
    (h : ¬BoolOrder (rs.map fun r => (f r,g r))) :
    ∃ p r t, rs=p++r::t ∧ (∀ v ∈ p, f v=g v) ∧ f r=false ∧ g r=true := by
  induction rs with
  | nil => exact (h trivial).elim
  | cons x xs ih =>
    by_cases he : f x=g x
    · have hn : ¬BoolOrder (xs.map fun r => (f r,g r)) := fun ht => h ⟨fun h' => he.trans h',fun _ => ht⟩
      obtain ⟨p,r,t,hr,hp,ha,hb⟩ := ih hn
      exact ⟨x::p,r,t,by simp [hr],fun v hv => (List.mem_cons.mp hv).elim (fun heq => heq ▸ he) (hp v),ha,hb⟩
    · have hh : f x=false ∧ g x=true := by
        cases hx : f x <;> cases hy : g x <;> simp_all [BoolOrder]
      exact ⟨[],x,xs,rfl,by simp,hh⟩

private theorem bad_better {α : Type} (cs : List α) (f g : α → Bool)
    (h : ¬BoolOrder (cs.map fun c => (f c,g c))) : Better (cs.map f) (cs.map g) := by
  obtain ⟨p,r,t,rfl,he,hf,hg⟩ := first_bad cs f g h
  have hh := List.map_congr_left he
  exact ⟨p.map f,t.map f,t.map g,by simp [hf],by simp [hg,hh]⟩

def entries (m : Nat → Nat → Bool) (rs cs : List Nat) := rs.flatMap fun r => cs.map (m r)
theorem entries_length (m : Nat → Nat → Bool) (rs cs : List Nat) : (entries m rs cs).length=rs.length*cs.length := by
  induction rs with
  | nil => simp [entries]
  | cons r rs ih => simpa [entries,Nat.succ_mul,Nat.add_comm] using ih

theorem entries_congr {m n : Nat → Nat → Bool} (rs cs : List Nat)
    (h : ∀ r ∈ rs, ∀ c ∈ cs, m r c=n r c) : entries m rs cs=entries n rs cs :=
  List.flatMap_congr (fun r hr => List.map_congr_left (h r hr))

theorem swap_row {rs cs : List Nat} (hrs : rs.Pairwise (· < ·)) (m : Nat → Nat → Bool)
    {i j : Nat} (hi : i ∈ rs) (hij : i<j)
    (h : ¬BoolOrder (cs.map (fun c => (m i c,m j c)))) :
    Better (entries m rs cs) (entries (fun r c => m (Equiv.swap i j r) c) rs cs) := by
  obtain ⟨p,t,rfl⟩ := List.append_of_mem hi
  have hp : ∀ r ∈ p, Equiv.swap i j r = r := by
    intro r hr
    have hh := (List.pairwise_append.mp hrs).2.2 r hr i List.mem_cons_self
    simp [Equiv.swap_apply_def,hh.ne,(hh.trans hij).ne]
  have he := entries_congr p cs (m := fun r c => m (Equiv.swap i j r) c) (n := m)
    (fun r hr _ _ => by rw [hp r hr])
  have hh := context (bad_better cs (m i) (m j) h) (entries m p cs) (entries m t cs)
    (entries (fun r c => m (Equiv.swap i j r) c) t cs)
  unfold entries at he ⊢ hh
  simp only [List.flatMap_append,List.flatMap_cons,Equiv.swap_apply_left,he]
  exact hh

theorem swap_col {rs cs : List Nat} (hcs : cs.Pairwise (· < ·)) (m : Nat → Nat → Bool)
    {i j : Nat} (hi : i ∈ cs) (hij : i<j)
    (h : ¬BoolOrder (rs.map (fun r => (m r i,m r j)))) :
    Better (entries m rs cs) (entries (fun r c => m r (Equiv.swap i j c)) rs cs) := by
  obtain ⟨p,r,t,rfl,hp,h0,h1⟩ := first_bad rs (m · i) (m · j) h
  have he := entries_congr p cs (m := fun r c => m r (Equiv.swap i j c)) (n := m) (by
    intro z hz c _
    by_cases hc : c=i
    · subst c; simpa using (hp z hz).symm
    · by_cases hc' : c=j
      · subst c; simpa using hp z hz
      · simp [Equiv.swap_apply_def,hc,hc'])
  have hb : Better (cs.map (m r)) (cs.map fun c => m r (Equiv.swap i j c)) := by
    obtain ⟨l,z,heq⟩ := List.append_of_mem hi
    subst cs
    have hleft : l.map (fun c => m r (Equiv.swap i j c)) = l.map (m r) := by
      apply List.map_congr_left
      intro c hc
      have hlt := (List.pairwise_append.mp hcs).2.2 c hc i List.mem_cons_self
      simp [Equiv.swap_apply_def,hlt.ne,(hlt.trans hij).ne]
    exact ⟨l.map (m r),z.map (m r),z.map (fun c => m r (Equiv.swap i j c)),
      by simp [h0],by simp [hleft,h1]⟩
  have hh := context hb (entries m p cs) (entries m t cs)
    (entries (fun r c => m r (Equiv.swap i j c)) t cs)
  unfold entries at he ⊢ hh
  simp only [List.flatMap_append,List.flatMap_cons,he]
  exact hh

/-- Permitted numberings with the indicated row and column exchanges. The
closure identities only refer to the second-layer by outer-layer submatrix. -/
theorem simultaneous {α : Type*} {S : Finset α} (hne : S.Nonempty)
    (m : α → Nat → Nat → Bool) (rs cs : List Nat)
    (hrs : rs.Pairwise (· < ·)) (hcs : cs.Pairwise (· < ·))
    (rows cols : List (Nat×Nat))
    (hr : ∀ p ∈ rows, p.1 ∈ rs ∧ p.1 < p.2)
    (hc : ∀ p ∈ cols, p.1 ∈ cs ∧ p.1 < p.2)
    (rowSwap : ∀ a ∈ S, ∀ p ∈ rows, ∃ b ∈ S, ∀ r ∈ rs, ∀ c ∈ cs,
      m b r c=m a (Equiv.swap p.1 p.2 r) c)
    (colSwap : ∀ a ∈ S, ∀ p ∈ cols, ∃ b ∈ S, ∀ r ∈ rs, ∀ c ∈ cs,
      m b r c=m a r (Equiv.swap p.1 p.2 c)) :
    ∃ a ∈ S, (∀ p ∈ rows, BoolOrder (cs.map fun c => (m a p.1 c,m a p.2 c))) ∧
      ∀ p ∈ cols, BoolOrder (rs.map fun r => (m a r p.1,m a r p.2)) := by
  obtain ⟨a,ha,hmax⟩ := S.exists_max_image (fun a => value (entries (m a) rs cs)) hne
  have hbest (b : α) (hb : b ∈ S) (h : Better (entries (m a) rs cs) (entries (m b) rs cs)) : False :=
    (hmax _ hb).not_gt (value_lt h (by rw [entries_length,entries_length]))
  refine ⟨a,ha,?_,?_⟩
  · intro p hp
    by_contra hn
    obtain ⟨b,hb,he⟩ := rowSwap a ha p hp
    apply hbest b hb
    rw [entries_congr rs cs he]
    exact swap_row hrs _ (hr p hp).1 (hr p hp).2 hn
  · intro p hp
    by_contra hn
    obtain ⟨b,hb,he⟩ := colSwap a ha p hp
    apply hbest b hb
    rw [entries_congr rs cs he]
    exact swap_col hcs _ (hc p hp).1 (hc p hp).2 hn

end H35Order
#print axioms H35Order.simultaneous
