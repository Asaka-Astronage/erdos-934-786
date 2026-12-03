import H127EdgeModel
import H127TwinTransport
open Finset SimpleGraph
open scoped BigOperators
open private H35c.mem_nbr H35c.nbr H35c.cross from H35_131c
namespace H127Edge
open H127 H127SAT H127Number H127Fine

lemma sum_flat {α β : Type*} (xs : List α) (f : α→List β) (g : β→Nat) :
    ((xs.flatMap f).map g).sum=(xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs <;> simp_all

lemma count_to_sum {α : Type*} (xs : List α) (f : α→Bool) :
    xs.countP f=(xs.map (fun x => (f x).toNat)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [List.countP_cons,h,ih,Nat.add_comm]

lemma pair_sum_eq (L : List (Fin n)) (hn : L.Nodup) (w : Fin n→Fin n→Nat) :
    ((pairs L).map (fun (x,y) => w x y)).sum =
      ∑ x∈L.toFinset,∑ y∈L.toFinset,if x<y then w x y else 0 := by
  rw [pairs,sum_flat,← List.sum_toFinset _ hn]
  apply sum_congr rfl
  intro x hx
  simp only [List.map_map,Function.comp_def]
  rw [←List.sum_toFinset _ (hn.filter _)]
  have hf : (L.filter (fun y => decide (x<y))).toFinset=L.toFinset.filter (fun y => x<y) := by
    ext y; simp
  rw [hf,sum_filter]

lemma double_pairs (L : List (Fin n)) (hn : L.Nodup) (w : Fin n→Fin n→Nat)
    (hs : ∀ x y, w x y=w y x) (hd : ∀ x, w x x=0) :
    2*((pairs L).map (fun (x,y) => w x y)).sum = ∑ x∈L.toFinset,∑ y∈L.toFinset,w x y := by
  rw [pair_sum_eq _ hn,two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rcases lt_trichotomy x y with h|rfl|h
  · simp [h,h.not_gt]
  · simp [hd]
  · simp [h,h.not_gt,hs y x]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {s : Shape} (e : Id s ≃ ↥(live G))

lemma named_double (L : List (Id s)) (hn : L.Nodup) (S : Finset V) (hsub : S⊆live G)
    (hL : ∀ i, i∈L ↔ vertex G e i∈S) (w : V→V→Nat) (hs : ∀ x y, w x y=w y x) (hd : ∀ x,w x x=0) :
    2*((pairs L).map (fun (x,y) => w (vertex G e x) (vertex G e y))).sum=∑ x∈S,∑y∈S,w x y := by
  rw [double_pairs L hn (fun x y => w (vertex G e x) (vertex G e y)) (fun _ _ => hs ..) (fun _ => hd _)]
  rw [List.sum_toFinset _ hn]
  apply named_sum G e L hn S hsub hL _ _ _
  intro i hi; rw [List.sum_toFinset _ hn]
  exact named_sum G e L hn S hsub hL _ _ (fun _ _ => rfl)

lemma named_inner (L : List (Id s)) (hn : L.Nodup) (S : Finset V) (hsub : S⊆live G)
    (hL : ∀ i, i∈L ↔ vertex G e i∈S) :
    2*(pairs L).countP (fun (x,y) => matrix G e x y)=arcs G S S := by
  rw [count_to_sum]
  have hh := named_double G e L hn S hsub hL (fun x y => (decide (G.Adj x y)).toNat)
    (fun x y => by simp only [G.adj_comm x y]) (fun x => by simp)
  apply hh.trans
  apply sum_congr rfl
  intro x _
  simp only [nb,H35c.nbr,card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro y _; by_cases he : G.Adj x y <;> simp [he]

lemma allInner_eq (p : Frame) (e' : Ix p ≃ ↥(live G)) (v : Ix p) :
    2*allInner (m:=matrix G e') v=arcs G (B G (vertex G e' v)) (B G (vertex G e' v)) := by
  let B := H127.B G (vertex G e' v)
  let w := fun x y => if x∈B ∧ y∈B ∧ G.Adj x y then 1 else 0
  have hs (x y) : w x y=w y x := by simp only [w,G.adj_comm y x]; grind
  have h0 (x) : w x x=0 := by simp [w]
  unfold allInner
  rw [count_to_sum]
  have replace (t : Ix p × Ix p) : (matrix G e' t.1 t.2 && atTwo (matrix G e') v t.1 && atTwo (matrix G e') v t.2).toNat=
    w (vertex G e' t.1) (vertex G e' t.2) := by
    have hh (b : Bool) : b.toNat=if b then 1 else 0 := by cases b <;> rfl
    rw [hh]; simp [w,B,Bool.and_eq_true,named_atTwo,and_comm,and_left_comm]
  simp_rw [replace]
  have he := named_double G e' (sites p.shape) (List.nodup_finRange _) (live G) (Subset.rfl)
    (fun i => ⟨fun _ => v_mem G e' i,fun _ => List.mem_finRange _⟩) w hs h0
  apply he.trans
  have heq : (live G).filter (·∈B)=B := by ext z; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨second_live G _ h,h⟩⟩
  change _ = ∑ x∈B, (nb G B x).card
  calc
    _ = ∑ y∈live G, if y∈B then (nb G B y).card else 0 := by
      apply sum_congr rfl
      intro y _
      by_cases hy : y∈B
      · simp only [w,hy,true_and,ite_true]
        have eq : (live G).filter (fun z => z∈B ∧ G.Adj y z)=nb G B y := by
          ext z; simp only [mem_filter,nb,H35c.mem_nbr]
          exact ⟨And.right,fun h => ⟨second_live G _ h.1,h⟩⟩
        rw [←eq,card_eq_sum_ones,sum_filter]
      · simp [w,hy]
    _ = _ := by rw [←sum_filter,heq]

end H127Edge
