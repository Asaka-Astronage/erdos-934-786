import H127EdgeGeometry
import H127EdgePopulation
open Finset SimpleGraph
open scoped BigOperators
open private H35c.mem_nbr H35c.nbr H35c.outer_degree H35c.directions H35c.directions_cover from H35_131c
namespace H127Edge
open H127 H127Number H127SAT
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma portion {p : Frame} (e : Ix p ≃ ↥(live G)) (L : List (Ix p)) (hn : L.Nodup)
    (S : Finset V) (hs : S⊆live G) (hl : ∀ i,i∈L ↔ vertex G e i∈S) (f : Ix p→Bool)
    (Q : V→Prop) [DecidablePred Q] (he : ∀ i∈L, f i=true ↔ Q (vertex G e i)) :
    L.countP f=(S.filter Q).card := by
  rw [count_to_sum,card_eq_sum_ones,sum_filter]
  apply named_sum G e L hn S hs hl
  intro i hi
  by_cases h : f i=true
  · simp [h,(he i hi).mp h]
  · have hh := mt (he i hi).mpr h; simp [Bool.eq_false_iff.mpr h,hh]

lemma branch_swap (S : Finset V) (a x : V) : nb G (nb G S a) x=nb G (nb G S x) a := by
  ext z; simp [nb,H35c.mem_nbr,and_assoc,and_comm,and_left_comm]

noncomputable abbrev branchSize (G : SimpleGraph V) [DecidableRel G.Adj] (u x i : V) := (nb G (nb G (B G u) i) x).card
lemma branch_presence {u x i : V} (hi : i∈A G u) :
    0<branchSize G u x i ↔ i∈dirs G u x := by
  constructor
  · intro hp
    obtain ⟨z,hz⟩ := card_pos.mp hp
    obtain ⟨hz,hxz⟩ := (H35c.mem_nbr G).mp hz
    obtain ⟨hz,hiz⟩ := (H35c.mem_nbr G).mp hz
    exact mem_biUnion.mpr ⟨z,(H35c.mem_nbr G).mpr ⟨hz,hxz⟩,(H35c.mem_nbr G).mpr ⟨hi,hiz.symm⟩⟩
  · intro hp
    obtain ⟨z,hz,hi'⟩ := mem_biUnion.mp hp
    obtain ⟨hz,hxz⟩ := (H35c.mem_nbr G).mp hz
    exact card_pos.mpr ⟨z,(H35c.mem_nbr G).mpr ⟨(H35c.mem_nbr G).mpr ⟨hz,((H35c.mem_nbr G).mp hi').2.symm⟩,hxz⟩⟩

lemma sum_branches (u x : V) : (∑ i∈A G u, branchSize G u x i)=parents G u x+extraPaths G u x := by
  rw [←path_count]
  simp only [branchSize,branch_swap (B G u) _ x]
  exact arcs_flip (A G u) (nb G (B G u) x)

lemma branch_duplicates (u x : V) :
    (∑ i∈A G u,(branchSize G u x i-1))+directionCount G u x=parents G u x+extraPaths G u x := by
  have ht : (A G u).filter (·∈dirs G u x)=dirs G u x := by
    ext i; simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨H35c.dir_subset G u x h,h⟩⟩
  change _+(dirs G u x).card=_
  rw [←ht,card_eq_sum_ones,sum_filter,←sum_add_distrib,←sum_branches]
  apply sum_congr rfl
  intro i hi
  simp only [←branch_presence hi]
  split <;> omega

lemma neighbor_bound (S : Finset V) (x : V) : (nb G S x).card≤G.degree x := by
  rw [←G.card_neighborFinset_eq_degree]
  exact card_le_card fun z hz => (G.mem_neighborFinset _ _).mpr ((H35c.mem_nbr G).mp hz).2

variable {reg : Bool} {R : EdgeRoot G reg} {p : Frame} (X : EdgeName R) (C : EdgeCase G reg)
  (M : Matches X p) (e : Ix p ≃ ↥(live G)) (hn : ∀ i,tint X (vertex G e i)=label p i)

include hn
lemma in_first (s : Bool) (i : Ix p) : i∈first p s ↔ vertex G e i∈A G (R.pt s) := by
  simp [first,select,sites,←hn,X.first_tint]
lemma in_second (s : Bool) (i : Ix p) : i∈second p s ↔ vertex G e i∈B G (R.pt s) := by
  simp [second,select,sites,←hn,X.second_tint]
lemma in_outer (s : Bool) (i : Ix p) : i∈outer p s ↔ vertex G e i∈U G (R.pt s) := by
  simp [outer,select,sites,←hn,X.last_tint s (v_mem G e i)]

omit hn in
lemma select_unique (q : Label→Bool) : (select p q).Nodup := (List.nodup_finRange _).filter _

include C M
lemma first_arcs (s : Bool) {i : Ix p} (hi : i∈first p s) (z : Ix p) :
    (allowed p (label p i) (label p z)).getD false=matrix G e i z := by
  rw [←hn i,←hn z]
  exact X.first_arc C M ((in_first X e hn ..).mp hi) (v_mem G e z)

lemma in_branch (s : Bool) {i : Ix p} (hi : i∈first p s) (z : Ix p) :
    z∈branch p s i ↔ vertex G e z∈nb G (B G (R.pt s)) (vertex G e i) := by
  simp [branch,in_second X e hn,first_arcs X C M e hn s hi,nb,H35c.mem_nbr]

lemma first_parent (s : Bool) (z : Ix p) : parentCount p s z=(common G (R.pt s) (vertex G e z)).card := by
  unfold parentCount
  apply portion e _ (select_unique _) _ (first_live G _) (in_first X e hn s) _ (G.Adj (vertex G e z))
  intro i hi
  rw [first_arcs X C M e hn s hi,matrix_true,G.adj_comm]

omit C M in
lemma outer_parent (s : Bool) (x : Ix p) : rawCount (m:=matrix G e) s x=parents G (R.pt s) (vertex G e x) := by
  exact portion e _ (select_unique _) _ (second_live G _) (in_second X e hn s) _ _ (fun i _ => matrix_true ..)

lemma branch_parent (s : Bool) (x : Ix p) {i : Ix p} (hi : i∈first p s) :
    rawBranch (m:=matrix G e) s x i=branchSize G (R.pt s) (vertex G e x) (vertex G e i) := by
  apply portion e _ ((select_unique _).filter _) _ _ (in_branch X C M e hn s hi) _ _ (fun _ _ => matrix_true ..)
  exact fun z hz => second_live G _ ((H35c.mem_nbr G).mp hz).1

lemma dir_named (s : Bool) (x : Ix p) {i : Ix p} (hi : i∈first p s) :
    rawDir (m:=matrix G e) s x i=true ↔ vertex G e i∈dirs G (R.pt s) (vertex G e x) := by
  simp only [rawDir,decide_eq_true_eq,branch_parent X C M e hn s x hi,branch_presence ((in_first X e hn ..).mp hi)]

lemma extra_named (s : Bool) (x : Ix p) : rawExtra (m:=matrix G e) s x=extraPaths G (R.pt s) (vertex G e x) := by
  unfold rawExtra extraPaths
  rw [show nb G (B G (R.pt s)) (vertex G e x)=(B G (R.pt s)).filter (G.Adj (vertex G e x)) from rfl,sum_filter]
  apply named_sum G e _ (select_unique _) _ (second_live G _) (in_second X e hn s)
  intro i _
  simp [matrix,first_parent X C M e hn]

lemma dup_named (s : Bool) (x : Ix p) :
    rawDup (m:=matrix G e) s x+directionCount G (R.pt s) (vertex G e x)=parents G (R.pt s) (vertex G e x)+extraPaths G (R.pt s) (vertex G e x) := by
  rw [←branch_duplicates]; congr 1
  apply named_sum G e _ (select_unique _) _ (first_live G _) (in_first X e hn s)
  intro i hi; rw [branch_parent X C M e hn s x hi]

omit hn C M in
lemma charge_identity {a Q d t : Nat} (ha : a≤5) (h0 : a=0 → Q=0) (hd : d+t=a+Q) :
    6-a*(5-a)+Q*(a-1)+d*(5-a)=6+4*Q-t*(5-a) := by
  interval_cases a <;> simp_all <;> omega

lemma loss_named (s : Bool) (x : Ix p) (hx : x∈outer p s) (h5 : G.degree (vertex G e x)=5) :
    rawLoss (m:=matrix G e) s x=pathLoss G (R.pt s) (vertex G e x) := by
  let u := R.pt s
  let z := vertex G e x
  have ha := (neighbor_bound (B G u) z).trans (C.deg z)
  have hzero (hz : parents G u z=0) : extraPaths G u z=0 := by
    have := card_eq_zero.mp hz
    simp [extraPaths,this]
  have hh := H35c.outer_degree G ((in_outer X e hn ..).mp hx)
  change parents G u z+inside G u z=G.degree z at hh
  have hb : inside G u z=5-parents G u z := by change G.degree z=5 at h5; omega
  unfold rawLoss pathLoss
  rw [outer_parent X e hn,extra_named X C M e hn]
  change _=6+4*extraPaths G u z-directionCount G u z*inside G u z
  rw [hb]
  exact charge_identity ha hzero (dup_named X C M e hn s x)

lemma overlap_named (s : Bool) : 2*overlapN (m:=matrix G e) s=arcOverlap G (R.pt s) := by
  let u := R.pt s
  let w := fun x y => if G.Adj x y then overlap G u x y else 0
  have hs (x y : V) : w x y=w y x := by simp only [w,G.adj_comm y x,overlap,inter_comm (dirs G u y)]
  have hd (x) : w x x=0 := by simp [w]
  have inter (x y : Ix p) : (first p s).countP (fun i => rawDir (m:=matrix G e) s x i && rawDir (m:=matrix G e) s y i)=
      overlap G u (vertex G e x) (vertex G e y) := by
    let S := dirs G u (vertex G e x) ∩ dirs G u (vertex G e y)
    have heq : (A G u).filter (·∈S)=S := by
      ext z; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨H35c.dir_subset G _ _ (mem_inter.mp h).1,h⟩⟩
    change _=S.card
    rw [←heq]
    apply portion e _ (select_unique _) _ (first_live G u) (in_first X e hn s)
    intro i hi
    simp [S,dir_named X C M e hn s x hi,dir_named X C M e hn s y hi,u]
  unfold overlapN
  simp_rw [inter]
  have hh := named_double G e (outer p s) (select_unique _) (U G u) (outer_live G u) (in_outer X e hn s) w hs hd
  simp only [w,matrix,decide_eq_true_eq] at hh ⊢
  apply hh.trans
  unfold arcOverlap
  exact sum_congr rfl fun _ _ => (sum_filter ..).symm

end H127Edge
