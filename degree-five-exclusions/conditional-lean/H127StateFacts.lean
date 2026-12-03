import H127StateEncoding
import H127SigModel
import H127TiedRoot
open Finset SimpleGraph
open scoped BigOperators
open private H35c.adj_active from H35_131c
namespace H127State
open H127 H127Edge H127Flex H127Number H127Circuit H127SAT H127Twin H127Fine H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {p : Frame} (e : Ix p ≃ ↥(live G))

lemma repeat_eq (C : EdgeCase G true) (x : Ix p) : repN (matrix G e) x=repeatsAt G (vertex G e x) := by
  let z := vertex G e x
  let F := fun w => if w∈B G z then (common G z w).card-1 else 0
  have rb := (budgets130 G C.far C.deg C.edges C.size (v_mem G e x)).2.2
  change 20*repeatsAt G z+_ ≤ 62 at rb
  have part (i : Ix p) : rep (matrix G e) x i = F (vertex G e i) := by
    unfold rep
    split
    next h =>
      have hb : vertex G e i∉B G z := by
        intro hB
        obtain ⟨hn,ha,_⟩ := (mem_B G).mp hB
        rcases h with eq|edge
        · exact hn (congrArg (vertex G e) eq)
        · exact ha ((matrix_true G e ..).mp edge)
      simp [F,hb]
    next h =>
      have hn : z≠vertex G e i := fun eq => h (.inl (v_inj G e eq))
      have ha : ¬G.Adj z (vertex G e i) := fun edge => h (.inr ((matrix_true G e ..).mpr edge))
      rw [named_common]
      change min 3 ((common G z (vertex G e i)).card-1)=F (vertex G e i)
      by_cases hb : vertex G e i∈B G z
      · have sub := single_le_sum (f:=fun w => (common G z w).card-1) (fun _ _ => Nat.zero_le _) hb
        rw [repeatSum] at sub
        simp only [F,if_pos hb]
        omega
      · have he : common G z (vertex G e i)=∅ := not_nonempty_iff_eq_empty.mp (fun w => hb ((mem_B G).mpr ⟨hn,ha,w⟩))
        simp [F,hb,he]
  calc
    _ = ((sites p.shape).map fun i => F (vertex G e i)).sum := congrArg List.sum (List.map_congr_left (fun i _ => part i))
    _ = ∑ w∈live G,F w := named_sum G e _ (List.nodup_finRange _) _ (Subset.rfl)
      (fun i => ⟨fun _ => v_mem G e i,fun _ => List.mem_finRange _⟩) _ _ (fun _ _ => rfl)
    _ = _ := by
      unfold F
      rw [←sum_filter]
      have he : (live G).filter (fun w => w∈B G z)=B G z := by
        ext w; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨second_live G z h,h⟩⟩
      rw [he,repeatSum]

lemma marks_eq (P : Fits p (matrix G e)) (u v : Ix p) :
    (marks p (arc p) (nearBit p.shape (arc p)) (fun a b => atLeast 2 (commonBits p.shape (arc p) a b)) u v).countP
      (val (assignment (matrix G e)))=rootMarked G (vertex G e u) (vertex G e v) := by
  rw [←marks_transport e u v]
  simp only [marks,List.countP_map,List.countP_filter]
  apply congrArg ((sites p.shape).countP)
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_def,Bool.and_eq_true,bne_iff_ne,val_conj,val_disj,val_neg,Bool.not_eq_true',
    Bool.or_eq_true_iff,eval_edge P,eval_near P,Compatible.commonLevel P.compatible,admissibleMark,
    decide_eq_true_eq,isNear]
  by_cases hu : z=u <;> by_cases hv : z=v <;> cases h : matrix G e u z <;> cases j : matrix G e v z <;> simp [*,h,j] <;> omega

lemma witness (allowed : Fin NFrames→Bool) (C : EdgeCase G true)
    (cover : ∀ i,Unsat (coverCNF i))
    (keep : ∀ (R : EdgeRoot G true) (k) (Y : EdgeName R), Matches Y (entry k) → allowed k=true)
    (noRep : p.free=true → ∀ x∈live G,repeatsAt G x=0)
    {u v : V} (uv : G.Adj u v) (eligible : p.free=true ∨ 0<rootCross G u v)
    (cap : score G u v≤100*p.edges.length+p.special.length) :
    Stat.mk (rootCross G u v) (rootMarked G u v) (repeatsAt G u) (repeatsAt G v)∈pool allowed p := by
  let q := fun s : Bool => if s then v else u
  have b0 := budgets130 G C.far C.deg C.edges C.size (H35c.adj_active G uv)
  have b1 := budgets130 G C.far C.deg C.edges C.size (H35c.adj_active G uv.symm)
  let R : EdgeRoot G true := ⟨q,uv,by intro s; cases s <;> simp [q,b0.1,b1.1],by intro s; cases s; exact b0.2.1;exact b1.2.1,
    fun x hx _ => (budgets130 G C.far C.deg C.edges C.size hx).1,by
      intro _ hn
      rcases eligible with hf|hp
      · exact noRep hf
      · exact (hn ((cross_pos G q).mp hp)).elim⟩
  obtain ⟨k,Y,M⟩ := R.choose_frame C cover
  change score G (R.pt false) (R.pt true)≤_ at cap
  rw [Y.score_eq M] at cap
  refine List.mem_eraseDups.mpr (List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_finRange _,by simp [M.reg_eq,keep R k Y M,cap]⟩,?_⟩)
  change Stat.mk _ _ _ _ = Stat.mk _ _ _ _
  congr 1
  · exact M.core.length_eq.trans (Y.core_size false)
  · exact M.special.length_eq.trans Y.marked_eq
  · exact M.excess_eq Y false
  · exact M.excess_eq Y true
end H127State
