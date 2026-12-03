import H127FreeMapFacts
import H127TiedRoot
open Finset SimpleGraph
open private H35c.adj_active from H35_131c
namespace H127FreeMap
open H127 H127Edge H127Number H127Flex H127Signature H127SAT H127Circuit H127Fine H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {p : Frame} (e : Ix p ≃ ↥(live G)) (P : Fits p (matrix G e))

lemma arm_name {R : EdgeRoot G true} (Y : EdgeName R) (s : Bool) (T : List (Ix p)) (hn : T.Nodup)
    (ha : ∀ x∈T,vertex G e x∈sideSet G R.pt s) :
    ∃ f : Ix p→Branch, (T.map f).Nodup ∧
      ∀ x∈T,limb Y s ⟨f x,by simp [tips]⟩=vertex G e x := by
  let f (x : Ix p) : Branch := if h : vertex G e x∈sideSet G R.pt s then
    (Y.num s ⟨vertex G e x,h⟩).val else 0
  have good (x : Ix p) (h : x∈T) : limb Y s ⟨f x,by simp [tips]⟩=vertex G e x := by
    change (((Y.num s).symm ⟨f x,_⟩).val)=_
    simp only [f,dif_pos (ha x h)]
    exact congrArg Subtype.val ((Y.num s).symm_apply_apply _)
  refine ⟨f,List.Nodup.map_on (fun x hx y hy eq => v_inj G e ?_) hn,good⟩
  rw [←good x hx,←good y hy,eq]

include P in
lemma nbr_arm {u v x : Ix p} (hx : x∈arms p u v) :
    x≠v ∧ G.Adj (vertex G e u) (vertex G e x) := by
  obtain ⟨hn,ht⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2
  refine ⟨by simpa using hn,(matrix_true G e ..).mp ?_⟩
  rw [←eval_edge P,beq_iff_eq.mp ht];rfl

include P in
set_option maxHeartbeats 900000 in
lemma row_sound (C : EdgeCase G true) (allowed : Fin NFrames→Bool)
    (cover : ∀ k, Unsat (coverCNF k))
    (keep : ∀ (T : EdgeRoot G true) (k) (Y : EdgeName T), Matches Y (entry k) → allowed k=true)
    (noRep : ∀ x∈live G,repeatsAt G x=0)
    (cap : ∀ a b,G.Adj a b → score G a b≤p.special.length)
    (u v : Ix p) : clauseTrue (Node.read (assignment (matrix G e))) (row p (pool allowed p).eraseDups u v) := by
  let g := assignment (matrix G e)
  simp only [row]
  split
  next size =>
    by_cases uv : G.Adj (vertex G e u) (vertex G e v)
    · let q := fun s : Bool => if s then vertex G e v else vertex G e u
      have B0 := budgets130 G C.far C.deg C.edges C.size (v_mem G e u)
      have B1 := budgets130 G C.far C.deg C.edges C.size (v_mem G e v)
      let R : EdgeRoot G true := ⟨q,uv,by intro s; cases s <;> simp [q,B0.1,B1.1],
        by intro s; cases s; exact B0.2.1; exact B1.2.1,
        fun x hx _ => (budgets130 G C.far C.deg C.edges C.size hx).1,fun _ _ => noRep⟩
      obtain ⟨k,Y,M⟩ := R.choose_frame C cover
      have cross : rootCross G (vertex G e u) (vertex G e v)=0 :=
        Nat.eq_zero_of_le_zero ((cross_le_repeats C uv).trans_eq (noRep _ (v_mem G e u)))
      have ze : (entry k).edges.length=0 := M.core.length_eq.trans ((Y.core_size false).trans cross)
      have fr : (entry k).free=true := by simpa [Frame.free,M.reg_eq] using ze
      have max := cap _ _ uv
      change score G (R.pt false) (R.pt true) ≤ p.special.length at max
      rw [Y.score_eq M,ze] at max
      have spec : k∈(List.finRange NFrames).filter (fun k => (entry k).free && allowed k &&
          decide ((entry k).special.length≤p.special.length)) := by
        simp [fr,keep R k Y M,show (entry k).special.length≤p.special.length by omega]
      obtain ⟨l,ndL,hL⟩ := arm_name e Y false (arms p u v) ((List.nodup_finRange _).filter _) (by
        intro x hx
        obtain ⟨hn,ha⟩ := nbr_arm e P hx
        exact mem_erase.mpr ⟨fun eq => hn (v_inj G e eq),(mem_A G).mpr ha⟩)
      obtain ⟨r,ndR,hR⟩ := arm_name e Y true (arms p v u) ((List.nodup_finRange _).filter _) (by
        intro x hx
        obtain ⟨hn,ha⟩ := nbr_arm e P hx
        exact mem_erase.mpr ⟨fun eq => hn (v_inj G e eq),(mem_A G).mpr ha⟩)
      have left := injection_mem ndL (fun _ _ => List.mem_finRange _)
      have right := injection_mem ndR (fun _ _ => List.mem_finRange _)
      rw [List.length_map,size.1] at left
      rw [List.length_map,size.2] at right
      have w : pattern (entry k) ((arms p u v).map l) ((arms p v u).map r)∈(pool allowed p).eraseDups :=
        List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨k,spec,List.mem_flatMap.mpr ⟨_,left,List.mem_map.mpr ⟨_,right,rfl⟩⟩⟩)
      apply (row_iff ..).mpr
      refine ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _),accept_true _ _ _ ?_⟩
      convert w using 1
      simp only [pattern,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
      apply List.flatMap_congr
      intro x hx
      apply List.map_congr_left
      intro y hy
      apply Bool.eq_iff_iff.mpr
      rw [share_iff e P,link_iff Y M ⟨l x,by simp [tips]⟩ ⟨r y,by simp [tips]⟩,hL x hx,hR y hy]
      rfl
    · exact (row_iff ..).mpr ⟨_,List.mem_cons_self,by simp [val_neg,eval_edge P,matrix,uv]⟩
  next => exact (row_iff ..).mpr ⟨_,List.mem_singleton_self _,rfl⟩

end H127FreeMap
#print axioms H127FreeMap.row_sound
