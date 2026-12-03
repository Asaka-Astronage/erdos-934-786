import H127FineModel
import H127Tight

open Finset SimpleGraph
open scoped BigOperators
open private H35c.active_mem H35c.adj_active H35c.near H35c.close_edges H35c.mem_nbr H35c.nbr
  H35c.outer_spec H35c.directions H35c.directions_cover H35c.outer_degree from H35_131c

namespace H127Number
open H127 H127SAT H127Fine
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {s : Shape} (e : Id s ≃ ↥(live G))

def vertex (x : Id s) : V := (e x).val
def matrix : Matrix s := fun x y => decide (G.Adj (vertex G e x) (vertex G e y))

lemma v_inj : Function.Injective (vertex G e) := fun _ _ h => e.injective (Subtype.ext h)
lemma v_mem (x) : vertex G e x ∈ live G := (e x).property
lemma names {z : V} (hz : z ∈ live G) : ∃ i, vertex G e i = z :=
  ⟨e.symm ⟨z,hz⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
@[simp] lemma matrix_true (x y : Id s) : matrix G e x y=true ↔ G.Adj (vertex G e x) (vertex G e y) := by
  simp [matrix]
lemma matrix_symm (x y) : matrix G e x y=matrix G e y x := by
  simp only [matrix,G.adj_comm (vertex G e x) (vertex G e y)]
lemma matrix_diag (x) : matrix G e x x=false := by simp [matrix]

lemma named_count (p : Id s → Bool) (S : Finset V) (hl : S ⊆ live G)
    (hp : ∀ x, p x=true ↔ vertex G e x ∈ S) : (sites s).countP p=S.card := by
  classical
  let T := (sites s).filter p
  have hnod : T.Nodup := (List.nodup_finRange _).filter _
  rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup hnod]
  apply card_bij (fun x _ => vertex G e x)
  · intro x hx
    exact (hp x).mp (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  · intro _ _ _ _ he; exact v_inj G e he
  · intro z hz
    obtain ⟨x,rfl⟩ := names G e (hl hz)
    exact ⟨x,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _,(hp x).mpr hz⟩),rfl⟩

lemma named_degree (x) : (sites s).countP (matrix G e x)=G.degree (vertex G e x) := by
  rw [← G.card_neighborFinset_eq_degree]
  exact named_count G e _ _ (fun z hz => H35c.adj_active G (show G.Adj (vertex G e x) z by simpa using hz).symm)
    (fun z => by simp)

lemma named_common (x y) : commonN (matrix G e) x y = (common G (vertex G e x) (vertex G e y)).card := by
  unfold commonN
  apply named_count G e
  · intro z hz; exact H35c.adj_active G ((H35c.mem_nbr G).mp hz).2.symm
  · intro z
    simp [common,H35c.mem_nbr,nb,mem_A,G.adj_comm]

lemma named_near (x y) : isNear (matrix G e) x y = true ↔
    G.Adj (vertex G e x) (vertex G e y) ∨ (common G (vertex G e x) (vertex G e y)).Nonempty := by
  simp [isNear,named_common,card_pos]

lemma named_atTwo (x y) : atTwo (matrix G e) x y = true ↔ vertex G e y ∈ B G (vertex G e x) := by
  simp only [atTwo,Bool.and_eq_true,decide_eq_true_eq,named_near,Bool.not_eq_true',Bool.eq_false_iff,
    matrix_true,mem_B,ne_eq,(v_inj G e).eq_iff]
  tauto

lemma named_close (hf : Admissible G) (x y v w : Id s)
    (hxv : x≠v) (hxw : x≠w) (hyv : y≠v) (hyw : y≠w)
    (hxy : matrix G e x y=true) (hvw : matrix G e v w=true) :
    isNear (matrix G e) x v=true ∨ isNear (matrix G e) x w=true ∨
    isNear (matrix G e) y v=true ∨ isNear (matrix G e) y w=true := by
  obtain ⟨a,ha,b,hb,hab⟩ := H35c.close_edges G hf ((matrix_true ..).mp hxy) ((matrix_true ..).mp hvw)
  have hne (i j : Id s) (h : i≠j) (hn : G.edist (vertex G e i) (vertex G e j)<3) :
      isNear (matrix G e) i j=true := by
    rcases H35c.near G hn with he | hadj | ⟨z,hiz,hzj⟩
    · exact (h (v_inj G e he)).elim
    · exact (named_near G e i j).mpr (.inl hadj)
    · exact (named_near G e i j).mpr (.inr ⟨z,(H35c.mem_nbr G).mpr ⟨(mem_A G).mpr hiz,hzj.symm⟩⟩)
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact .inl (hne _ _ hxv hab)
  · exact .inr (.inl (hne _ _ hxw hab))
  · exact .inr (.inr (.inl (hne _ _ hyv hab)))
  · exact .inr (.inr (.inr (hne _ _ hyw hab)))

end H127Number
