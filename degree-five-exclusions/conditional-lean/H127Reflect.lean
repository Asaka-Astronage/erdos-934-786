import H127BestChoice
open Finset SimpleGraph
open scoped BigOperators
namespace H127
open H127Edge H127Number H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma score_comm (x y : V) : score G x y=score G y x := by
  unfold score rootCross rootMarked
  rw [arcs_flip]
  congr 2
  ext z
  simp only [mem_filter,Nat.add_comm (common G y z).card (common G x z).card]
  tauto

def EdgeRoot.reflect (R : EdgeRoot G true) : EdgeRoot G true where
  pt s := R.pt (!s)
  joins := R.joins.symm
  degree s := by cases s <;> exact R.degree _
  ind s := R.ind (!s)
  high x hx _ := R.high x hx (.inl rfl)
  square h hn := R.square h (fun ⟨a,ha,b,hb,hg⟩ => hn ⟨b,hb,a,ha,hg.symm⟩)

variable {R : EdgeRoot G true} (X : EdgeName R)
def EdgeName.reflect : EdgeName R.reflect :=
  ⟨fun s => by cases s <;> exact X.num _⟩
lemma reflect_body : bodySet R.reflect=bodySet R := by
  ext z; change (z∈(live G).filter _ ↔ z∈(live G).filter _)
  rw [mem_filter,mem_filter]; change (_ ∧ z≠R.pt true ∧ z≠R.pt false ∧ z∉sideSet G R.pt true ∧ z∉sideSet G R.pt false) ↔ _; unfold corner; tauto
lemma reflect_cell (x : V) : sideCell X.reflect x=(sideCell X x).swap := rfl
lemma reflect_pairs : (edgePairs R.reflect).toList.Perm ((edgePairs R).toList.map Prod.swap) := by
  apply (List.perm_ext_iff_of_nodup (edgePairs R.reflect).nodup_toList
    ((edgePairs R).nodup_toList.map Prod.swap_injective)).mpr
  rintro ⟨x,y⟩
  simp [edgePairs,EdgeRoot.reflect,sideSet,Prod.exists,adj_comm, and_comm,and_left_comm,and_assoc]
lemma reflect_core : (graphCore X.reflect).Perm ((graphCore X).map Prod.swap) := by
  have h := (reflect_pairs (R:=R)).map (pairColor X.reflect)
  have sw (t : V×V) : pairColor X.reflect t.swap=(pairColor X t).swap := by rcases t with ⟨x,y⟩; rfl
  simpa only [graphCore,List.map_map,Function.comp_def,sw] using h
lemma reflect_special : (graphFrame X.reflect).special=((graphFrame X).special).map Prod.swap := by
  change (((bodySet R.reflect).toList.map (sideCell X.reflect)).filter Cell.marked)=_
  rw [reflect_body]
  have hm (c : H127Edge.Cell) : H127Edge.Cell.marked c.swap=c.marked := by simp [Cell.marked,Nat.add_comm]
  change _=(((bodySet R).toList.map (sideCell X)).filter Cell.marked).map Prod.swap
  simp only [List.filter_map,List.map_map,Function.comp_def,reflect_cell,hm]
  rfl

structure Mirror (p q : Frame) (g : Motion) : Prop where
  regular : q.regular=true
  core : q.edges.Perm ((p.edges.map Prod.swap).map (ren g))
  special : q.special.Perm ((p.special.map Prod.swap).map (ren g))
instance (p q : Frame) (g : Motion) : Decidable (Mirror p q g) := decidable_of_iff
  (q.regular=true ∧ q.edges.Perm ((p.edges.map Prod.swap).map (ren g)) ∧
    q.special.Perm ((p.special.map Prod.swap).map (ren g)))
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.regular,h.core,h.special⟩⟩
lemma mirror_name {p q : Frame} (M : Matches X p) {g : Motion} (h : Mirror p q g) :
    ∃ Y : EdgeName R.reflect,Matches Y q := by
  have hk : keeps true g := by simp [keeps,tips]
  refine ⟨X.reflect.turn g hk,h.regular,?_,?_⟩
  · rw [EdgeName.turn_core]
    exact h.core.trans (((M.core.map Prod.swap).trans (reflect_core X).symm).map (ren g))
  · rw [EdgeName.turn_special,reflect_special]
    exact h.special.trans ((M.special.map Prod.swap).map (ren g))

end H127
#print axioms H127.mirror_name
