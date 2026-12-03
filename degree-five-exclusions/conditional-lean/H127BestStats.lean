import H127BestRoot
open Finset SimpleGraph
open scoped BigOperators
open private H35c.mem_nbr H35c.cross H35c.nbr from H35_131c
namespace H127
open H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma rootCross_sum {u v : V} (had : G.Adj u v) :
    rootCross G u v = ∑ a ∈ (A G u).erase v, ((common G v a).card-1) := by
  apply sum_congr rfl
  intro a ha
  have h : nb G ((A G v).erase u) a=(common G v a).erase u := by
    ext w; simp [H35c.mem_nbr]; tauto
  have hu : u∈common G v a := (H35c.mem_nbr G).mpr ⟨(mem_A G).mpr had.symm,((mem_A G).mp (mem_erase.mp ha).2).symm⟩
  change (nb G ((A G v).erase u) a).card=_
  rw [h,card_erase_of_mem hu]

variable {G} {reg : Bool} {R : EdgeRoot G reg} (X : EdgeName R)
lemma EdgeName.body_common {z : V} (hz : corner R z) (s : Bool) :
    bits ((sideCell X z).get s) = (common G (R.pt s) z).card := by
  rw [side_get,X.mask_card]
  apply congrArg Finset.card
  ext w
  simp only [H35c.mem_nbr,sideSet,mem_erase]
  constructor
  · rintro ⟨⟨_,ha⟩,hb⟩; exact ⟨ha,hb⟩
  · rintro ⟨ha,hb⟩
    refine ⟨⟨?_,ha⟩,hb⟩
    rintro rfl
    exact R.body_not_first hz (!s) ((mem_A G).mpr hb.symm)

lemma EdgeName.marked_eq : (graphFrame X).special.length=rootMarked G (R.pt false) (R.pt true) := by
  change ((graphCells X).filter Cell.marked).length=_
  rw [graphCells,List.filter_map]
  simp only [List.length_map]
  rw [←List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
  apply congrArg Finset.card
  ext z
  simp only [List.mem_toFinset,List.mem_filter,Finset.mem_toList,bodySet,mem_filter,rootMarked,Function.comp_apply]
  constructor
  · rintro ⟨⟨hz,hc⟩,hm⟩
    refine ⟨hz,hc.1,hc.2.1,fun h => R.body_not_first hc false ((mem_A G).mpr h),
      fun h => R.body_not_first hc true ((mem_A G).mpr h),?_⟩
    change decide (2≤bits ((sideCell X z).get false)+bits ((sideCell X z).get true))=true at hm
    rwa [X.body_common hc,X.body_common hc,decide_eq_true_eq] at hm
  · rintro ⟨hz,h0,h1,ha,hb,hm⟩
    have hc : corner R z := ⟨h0,h1,fun h => ha ((mem_A G).mp (mem_erase.mp h).2),
      fun h => hb ((mem_A G).mp (mem_erase.mp h).2)⟩
    refine ⟨⟨hz,hc⟩,?_⟩
    change decide (2≤bits ((sideCell X z).get false)+bits ((sideCell X z).get true))=true
    rwa [X.body_common hc,X.body_common hc,decide_eq_true_eq]

lemma EdgeName.score_eq {p : Frame} (M : Matches X p) :
    score G (R.pt false) (R.pt true)=100*p.edges.length+p.special.length := by
  unfold score
  rw [M.special.length_eq,M.core.length_eq]
  rw [X.marked_eq,X.core_size false]
  rfl
end H127
