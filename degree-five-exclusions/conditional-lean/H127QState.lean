import H127QEval
namespace H127Q
open H127Circuit H127SAT H127Fine H35Gadgets
def loadEx (q : Family) (W : State) (i : Axis) :=
  ((picks q).map (fun x => coord (W.vec x) i)).sum
def loadNorm (W : State) (i : Axis) := ((groups.filter (fun j => i∈pairAt j)).map W.n).sum
def directed (W : State) (x y : Nat) := W.edge (min x y) (max x y)
def degEx (q : Family) (W : State) (x : Nat) :=
  (((picks q).filter (· != x)).countP (directed W x)) + (groups.map (W.link x)).sum
def inCount (q : Family) (W : State) (j : Group) := ((picks q).map (W.link · j)).sum
def current (q : Family) (W : State) : Configuration := ⟨(picks q).map W.vec,groups.map W.n⟩

structure Witness (q : Family) (W : State) : Prop where
  belong : ∀ x∈picks q,W.vec x∈eligible q x
  sizes : ∀ j,W.n j≤16
  sorted : ∀ x∈picks q,0<x → deg q (x-1)=deg q x → (W.vec (x-1)).val≤(W.vec x).val
  population : (groups.map W.n).sum=30-q.slots.length
  loss : ((picks q).map (fun x => charge (W.vec x))).sum≤8-4*q.inn
  loads : ∀ i,16-q.inn≤loadEx q W i+loadNorm W i ∧ loadEx q W i+loadNorm W i≤16
  reps : ∀ i,((picks q).map (fun x => coord (W.vec x) i-1)).sum≤2
  link_degree : ∀ x∈picks q,∀ j,W.link x j≤5-deg q x
  ex_degree : ∀ x∈picks q,degEx q W x=5-deg q x
  adjacent : ∀ x∈picks q,∀ y∈picks q,x<y → directed W x y=true → ∀ i,0<coord (W.vec x) i ∨ 0<coord (W.vec y) i
  link_size : ∀ x∈picks q,∀ j,W.link x j≤W.n j
  link_cover : ∀ x∈picks q,∀ j,0<W.link x j → ∀ i,i∉pairAt j → 0<coord (W.vec x) i
  pair_limit : ∀ j,W.paired (baseGroup j)≤48
  pair_product : ∀ j,W.paired (baseGroup j)≤W.n j*W.n (opp j)
  group_degree : ∀ j,inCount q W j+W.paired (baseGroup j)=3*W.n j

lemma coord_bound (v : Code) (i : Axis) : coord v i≤3 := by
  have := Nat.mod_lt (v.val/4^(3-i.val)) (by decide : 0<4); unfold coord; omega

variable {q : Family} {W : State} (H : Witness q W)
include H
lemma domain_sound : ∀ c∈domainRows q, clauseTrue (Node.read W.assignment) c := by
  rintro c hc
  rcases List.mem_append.mp hc with hc|hc
  · rcases List.mem_append.mp hc with hc|hc
    · obtain ⟨x,hx,hc⟩ := List.mem_flatMap.mp hc
      have hn : (eligible q x).Nodup := (List.nodup_finRange _).filter _
      have cnt := List.count_eq_one_of_mem hn (H.belong x hx)
      have he : ((eligible q x).map (vecBit x)).countP (val W.assignment)=1 := by
        rw [List.countP_map]
        simpa only [List.count_eq_countP,Function.comp_def,vec_eval,beq_iff_eq,
          show (fun z : Code => z==W.vec x)=(fun z => decide (W.vec x=z)) by funext z; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq,decide_eq_true_eq]; exact eq_comm] using cnt
      exact bounds_sound (by omega) (by omega) c hc
    · obtain ⟨j,_,hc⟩ := List.mem_flatMap.mp hc
      have cnt := List.count_eq_one_of_mem (List.nodup_range (n:=17)) (List.mem_range.mpr (by have := H.sizes j; omega) : W.n j∈List.range 17)
      have hh : ((List.range 17).map (nBit j)).countP (val W.assignment)=1 := by
        rw [List.countP_map]
        simpa only [List.count_eq_countP,Function.comp_def,n_eval,
          show (fun z : Nat => z==W.n j)=(fun z => decide (W.n j=z)) by funext z; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq,decide_eq_true_eq]; exact eq_comm] using cnt
      exact bounds_sound (by omega) (by omega) c hc
  · obtain ⟨x,hx,hc⟩ := List.mem_flatMap.mp hc
    split at hc
    next => contradiction
    next h =>
      obtain ⟨v,_,hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
      have hvw := of_decide_eq_true (List.mem_filter.mp hw).2
      have hs := H.sorted x hx (by omega) (by tauto)
      simp only [row_iff,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,
        val_neg,vec_eval,Bool.not_eq_true',decide_eq_false_iff_not]
      by_cases h0 : W.vec (x-1)=w
      · refine .inr fun h1 => ?_
        rw [h0,h1] at hs; omega
      · exact .inl h0

lemma capacity_sound : ∀ c∈capacityRows q,clauseTrue (Node.read W.assignment) c := by
  intro c hc
  rcases List.mem_append.mp hc with hc|hc
  · rcases List.mem_append.mp hc with hc|hc
    · obtain rfl := List.mem_singleton.mp hc
      apply upper_sound
      rw [countP_flat]
      convert H.loss using 1
      congr 1
      apply List.map_congr_left
      intro x hx
      exact weight_count W _ x charge 6 (H.belong x hx) (Nat.sub_le 6 _)
    · have he : (groups.flatMap units).countP (val W.assignment)=30-q.slots.length := by
        simpa only [countP_flat,units_count W _ (H.sizes _)] using H.population
      exact bounds_sound (by omega) (by omega) c hc
  · obtain ⟨i,_,hc⟩ := List.mem_flatMap.mp hc
    rcases List.mem_cons.mp hc with rfl|hc
    · apply upper_sound
      rw [countP_flat]
      convert H.reps i using 1
      congr 1
      apply List.map_congr_left
      intro x hx
      exact weight_count W _ x _ 2 (H.belong x hx) (by have := coord_bound (W.vec x) i; omega)
    · have he : (((picks q).flatMap fun x => weighted (eligible q x) x (coord · i) 3) ++
          (groups.filter (fun j => i∈pairAt j)).flatMap units).countP (val W.assignment)=loadEx q W i+loadNorm W i := by
        simp only [List.countP_append,countP_flat,units_count W _ (H.sizes _),loadEx,loadNorm]
        congr 2
        apply List.map_congr_left
        intro x hx
        exact weight_count W _ x _ 3 (H.belong x hx) (coord_bound _ _)
      apply bounds_sound _ _ c hc <;> rw [he]
      · exact (H.loads i).1
      · exact (H.loads i).2

lemma flow_count (x : Nat) (hx : x∈picks q) (j : Group) : (flow q x j).countP (val W.assignment)=W.link x j := by
  simp only [flow,List.countP_map,Function.comp_def,link_eval,range_count,Nat.min_eq_right (H.link_degree x hx j)]

lemma mate_count (j : Group) : (mate j).countP (val W.assignment)=W.paired (baseGroup j) := by
  simp only [mate,List.countP_map,Function.comp_def,pair_eval,range_count,Nat.min_eq_right (H.pair_limit j)]

end H127Q
