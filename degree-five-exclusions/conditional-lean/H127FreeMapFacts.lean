import H127FreeMapEncoding
import H127SigModel
import H127PeakRoot
open Finset SimpleGraph
open private H35c.adj_active from H35_131c
namespace H127FreeMap
open H127 H127Edge H127Number H127Flex H127Signature H127SAT H127Circuit H35Gadgets
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
lemma injection_mem {xs ts : List Branch} (nd : xs.Nodup) (incl : xs⊆ts) :
    xs∈injections xs.length ts := by
  induction xs generalizing ts with
  | nil => simp [injections]
  | cons x xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    exact List.mem_flatMap.mpr ⟨x,incl (by simp),List.mem_map.mpr ⟨xs,ih nd (fun z hz =>
      (List.mem_erase_of_ne (show z≠x from fun e => no (e ▸ hz))).mpr (incl (by simp [hz]))),rfl⟩⟩

lemma accept_true (g : Nat→Bool) (bs : List Wire) (ws : List (List Bool))
    (h : bs.map (val g)∈ws) : val g (accepts bs ws)=true := by
  induction bs generalizing ws with
  | nil => simpa [accepts,List.isEmpty_iff] using List.ne_nil_of_mem h
  | cons b bs ih =>
    have ne : ws.isEmpty=false := by simpa [List.isEmpty_iff] using List.ne_nil_of_mem h
    have ht : bs.map (val g)∈tails (val g b) ws := List.mem_filterMap.mpr ⟨_,h,by simp⟩
    cases b with
    | fixed t => simpa [accepts,ne] using ih _ ht
    | var n s =>
      cases hb : val g (.var n s) <;> simp [accepts,ne,hb,ih _ (hb ▸ ht)]

def both (G : SimpleGraph V) [DecidableRel G.Adj] (u v l r : V) :=
  ∃ z∈live G, marked (G:=G) u v z ∧ G.Adj l z ∧ G.Adj r z
lemma link_iff {R : EdgeRoot G true} {q : Frame} (X : EdgeName R) (M : Matches X q)
    (i : {a // a∈tips true false}) (j : {a // a∈tips true true}) :
    links q i j=true ↔ both G (R.pt false) (R.pt true) (limb X false i) (limb X true j) := by
  simp only [links,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨c,hc,hl,hr⟩
    have h := M.special.mem_iff.mp hc
    change c∈((bodySet R).toList.map (sideCell X)).filter Cell.marked at h
    obtain ⟨hz,hm⟩ := List.mem_filter.mp h
    obtain ⟨z,hmemb,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hv,hcorner⟩ := mem_filter.mp (mem_toList.mp hmemb)
    exact ⟨z,hv,is_marked.mp ⟨hcorner,hm⟩,of_decide_eq_true ((bit_limb (X:=X) false i z) ▸ hl),
      of_decide_eq_true ((bit_limb (X:=X) true j z) ▸ hr)⟩
  · rintro ⟨z,hz,hm,hl,hr⟩
    obtain ⟨hc,hm⟩ := (is_marked (X:=X)).mpr hm
    refine ⟨sideCell X z,M.special.mem_iff.mpr ?_,?_,?_⟩
    · exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨z,mem_toList.mpr (mem_filter.mpr ⟨hz,hc⟩),rfl⟩,hm⟩
    · exact (bit_limb (X:=X) false i z).trans (decide_eq_true hl)
    · exact (bit_limb (X:=X) true j z).trans (decide_eq_true hr)

lemma share_iff {p : Frame} (e : Ix p ≃ ↥(live G)) (P : Fits p (matrix G e)) (u v l r : Ix p) :
    val (assignment (matrix G e)) (share p u v l r)=true ↔ both G (vertex G e u) (vertex G e v) (vertex G e l) (vertex G e r) := by
  simp only [share,val_any,List.any_map,Function.comp_def,List.any_eq_true,val_conj,Bool.and_eq_true,
    mark_value e P,eval_edge P,matrix_true]
  constructor
  · rintro ⟨z,_,hm,ha,hb⟩
    exact ⟨_,v_mem G e z,hm,ha,hb⟩
  · rintro ⟨z,hz,hm,ha,hb⟩
    obtain ⟨z,rfl⟩ := names G e hz
    exact ⟨z,List.mem_finRange _,hm,ha,hb⟩
end H127FreeMap
