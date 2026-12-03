import H127Population

namespace H127Twin
open H127

def neutral : Color → Color
  | .rest a b _ => .rest a b false
  | c => c

def slotOf : Color → Option Cell
  | .rest a b true => some (a,b)
  | _ => none

def pick (xs : List Cell) : Extra :=
  match xs.find? (fun p => p.1.isSome && p.2.isSome) with
  | some (some a, some b) => .shared a b
  | _ => .two (xs.findSome? Prod.fst) (xs.findSome? Prod.snd)

private lemma neutral_stat (as : List Color) (q : Color→Bool) (hq : ∀ a b, q (.rest a b true)=q (.rest a b false))
    (ts : List Cell) : (recolor ts as).countP q=as.countP q := by
  induction as generalizing ts with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | root s | spoke s i => simp [recolor,List.countP_cons,ih]
    | rest a b l => by_cases hm : (a,b)∈ts <;> cases l <;> simp [recolor,hm,List.countP_cons,ih,hq]

lemma recolor_stats (hs : stats (make k r 0) k r) (h : Extra) : stats (makeB k r h) k r := by
  obtain ⟨hn,hroot,hsp,hsh,hst⟩ := hs
  have len := neutral_stat (make k r 0).colors.toList (fun _ => true) (fun _ _ => rfl) h.targets
  refine ⟨by simpa [makeB] using (by simpa using len.trans (by simpa using hn) :
    (recolor h.targets (make k r 0).colors.toList).countP (fun _ => true)=52),?_,?_,?_,?_⟩
  · intro s; exact (neutral_stat _ _ (fun _ _ => rfl) _).trans (hroot s)
  · intro s i; exact (neutral_stat _ _ (fun _ _ => rfl) _).trans (hsp s i)
  · intro i j; exact (neutral_stat _ _ (fun _ _ => rfl) _).trans (hsh i j)
  · intro s i; exact (neutral_stat _ _ (fun _ _ => rfl) _).trans (hst s i)

lemma low_placed (cs : List Color) (hzero : ∀ a b, Color.rest a b true ∉ cs)
    (ts : List Cell) (a b : Option Arm) :
    (recolor ts cs).count (.rest a b true)=min (ts.count (a,b)) (cs.count (.rest a b false)) := by
  induction cs generalizing ts with
  | nil => simp [recolor]
  | cons c cs ih =>
    have hz (a b) : Color.rest a b true ∉ cs := fun h => hzero a b (List.mem_cons_of_mem _ h)
    cases c with
    | root s | spoke s i => simp [recolor,List.count_cons,ih hz]
    | rest x y l =>
      cases l with
      | true => exact (hzero x y List.mem_cons_self).elim
      | false =>
        by_cases he : (x,y)=(a,b)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          by_cases hm : (x,y)∈ts
          · have hp : 0<ts.count (x,y) := List.count_pos_iff.mpr hm
            simp [recolor,hm,List.count_cons,ih hz,List.count_erase]; omega
          · simp [recolor,hm,List.count_cons,ih hz,List.count_eq_zero.mpr hm]
        · have hf : (Color.rest x y false == Color.rest a b false)=false := by simpa using he
          have ht : (Color.rest x y true == Color.rest a b true)=false := by simpa using he
          by_cases hm : (x,y)∈ts <;> simp [recolor,hm,List.count_cons,hf,ht,ih hz,List.count_erase,he,Ne.symm he]

lemma extra_mem (h : Extra) : h∈extras := by
  cases h with
  | two a b => cases a <;> cases b <;> simp [extras]
  | shared i j => simp [extras]

set_option maxHeartbeats 3500000 in
lemma pick_ok (xs : List Cell) (hl : xs.length=4)
    (ha : xs.countP (fun p => p.1.isSome)≤1) (hb : xs.countP (fun p => p.2.isSome)≤1) :
    ∀ t, (pick xs).targets.count t=xs.count t := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩,rfl⟩ := List.length_eq_four.mp hl
  intro t
  cases a <;> cases c <;> cases e <;> cases g <;>
    simp [List.countP_cons] at ha <;>
    cases b <;> cases d <;> cases f <;> cases h <;>
    simp [List.countP_cons] at hb <;>
    simp [pick,Extra.targets,List.find?,List.findSome?,List.count_cons, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

end H127Twin
