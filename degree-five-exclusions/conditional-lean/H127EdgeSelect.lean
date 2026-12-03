import H127EdgeLegal
import H127EdgePairs
open Finset SimpleGraph
open scoped BigOperators
open private H35c.mem_nbr from H35_131c
namespace H127Edge

lemma weighted_sum (xs : List Cell) (a b : Nat) (f g : Cell→Nat) :
    (xs.map (fun c => a*f c+b*g c)).sum=a*(xs.map f).sum+b*(xs.map g).sum := by
  induction xs <;> simp_all [Nat.mul_add] <;> omega

lemma marked_weight : ∀ c : Cell, c.marked=true →
    1≤extraWeight false c+extraWeight true c+(decide c.shared).toNat := by decide +kernel
lemma share_one : ∀ (c : Cell) (s : Bool), (decide c.shared).toNat ≤ shareWeight s c := by decide +kernel
lemma marked_size (xs : List Cell) (h : ∀ c∈xs, c.marked=true) :
    xs.length ≤ (xs.map (extraWeight false)).sum+(xs.map (extraWeight true)).sum+
      (xs.map (fun c => (decide c.shared).toNat)).sum := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
    have hc := marked_weight c (h c List.mem_cons_self)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons,List.map_cons,List.sum_cons]; omega
lemma sum_each_le {α : Type*} (xs : List α) (f g : α→Nat) (h : ∀ c∈xs,f c≤g c) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

lemma unren {xs ys : List Cell} {g : Motion} (hp : xs.Perm (ys.map (ren g))) :
    (xs.map (ren (rev g))).Perm ys := by
  simpa only [List.map_map,Function.comp_def,ren_rev,List.map_id'] using hp.map (ren (rev g))
end H127Edge
namespace H127
open H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {reg : Bool} {R : EdgeRoot G reg} (X : EdgeName R)

lemma EdgeName.body_len (C : EdgeCase G reg) : (graphFrame X).special.length≤6 := by
  let xs := (graphFrame X).special
  have h := marked_size xs fun c hc => (List.mem_filter.mp hc).2
  have h0 := sum_each_le xs _ _ (fun c _ => share_one c false)
  have h1 := sum_each_le xs _ _ (fun c _ => share_one c true)
  have b0 := X.bounds C false; have b1 := X.bounds C true
  change (if reg then 2*((graphCore X).length+(xs.map (extraWeight false)).sum)+(xs.map (shareWeight false)).sum≤6
    else 5*((graphCore X).length+(xs.map (extraWeight false)).sum)+4*(xs.map (shareWeight false)).sum≤8) at b0
  change (if reg then 2*((graphCore X).length+(xs.map (extraWeight true)).sum)+(xs.map (shareWeight true)).sum≤6
    else 20*((graphCore X).length+(xs.map (extraWeight true)).sum)+10*(xs.map (shareWeight true)).sum≤43) at b1
  change xs.length≤6
  cases reg <;> simp only [ite_true,Bool.false_eq_true,ite_false] at b0 b1 <;> omega

lemma EdgeName.free_unique (C : EdgeCase G reg) (hr : reg=true) (he : graphCore X=[]) :
    (graphFrame X).special.Nodup := by
  change (((bodySet R).toList.map (sideCell X)).filter Cell.marked).Nodup
  rw [List.filter_map]
  refine List.Nodup.map_on ?_ ((bodySet R).nodup_toList.filter _)
  intro x hx y hy eq
  obtain ⟨hx,hxm⟩ := List.mem_filter.mp hx
  obtain ⟨hy,_⟩ := List.mem_filter.mp hy
  have hx := mem_toList.mp hx
  have hy := mem_toList.mp hy
  by_contra hne
  have hc := card_le_one.mp (X.common_unique C hr he (R.body_live hx) hne)
  have hm (s : Bool) : maskAt X s x≠0 := by
    have hl := X.free_bits C hr he hx false; have ht := X.free_bits C hr he hx true
    change decide (2≤bits (maskAt X false x)+bits (maskAt X true x))=true at hxm
    simp only [decide_eq_true_eq] at hxm
    intro hz; have h0 := (mask_zero_bits _).mpr hz
    cases s <;> omega
  have hh (s : Bool) : ∃ v∈sideSet G R.pt s, v∈common G x y := by
    obtain ⟨i,hi⟩ := (some_bit _).mp (hm s)
    have eq' : maskAt X s x=maskAt X s y := by simpa [side_get] using congrArg (Cell.get · s) eq
    obtain ⟨hh,hx'⟩ := (maskAt_mem X s x _).mp hi
    obtain ⟨_,hy'⟩ := (maskAt_mem X s y _).mp (eq' ▸ hi)
    exact ⟨_,limb_mem X s ⟨i,hh⟩,(H35c.mem_nbr G).mpr ⟨(mem_A G).mpr hx'.symm,hy'.symm⟩⟩
  obtain ⟨a,ha,hac⟩ := hh false; obtain ⟨b,hb,hbc⟩ := hh true
  exact opposite_disjoint ha ((hc a hac b hbc).symm ▸ hb)

lemma EdgeName.body_legal (C : EdgeCase G reg) {p : Frame} (hr : p.regular=reg) (hp : p.edges.Perm (graphCore X)) :
    Legal (bodyProblem p) (graphFrame X).special := by
  constructor
  · intro c hc
    obtain ⟨hm,hmark⟩ := List.mem_filter.mp hc
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    exact List.mem_filter.mpr ⟨all_digit _,X.frag_support C hr hp (mem_toList.mp hx) hmark⟩
  · intro r hr'
    change r∈_++_ at hr'
    rcases List.mem_append.mp hr' with hh|hh
    · obtain ⟨s,_,hh⟩ := List.mem_flatMap.mp hh
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
      let f := fun c : Cell => bit (c.get s) i
      change (((graphCells X).filter Cell.marked).map (fun c => (f c).toNat)).sum≤4-p.edges.countP f
      rw [←count_to_sum,hp.countP_eq f]
      have hle := List.Sublist.countP_le (p:=f) (List.filter_sublist (p:=Cell.marked) (l:=graphCells X))
      by_cases hi : i∈tips reg s
      · have ht := X.tip_slots s ⟨i,hi⟩
        change (graphCore X).countP f+(graphCells X).countP f=4 at ht; omega
      · have hz : (graphCells X).countP f=0 := by
          apply List.countP_eq_zero.mpr
          intro c hc
          obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
          change bit ((sideCell X x).get s) i≠true
          rw [side_get]; exact fun h => hi ((maskAt_mem X s x i).mp h).choose
        omega
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp hh
      dsimp only
      rw [weighted_sum,hr,hp.length_eq]
      have hh := X.bounds C s
      let xs := (graphFrame X).special
      let E := (xs.map (extraWeight s)).sum
      let I := (xs.map (shareWeight s)).sum
      let t := (graphCore X).length
      change (if reg then 2*(t+E)+I≤6 else if s then 20*(t+E)+10*I≤43 else 5*(t+E)+4*I≤8) at hh
      change (if reg then 2 else if s then 20 else 5)*E+(if reg then 1 else if s then 10 else 4)*I≤
        (if reg then 6 else if s then 43 else 8)-(if reg then 2 else if s then 20 else 5)*t
      cases reg <;> cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hh ⊢ <;> omega
  · intro hf
    change p.free=true at hf
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hf
    exact X.free_unique C (hr ▸ h1) (List.Perm.nil_eq ((List.isEmpty_iff.mp h2) ▸ hp)).symm

structure Matches (X : EdgeName R) (p : Frame) : Prop where
  reg_eq : p.regular=reg
  core : p.edges.Perm (graphCore X)
  special : p.special.Perm (graphFrame X).special

theorem EdgeRoot.choose_frame (R : EdgeRoot G reg) (C : EdgeCase G reg)
    (hyp : ∀ i : Fin NQueries, ¬∃ σ,H35Gadgets.Satisfies (coverCNF i) σ) :
    ∃ (i : Fin NFrames) (X : EdgeName R), Matches X (entry i) := by
  obtain ⟨X⟩ := R.name
  obtain ⟨k,g,hr,hg,hc⟩ := covered_core hyp (graphFrame X) X.core_legal (X.core_len C)
  change (coreFrame k).regular=reg at hr
  let Y := X.turn (rev g) (rev_keeps hg)
  have hc' : (coreFrame k).edges.Perm (graphCore Y) := by
    rw [show graphCore Y=(graphCore X).map (ren (rev g)) from X.turn_core ..]
    exact (unren hc).symm
  obtain ⟨i,f,hr',hf,hcore,hsp⟩ := covered_body hyp k _ (Y.body_legal C hr hc') (Y.body_len C)
  let Z := Y.turn (rev f) (rev_keeps (hr ▸ hf))
  refine ⟨i,Z,hr'.trans hr,?_,?_⟩
  · rw [show graphCore Z=(graphCore Y).map (ren (rev f)) from Y.turn_core ..]
    exact (unren (hc'.symm.trans hcore)).symm
  · rw [show (graphFrame Z).special=(graphFrame Y).special.map (ren (rev f)) from Y.turn_special ..]
    exact (unren hsp).symm

end H127
#print axioms H127.EdgeRoot.choose_frame
