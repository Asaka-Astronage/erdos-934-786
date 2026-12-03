import H35Models
import H35Enum

/-! Population and mixing rules for the rooted classes. Reconstruct the
actual CNF input records from the representatives of the arithmetic search. -/
namespace H35Recipe
open H35SAT H35Enum
deriving instance DecidableEq for H35SAT.Profile

structure Bin where
  tag : Nat
  size : Nat
  parents : List (Nat × Nat)
  shared : Bool := false
  deriving Inhabited, DecidableEq
structure Rule where
  left : List Nat
  right : List Nat
  count : Option Nat
  deriving Inhabited, DecidableEq
structure Recipe where
  name : String
  bins : List Bin
  rules : List Rule
  incidence : List Nat
  free : Bool := false
  square : Bool := false
  deriving Inhabited, DecidableEq

def Recipe.boundary (s : Recipe) := if s.square then 25 else 26
def attach (start : Nat) : List Bin → List (Bin × List Nat)
  | [] => []
  | b::bs => (b,List.range' start b.size) :: attach (start+b.size) bs
def named (s : Recipe) := attach s.boundary s.bins
def labels (table : List (Bin × List Nat)) (tags : List Nat) := tags.flatMap fun k =>
  ((table.find? (fun (b,_) => b.tag==k)).map Prod.snd).getD []

def Recipe.profile (s : Recipe) : Profile :=
  let ns := named s
  {name := s.name
   required := (s.bins.flatMap (fun b => List.replicate b.size b.parents.toArray)).toArray
   groups := (ns.filterMap fun (_,xs) => if xs=[] then none else some xs.toArray).toArray
   blocks := (s.rules.map (fun r => ((labels ns r.left).toArray,(labels ns r.right).toArray,r.count))).toArray
   incidence := s.incidence.toArray
   free := s.free
   squareChildren := (ns.flatMap (fun (b,xs) => if b.shared then xs else [])).toArray}

def req (d : Nat → Bool) (rep : Nat := 5) := dirs.filterMap fun v =>
  if d v then some (v,1+(v==rep).toNat) else none

def ordinaryBins (k l : Nat → Nat) := numbers.flatMap fun j =>
  [Bin.mk j (k j) (req (hasDir j)) false, Bin.mk (10+j) (l j) (req (fun v => !hasDir j v)) false]
def ordinaryRules := numbers.map (fun j => Rule.mk [j] [10+j] none)
def crossRules (edges : List Nat) := edges.eraseDups.map fun e =>
  Rule.mk [10+e/10] [10+e%10] (some (edges.count e))

def i3 (r : H35Enum.Rep) : Recipe :=
  let d := r.cfg
  let k := fun q => r.counts[q]!
  let l := fun q => ell d q (k q)
  let extra := match d.kind with
    | 0 => []
    | 1 => [Bin.mk 20 1 (req (hasDir d.pair) d.mark) false]
    | 2 => [Bin.mk 20 1 (req (· != d.mark)) false]
    | _ => [Bin.mk 20 1 (req (fun v => !hasDir d.pair v) d.mark) false]
  let last := match d.kind with
    | 0 => []
    | 1 => [Rule.mk [20] [10+d.pair] none]
    | _ => [Rule.mk [20] [d.pair] none]
  {name := r.name, bins := ordinaryBins k l ++ extra, rules := ordinaryRules ++ crossRules d.edges ++ last,
   incidence := r.incidence}

def i3Index (r : Fin 37) : Fin 50 := ⟨r.val,by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem i3_exact : ∀ r : Fin 37, (i3 H35Enum.cert.reps[r.val]!).profile=H35SAT.profile (i3Index r) := by
  decide +kernel

/-- No loss of information in the radix-32 packing of group populations. -/
theorem word_inj {a b : List Nat} (hlen : a.length=b.length)
    (ha : ∀ x ∈ a, x<32) (hb : ∀ x ∈ b, x<32) (hw : word a=word b) : a=b := by
  induction a generalizing b with
  | nil => simpa using hlen.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hx := ha x List.mem_cons_self
      have hy := hb y List.mem_cons_self
      change x+32*word xs=y+32*word ys at hw
      have hxy := congrArg (· % 32) hw
      simp [Nat.add_mod,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at hxy
      obtain rfl := hxy
      exact congrArg (x::·) (ih (by simpa using hlen) (fun _ h => ha _ (List.mem_cons_of_mem x h))
        (fun _ h => hb _ (List.mem_cons_of_mem x h)) (by omega))

def digits (p : PermData) (ks : List Nat) := numbers.map fun j => ks[p.2.toList.idxOf j]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem i3_digit_table : H35Enum.cert.reps.all (fun r => H35Enum.cert.perms.all fun p =>
    (digits p r.counts).all (· < 32) && H35Enum.mapWord p r == word (digits p r.counts))=true := by decide +kernel

/-- The orbit covers full lists of group populations in their given direction
order. The representatives here are the very inputs used to generate DIMACS. -/
theorem i3_lists {d : Shape} (hd : d ∈ shapes) {xs : List Choice} {inc : Five}
    (hr : List.Forall₂ (fun r x => x ∈ r) (numbers.map (row d)) xs)
    (hk : (xs.map Choice.count).sum=sumK d) (hc : (totalGain xs).plus inc=capacity d)
    (hi : incOK d inc=true) :
    ∃ r : Fin 37, ∃ p ∈ H35Enum.cert.perms, permOK p=true ∧ mapShape p H35Enum.cert.reps[r.val]!.cfg=d ∧
      digits p H35Enum.cert.reps[r.val]!.counts=xs.map Choice.count ∧
      (i3 H35Enum.cert.reps[r.val]!).profile=H35SAT.profile (i3Index r) := by
  have hw := search_complete hr inc (incOK d) hi
  rw [hk,hc] at hw
  have hall := List.all_eq_true.mp coverage_checked d hd
  obtain ⟨⟨_,rid,pid⟩,_,hq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall _ hw)
  have hh := (Bool.and_eq_true_iff.mp hq).2
  simp only [matchesRep,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hh
  obtain ⟨⟨hrr,hp⟩,hd',hw'⟩ := hh
  let r : Fin 37 := ⟨rid,rep_count ▸ hrr⟩
  let p := H35Enum.cert.perms[pid]!
  have hpm : p ∈ H35Enum.cert.perms := by simp [p,getElem!_pos,hp]
  have hrm : H35Enum.cert.reps[rid]! ∈ H35Enum.cert.reps := by simp [getElem!_pos,hrr]
  have hdig := Array.all_eq_true_iff_forall_mem.mp (Array.all_eq_true_iff_forall_mem.mp i3_digit_table _ hrm) _ hpm
  obtain ⟨hsmall,hWord⟩ := Bool.and_eq_true_iff.mp hdig
  refine ⟨r,p,hpm,List.all_eq_true.mp perms_checked _ (by simpa using hpm),hd',?_,i3_exact r⟩
  apply word_inj
  · simpa [digits,numbers] using hr.length_eq
  · exact fun x hx => of_decide_eq_true (List.all_eq_true.mp hsmall x hx)
  · intro k h
    have hle := List.single_le_sum (fun x (_ : x ∈ xs.map Choice.count) => Nat.zero_le x) k h
    unfold sumK at hk
    split at hk <;> omega
  · exact (beq_iff_eq.mp hWord).symm.trans hw'

end H35Recipe
#print axioms H35Recipe.i3_lists
