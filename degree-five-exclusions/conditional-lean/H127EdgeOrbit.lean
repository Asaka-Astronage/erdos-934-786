import H127EdgeTable
namespace H127Edge
open Finset

lemma bit_build (f : Branch→Bool) (i : Branch) : bit (buildMask f) i=f i := by
  have h (a b c d : Bool) : ∀ j : Branch,
      bit (buildMask ![a,b,c,d]) j=(![a,b,c,d] : Branch→Bool) j := by
    exact (by decide +kernel : ∀ a b c d : Bool, ∀ j : Branch,
      bit (buildMask ![a,b,c,d]) j=(![a,b,c,d] : Branch→Bool) j) a b c d
  have hh : f=![f 0,f 1,f 2,f 3] := by funext j; fin_cases j <;> rfl
  conv_lhs => rw [hh]; rw [h]
  rw [←hh]

lemma mask_ext {a b : Mask} (h : ∀ i, bit a i=bit b i) : a=b :=
  (by decide +kernel : ∀ a b : Mask, (∀ i, bit a i=bit b i) → a=b) a b h

lemma mask_code : ∀ c : Cell, decode (code c)=c := by decide +kernel
lemma code_inj : Function.Injective code := fun a b he => (mask_code a).symm.trans ((congrArg decode he).trans (mask_code b))

abbrev Motion := Bool→Equiv.Perm Branch
def keeps (reg : Bool) (g : Motion) : Prop := ∀ s i, i∈tips reg s ↔ g s i∈tips reg s
instance (reg : Bool) (g : Motion) : Decidable (keeps reg g) := by unfold keeps; infer_instance

def renMask (p : Equiv.Perm Branch) (a : Mask) := buildMask fun i => bit a (p.symm i)
def ren (g : Motion) (c : Cell) : Cell := (renMask (g false) c.1,renMask (g true) c.2)
def rev (g : Motion) : Motion := fun s => (g s).symm
lemma bit_ren (g : Motion) (c : Cell) (s i) : bit ((ren g c).get s) (g s i)=bit (c.get s) i := by
  cases s <;> simp [Cell.get,ren,renMask,bit_build]
lemma ren_rev (g : Motion) (c : Cell) : ren (rev g) (ren g c)=c := by
  apply Prod.ext <;> apply mask_ext <;> intro i <;> simp [ren,rev,renMask,bit_build]
lemma rev_keeps {reg : Bool} {g : Motion} (h : keeps reg g) : keeps reg (rev g) := by
  intro s i; simpa [rev] using (h s ((g s).symm i)).symm

def permList : List Branch → List (Equiv.Perm Branch)
  | [] => [Equiv.refl _]
  | h::t => (h::t).flatMap fun j => (permList t).map fun g => g.trans (Equiv.swap h j)
def moves (reg : Bool) : List Motion :=
  (((permList (tips reg false)).flatMap fun l => (permList (tips reg true)).map
    fun r => (fun s : Bool => if s then r else l)) : List Motion).filter (fun g => decide (keeps reg g))
lemma move_keeps {reg : Bool} {g : Motion} (hg : g∈moves reg) : keeps reg g := of_decide_eq_true (List.mem_filter.mp hg).2

def ordered (xs : List Cell) := xs.mergeSort (fun a b => code a ≤ code b)
lemma ordered_perm (xs : List Cell) : (ordered xs).Perm xs := List.mergeSort_perm .. 
def sameSet (x y : List Cell) := ordered x == ordered y
lemma sameSet_perm {x y : List Cell} (h : sameSet x y=true) : x.Perm y := by
  unfold sameSet at h
  exact (ordered_perm x).symm.trans ((beq_iff_eq.mp h) ▸ ordered_perm y)

def coreFrame (i : Fin nuclei.size) : Frame := let (reg,H) := nuclei[i]; ⟨reg,H.map decode,[]⟩
def allCores := (List.finRange nuclei.size)
def allFull := List.finRange NFrames
def moveWord (g : Motion) (w : List Cell) := ordered (w.map (ren g))
def coreWords (reg : Bool) : List (List Cell) :=
  allCores.flatMap fun i => if (coreFrame i).regular=reg then
    (moves reg).map (fun g => moveWord g (coreFrame i).edges) else []
def bodyWords (core : Frame) : List (List Cell) :=
  allFull.flatMap fun i =>
    let p := entry i
    if p.regular=core.regular && sameSet p.edges core.edges then
      ((moves core.regular).filter (fun g => sameSet (p.edges.map (ren g)) core.edges)).map
        (fun g => moveWord g p.special)
    else []

lemma core_word {reg : Bool} {w : List Cell} (hw : w∈coreWords reg) :
    ∃ i : Fin nuclei.size, ∃ g : Motion, (coreFrame i).regular=reg ∧ keeps reg g ∧ w.Perm ((coreFrame i).edges.map (ren g)) := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hw
  split at hi
  next h =>
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hi
    exact ⟨i,g,h,move_keeps hg,ordered_perm _⟩
  next => contradiction

lemma body_word {core : Frame} {w : List Cell} (hw : w∈bodyWords core) :
    ∃ i : Fin NFrames, ∃ g : Motion, (entry i).regular=core.regular ∧ keeps core.regular g ∧
      core.edges.Perm ((entry i).edges.map (ren g)) ∧ w.Perm ((entry i).special.map (ren g)) := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hw
  dsimp only at hi
  split at hi
  next h =>
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hg,hh⟩ := List.mem_filter.mp hg
    exact ⟨i,g,(beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1),move_keeps hg,(sameSet_perm hh).symm,ordered_perm _⟩
  next => contradiction
end H127Edge
