import H35Recipes
import H35FreeEnum
import H35SquareEnum

namespace H35Recipe
open H35SAT H35Enum

def free (r : H35Free.Rep) : Recipe :=
  let s := r.cfg
  let k := fun i => r.counts[i]!
  let l := fun i => H35Free.ell (k i) (H35Free.positiveL s i) (H35Free.positiveR s i)
  let sat := s.sat.zipIdx.map (fun (t,i) => Bin.mk (20+i) 1 (req (· != t/20)) false)
  let adj4 := s.joint.zipIdx.map (fun (v,i) => Bin.mk (22+i) 1 (req (· != v)) false)
  let star := if s.star=5 then [] else
    [Bin.mk 24 1 (req (· == s.star)) false,Bin.mk 25 4 (req (· != s.star)) false]
  let ends := s.sat.zipIdx.map (fun (t,i) => Rule.mk [20+i] [t%20] none)
  let joins := if s.joint=[] then [] else [Rule.mk [22] [23] (some 1)]
  let stars := if s.star=5 then [] else [Rule.mk [24] [25] (some 4)]
  {name := r.name, bins := ordinaryBins k l ++ sat ++ adj4 ++ star ++ [Bin.mk 26 s.iso (req fun _ => true) false],
   rules := ordinaryRules ++ crossRules s.rr ++ ends ++ joins ++ stars, incidence := r.incidence, free := true}

def fromSquare (i : Nat) (d : Nat) (shared : Bool) : Bin :=
  ⟨i,1,req (fun v => (!shared || 2≤v) && H35Sq.has (H35Sq.mask d) v) (H35Sq.repDir d),shared⟩

def square (r : H35Sq.Rep) : Recipe :=
  let s := r.cfg
  let k := fun i => r.counts[i]!
  let l := fun i => H35Sq.numberRight (H35Sq.group s i) (k i)
  let spec := s.sp.zipIdx.map (fun (d,i) => fromSquare (20+i) d true)
  let ab := if s.ab=0 then [] else [fromSquare 23 s.ab false]
  let base := numbers.map fun q =>
    let left := [20,21,22].filter (fun i => let d := H35Sq.description s i
      H35Sq.pa d == 1 && H35Sq.mask d == H35Sq.mask2 q)
    let right := [20,21,22].filter (fun i => let d := H35Sq.description s i
      H35Sq.pa d == 2 && H35Sq.mask d == 31-H35Sq.mask2 q)
    Rule.mk (q::left) ((10+q)::right) none
  let pos := s.es.eraseDups.map (fun e => Rule.mk [e/24] [e%24] (some (s.es.count e)))
  {name := r.name,bins := ordinaryBins k l ++ spec ++ ab,rules := base ++ pos,incidence := r.incidence,square := true}

def freeIndex (r : Fin 8) : Fin 50 := ⟨37+r.val,by omega⟩
def squareIndex (r : Fin 5) : Fin 50 := ⟨45+r.val,by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem free_exact : ∀ r : Fin 8, (free H35Free.cert.reps[r.val]!).profile=H35SAT.profile (freeIndex r) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem square_exact : ∀ r : Fin 5, (square H35Sq.cert.reps[r.val]!).profile=H35SAT.profile (squareIndex r) := by
  decide +kernel

end H35Recipe
#print axioms H35Recipe.free_exact
#print axioms H35Recipe.square_exact
