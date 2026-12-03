import H35SquareEnum

namespace H35Sq
open H35Enum
set_option maxRecDepth 100000
def alphabet (b : Shape) := (vertices b).flatMap fun x => (vertices b).filterMap fun y =>
  if x<y ∧ admissible b x y=true ∧ 5<weight b x+weight b y then some (edgeCode x y) else none

def auxOK (b : Shape) (es : List Nat) :=
  (es.map (cost b)).sum==excess b &&
  [20,21,22].all (fun t => degree es t≤5-pa (description b t)) &&
  (match forced b with
    | none => true
    | some f => degree es f==5-pa (description b f) &&
      es.countP (fun e => (e/24==f && special (e%24)) || (e%24==f && special (e/24))) ≤ 1)

def lefts (b : Shape) (q : Nat) := [20,21,22].filter (fun t => pa (description b t)==1 && mask (description b t)==mask2 q)
def rights (b : Shape) (q : Nat) := [20,21,22].filter (fun t => pa (description b t)==2 && mask (description b t)==31-mask2 q)
def zeroOK (b : Shape) (x y : Nat) := numbers.any (fun q =>
  (q::lefts b q).contains x && ((10+q)::rights b q).contains y ||
  (q::lefts b q).contains y && ((10+q)::rights b q).contains x)

def baseLaws (b : Shape) :=
  decide ((alphabet b).Pairwise (·<·)) &&
  (vertices b).all (fun x => (vertices b).all fun y =>
    let d := description b x
    let e := description b y
    let full := ((dirs.all fun v => has (mask d) v || has (mask e) v) && !(special x && special y))
    (!full || admissible b x y) &&
    (!full || 5<weight b x+weight b y || zeroOK b x y) &&
    (!zeroOK b x y || (weight b x+weight b y==5 && forced b != some x && forced b != some y))) &&
  (forced b).all (fun f => 20≤f && (vertices b).contains f)
end H35Sq
