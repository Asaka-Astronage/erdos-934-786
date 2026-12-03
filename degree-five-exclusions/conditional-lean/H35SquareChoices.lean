import H35SquarePred
namespace H35Sq
open H35Enum
def rr (s : Shape) :=
  let left := (vertices s).filter (fun v => forced s != some v && weight s v==3)
  left.flatMap fun x => left.filterMap fun y => if x<y && admissible s x y then some (edgeCode x y) else none
def nearTags (s : Shape) (f : Nat) := (vertices s).filter (fun y => admissible s f y && 5<weight s f+weight s y)
def touch (f e : Nat) := e/24==f || e%24==f
def mate (f e : Nat) := if e/24=f then e%24 else e/24
def took (s : Shape) (e : Nat) := (forced s).any (fun f => touch f e)
def linkList (s : Shape) : List (List Nat) := match forced s with
  | none => [[]]
  | some f => ((multi (5-pa (description s f)) (nearTags s f)).filter
     (fun (a : List Nat) => a.countP special≤1)).map (fun (a : List Nat) => a.map (edgeCode f))
def linkSpecial (f e : Nat) := (e/24==f && special (e%24)) || (e%24==f && special (e/24))
def entry (b : Shape) (e : Nat) := if took b e then
  match forced b with
  | none => false
  | some f => (nearTags b f).contains (mate f e) && edgeCode f (mate f e)==e
  else (rr b).contains e && cost b e==1
def choiceFacts (b : Shape) := decide ((rr b).Pairwise (·<·)) && (alphabet b).all (entry b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem choices_checked : bases.all choiceFacts=true := by decide +kernel
end H35Sq
