import H35FreeStats
import H35I3Transport

namespace H35FreeMap
open H35Chart H35Enum H35Recipe H35Label H35FreeGraph

def slot (raw : List Nat) (i : Nat) :=
  match raw with
  | [x,y] => if y<x ∧ i<2 then 1-i else i
  | _ => i

def satRaw (p : PermData) (s : H35Free.Shape) := s.sat.map fun t =>
  20*p.1[t/20]!+10*((t%20)/10)+p.2[t%10]!
def jointRaw (p : PermData) (s : H35Free.Shape) := s.joint.map (fun v => p.1[v]!)

def reindex (p : PermData) (s : H35Free.Shape) (t : Nat) :=
  if t<22 then 20+slot (satRaw p s) (t-20) else if t<24 then 22+slot (jointRaw p s) (t-22) else t
def fwd (p : PermData) (s : H35Free.Shape) (t : Nat) := if t<20 then H35I3Map.fwd p t else reindex p s t
def back (p : PermData) (s : H35Free.Shape) (t : Nat) := if t<20 then H35I3Map.back p t else reindex p s t

def pop (s : H35Free.Shape) (ks : List Nat) (t : Nat) :=
  if t<10 then ks[t]! else if t<20 then H35Free.ell ks[t-10]! (H35Free.positiveL s (t-10)) (H35Free.positiveR s (t-10)) else specialPop s t
def used (s : H35Free.Shape) (ks : List Nat) (v : Nat) :=
  (numbers.map (fun q => if hasDir q v then ks[q]! else pop s ks (10+q))).sum + H35Free.extra s v

def starRule (r : Rule) := decide (r.left=[24] ∧ r.right=[25])
def test (rep : H35Free.Rep) (p : PermData) :=
  let s := H35Free.transform p rep.cfg
  let f := back p rep.cfg
  let g := fwd p rep.cfg
  let recp := H35Recipe.free rep
  let ks := digits p rep.counts
  (List.range 27).all (fun t => f t<27 && g t<27 && f (g t)==t && g (f t)==t && pop s ks t==(bin recp (f t)).size) &&
  (List.finRange 5).all (fun v => let j := H35I3Map.dir p v
    16-used s ks j.val == recp.incidence[v.val]! &&
    (List.range 27).all (fun t => pop s ks t == 0 || vec s t j.val == listed recp (f t) v)) &&
  numbers.all (fun q => outerMix recp (f q) (f (10+q))) &&
  (expected s).all (fun e => outerMix recp (f e.1) (f e.2)) &&
  (s.star≥5 || outerMix recp (f 24) (f 25)) &&
  recp.rules.all (fun r => match r.count with
    | none => true
    | some n => if starRule r then s.star<5 && n==4 else
        numbers.all (fun q => H35I3Map.ruleWeight f r q (10+q)==0) &&
        H35I3Map.ruleWeight f r 24 25==0 &&
        ((expected s).map (fun e => H35I3Map.ruleWeight f r e.1 e.2)).sum==n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem tables_checked : H35Free.cert.reps.all (fun r => H35Enum.cert.perms.all (test r))=true := by decide +kernel

end H35FreeMap
