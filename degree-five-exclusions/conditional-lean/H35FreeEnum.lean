import H35Enum

/-! Square-free case. The root directions can first be named so that the
centre of the star is 0, or the first satellite misses 0 and meets the
chosen standard pair or triple. The two adjacent satellites miss 0 and 1. -/
set_option maxRecDepth 100000
namespace H35Free
open H35Enum Lean

structure Shape where
  j : Nat
  star : Nat -- 5 denotes absence
  iso : Nat
  sat : List Nat -- 20*(missing direction) + 10*(side number) + group
  joint : List Nat
  rr : List Nat
  deriving FromJson, ToExpr, DecidableEq, Inhabited, Repr

structure Rep where
  name : String
  cfg : Shape
  counts : List Nat
  incidence : List Nat
  deriving FromJson, ToExpr, Inhabited

structure Cert where
  reps : Array Rep
  buckets : Array (Nat × Bucket)
  deriving FromJson, ToExpr, Inhabited

elab "freeCert%" : term => do
  let data : Except String Cert := (Json.parse (include_str "free-cert.json")).bind fromJson?
  match data with
  | .ok c => return toExpr c
  | .error msg => throwError "{msg}"
def cert : Cert := freeCert%
theorem rep_count : cert.reps.size=8 := rfl

def multisets : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, xs => xs.zipIdx.flatMap fun (x,i) => (multisets k (xs.drop i)).map (x::·)

def sourceSats := (List.range 100).filter fun e =>
  hasDir (e%10) (e/20) == (e%20 < 10)

def choices (p : Nat) (star : Nat) : List (List Nat × List Nat) :=
  match p with
  | 0 => [([],[])]
  | 1 => ((if star<5 then sourceSats else [0,14]).map fun t => ([t],[]))
  | 2 => ([0,14].flatMap fun t => sourceSats.map fun s => (sortNums [t,s],[])) ++ [([],[0,1])]
  | _ => []

def baseShapes (j : Nat) :=
  let hist : List (Nat×Nat×Nat) := if j=2 then [(0,0,1),(0,1,0),(0,2,0)]
    else [(0,2,1),(0,0,2),(1,4,0),(1,5,0)]
  hist.flatMap fun (r,x,y) => (choices (x-4*r) (if r=1 then 0 else 5)).filterMap fun (sat,joint) =>
    let budget := 18-5*j-2*(r+x)-6*y
    let paid := (sat.map (fun t => 1+(t%20)/10)).sum + (if joint=[] then 0 else 3)
    if paid ≤ budget then some (Shape.mk j (if r=1 then 0 else 5) y sat joint [], budget-paid) else none

def shapes (j : Nat) := (baseShapes j).flatMap fun (s,k) =>
  (multisets k edgeTypes).map fun es => {s with rr := es}

def overlap (s : Shape) (v : Nat) :=
  s.rr.countP (fun e => !(hasDir (e/10) v || hasDir (e%10) v)) +
  s.sat.countP (fun t => t/20 != v && (hasDir (t%10) v == (t%20 < 10))) +
  (!s.joint.isEmpty && !s.joint.contains v).toNat

def sumK (s : Shape) := 4+2*s.j + 2*(decide (s.star<5)).toNat + s.sat.length+s.joint.length+2*s.iso

def extra (s : Shape) (v : Nat) :=
  s.iso + (if s.star<5 then (if s.star=v then 1 else 4) else 0) +
  s.sat.countP (fun t => t/20 != v) + s.joint.countP (· != v)

def cap (s : Shape) := Five.tab fun v => 16-extra s v
def positiveL (s : Shape) (q : Nat) := s.sat.countP (fun t => t%10==q && t%20<10)
def positiveR (s : Shape) (q : Nat) := s.sat.countP (fun t => t%10==q && 10≤t%20) +
  s.rr.countP (fun e => e/10==q || e%10==q)

def ell (k o r : Nat) := (3*k+r-o)/2
def accepts (k o r : Nat) :=
  let l := ell k o r
  let z := 3*k-o
  2*l+o == 3*k+r && (k != 0 || o == 0) && (o ≥ k || l ≥ 3) &&
    z ≤ l+k*(k-1)/2 && z ≤ k*l

/-- Stored rows only depend on the two exceptional endpoint counts, and on the
pair's direction mask. An individual group always has at most 16 left vertices. -/
def row (q o r : Nat) : List Choice := (List.range 17).filterMap fun k =>
  if accepts k o r then some ⟨k,Five.tab (fun v => if hasDir q v then k else ell k o r)⟩ else none

def choiceTable := Array.ofFn fun q : Fin 10 => Array.ofFn fun o : Fin 3 =>
  Array.ofFn fun r : Fin 10 => row q.val o.val r.val

def cachedRow (q o r : Nat) : List Choice := ((choiceTable[q]!)[o]!)[r]!
theorem cached_at {q o r : Nat} (hq : q<10) (ho : o<3) (hr : r<10) :
    cachedRow q o r = row q o r := by simp [cachedRow,choiceTable,getElem!_pos,hq,ho,hr]

def rows (s : Shape) := numbers.map fun q => cachedRow q (positiveL s q) (positiveR s q)
def incOK (s : Shape) (d : Five) := d.v0+d.v1+d.v2+d.v3+d.v4 == 2*s.j &&
  dirs.all (fun v => d.val v + overlap s v ≤ s.j)

def packed (base : Nat) (xs : List Nat) := xs.foldr (fun x n => x+1+base*n) 0
def code (s : Shape) :=
  let a := ((s.j*6+s.star)*3+s.iso)*101^2+packed 101 s.sat
  let b := a*6^2+packed 6 s.joint
  b*101^6+packed 101 s.rr

def transform (p : PermData) (s : Shape) : Shape :=
  {s with star := if s.star<5 then p.1[s.star]! else 5
          sat := sortNums (s.sat.map fun t => 20*p.1[t/20]! + 10*((t%20)/10) + p.2[t%10]!)
          joint := sortNums (s.joint.map (fun v => p.1[v]!))
          rr := sortNums (s.rr.map fun e => let i := p.2[e/10]!; let j := p.2[e%10]!;
            10*min i j+max i j)}

def mapWord (p : PermData) (r : Rep) := (numbers.map (fun q => r.counts[q]! * 32^p.2[q]!)).sum

def matchRep (s : Shape) (w : Nat) (q : Witness) :=
  q.1<cert.reps.size && q.2<H35Enum.cert.perms.size &&
  let r := cert.reps[q.1]!
  let p := H35Enum.cert.perms[q.2]!
  decide (transform p r.cfg=s) && mapWord p r == w

def check (s : Shape) : Bool :=
  if dirs.any (fun v => s.j < overlap s v) then true else
  let answers := search (incOK s) (rows s) (sumK s) (cap s)
  answers.all fun w =>
    let b := ((cert.buckets.toList.find? (fun e => e.1 == code s)).map Prod.snd).getD #[]
    b.toList.any (fun (key,q) => key==w && matchRep s w q)

set_option maxHeartbeats 1000000000 in
theorem checked_one : (shapes 1).all check = true := by decide +kernel

set_option maxHeartbeats 1000000000 in
theorem checked_two : (shapes 2).all check = true := by decide +kernel

theorem free_coverage {j : Nat} (hj : j=1 ∨ j=2) {s : Shape} (hs : s ∈ shapes j) {xs : List Choice} {d : Five}
    (hrows : List.Forall₂ (fun r x => x ∈ r) (rows s) xs)
    (hK : (xs.map Choice.count).sum = sumK s) (hD : (totalGain xs).plus d = cap s)
    (hI : incOK s d = true) : ∃ r : Fin 8, ∃ p ∈ H35Enum.cert.perms, permOK p=true ∧
      transform p cert.reps[r.val]!.cfg=s ∧ mapWord p cert.reps[r.val]! = (word (xs.map Choice.count)) := by
  have hn : (dirs.any (fun v => s.j < overlap s v))=false := by
    apply Bool.eq_false_iff.mpr
    rintro hh
    obtain ⟨v,hv,ht⟩ := List.any_eq_true.mp hh
    have hb := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hI).2 v hv
    simp only [decide_eq_true_eq] at ht hb
    omega
  have hchecked : (shapes j).all check=true := hj.elim (fun h => h ▸ checked_one) (fun h => h ▸ checked_two)
  have hall := List.all_eq_true.mp hchecked s hs
  simp only [check,hn,Bool.false_eq_true,ite_false] at hall
  have hw := search_complete hrows d (incOK s) hI
  rw [hK,hD] at hw
  obtain ⟨⟨_,rid,pid⟩,_,hq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall _ hw)
  have h := (Bool.and_eq_true_iff.mp hq).2
  simp only [matchRep,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨hr,hp⟩,he,hw'⟩ := h
  have hmem : H35Enum.cert.perms[pid]! ∈ H35Enum.cert.perms.toList := by simp [getElem!_pos,hp]
  exact ⟨⟨rid,rep_count ▸ hr⟩,_,by simpa using hmem,List.all_eq_true.mp perms_checked _ hmem,he,hw'⟩

end H35Free
#print axioms H35Free.free_coverage
