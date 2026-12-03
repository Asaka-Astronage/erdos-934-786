import H35Enum

/-! Square-root enumeration. Descriptors encode the parent count, subset of
directions and, when present, the repeated direction. Labels 0--9 and 10--19
are the ordinary groups, 20--22 are the three individual children of the
double parent, and 23 is the exceptional ordinary vertex. -/
set_option maxRecDepth 100000
namespace H35Sq
open H35Enum Lean

structure Shape where
  sp : List Nat
  ab : Nat
  es : List Nat
  deriving DecidableEq, Inhabited, FromJson, ToExpr, Repr
structure Rep where
  name : String
  cfg : Shape
  counts : List Nat
  incidence : List Nat
  deriving Inhabited, FromJson, ToExpr
abbrev Rename := Nat × Nat
structure Cert where
  reps : Array Rep
  orders : Array (List Nat)
  kept : Array Nat
  hints : Array (Nat × Rename)
  buckets : Array (Nat × List (Nat × (Nat × Rename)))
  deriving Inhabited, FromJson, ToExpr
elab "squareCert%" : term => do
  let data : Except String Cert := (Json.parse (include_str "square-cert.json")).bind fromJson?
  match data with
  | .error msg => throwError "{msg}"
  | .ok c => return toExpr c
def cert : Cert := squareCert%
theorem rep_count : cert.reps.size = 5 := rfl

def has (m v : Nat) := m.testBit v
def mask2 (q : Nat) := let (x,y) := pairs[q]!; 2^x+2^y
def dsc (a m r : Nat) := 192*a+6*m+r
def pa (d : Nat) := d/192
def mask (d : Nat) := (d%192)/6
def repDir (d : Nat) := d%6
def ordinary (v : Nat) := if v<10 then dsc 2 (mask2 v) 5 else dsc 3 (31-mask2 (v-10)) 5
def description (s : Shape) (v : Nat) :=
  if v<20 then ordinary v else if v=23 then s.ab else s.sp[v-20]!
def special (v : Nat) := decide (20≤v ∧ v<23)
def weight (s : Shape) (v : Nat) := pa (description s v) + (special v).toNat

def specials : List Nat :=
  [dsc 1 3 5] ++ ([2,3,4].map fun v => dsc 2 (3+2^v) 5) ++
  ([12,20,24].map fun m => dsc 3 (3+m) 5) ++ ([2,3,4].map fun v => dsc 3 (3+2^v) v)

def abnormal3 := numbers.flatMap fun q => [2,3,4].filterMap fun v =>
  if hasDir q v then some (dsc 3 (mask2 q) v) else none
def abnormal4 := (dirs.map fun v => dsc 4 (31-2^v) 5) ++
  (numbers.flatMap fun q => [2,3,4].filterMap fun v =>
    if !(hasDir q v) then some (dsc 4 (31-mask2 q) v) else none)

def multi : Nat → List Nat → List (List Nat)
  | 0,_ => [[]]
  | n+1,xs => xs.zipIdx.flatMap (fun (x,i) => (multi n (xs.drop i)).map (x::·))

def twos (s : Shape) := s.sp.countP (fun d => pa d==2)
def threes (s : Shape) := s.sp.countP (fun d => pa d==3)

def bases : List Shape := (multi 3 (sortNums specials)).flatMap fun sp =>
  let s := Shape.mk sp 0 []
  if threes s > 1 || 2*threes s > twos s then [] else
    s :: (if threes s=0 ∧ twos s≥2 then abnormal3.map (fun ab => {s with ab}) else []) ++
         (if threes s=0 ∧ twos s=3 then abnormal4.map (fun ab => {s with ab}) else [])

def baseCode (s : Shape) := s.sp.foldr (fun x n => x+1024*n) 0 + 1024^3*s.ab
def fullCode (s : Shape) := 1024^3*baseCode s + s.es.foldr (fun x n => x+1+1024*n) 0
def renameD (p : PermData) (d : Nat) :=
  if d=0 then 0 else dsc (pa d)
    ((dirs.filter (fun i => has (mask d) i)).map (fun v => 2^p.1[v]!)).sum
    (if repDir d < 5 then p.1[repDir d]! else 5)
def renameV (p : PermData) (o : List Nat) (x : Nat) :=
  if x<10 then p.2[x]! else if x<20 then 10+p.2[x-10]! else if x<23 then 20+o.idxOf (x-20) else 23
def edgeCode (x y : Nat) := 24*min x y+max x y
def mapped (p : PermData) (o : List Nat) (s : Shape) : Shape :=
  ⟨o.map (fun i => renameD p s.sp[i]!),renameD p s.ab,
    sortNums (s.es.map fun e => edgeCode (renameV p o (e/24)) (renameV p o (e%24)))⟩

def validRename (w : Rename) :=
  w.1<H35Enum.cert.perms.size && w.2<cert.orders.size &&
  (H35Enum.cert.perms[w.1]!.1[0]! < 2 && H35Enum.cert.perms[w.1]!.1[1]! < 2) &&
  sortNums cert.orders[w.2]! == [0,1,2]

def normalized (s : Shape) := cert.kept.contains (baseCode s)
def normalizeCheck (s : Shape) :=
  match cert.hints.toList.find? (fun v => v.1==baseCode s) with
  | none => false
  | some (_,w) =>
    let t := mapped H35Enum.cert.perms[w.1]! cert.orders[w.2]! s
    validRename w && decide (t ∈ bases) && normalized t

set_option maxHeartbeats 1000000000 in
theorem normalized_checked : bases.all normalizeCheck=true := by decide +kernel

theorem normalize_exists {s : Shape} (h : s ∈ bases) :
    ∃ w : Rename, validRename w=true ∧ let t := mapped H35Enum.cert.perms[w.1]! cert.orders[w.2]! s
      t ∈ bases ∧ normalized t=true := by
  have hh := List.all_eq_true.mp normalized_checked _ h
  unfold normalizeCheck at hh
  split at hh
  · contradiction
  · next _ w _ =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
      exact ⟨w,hh.1.1,hh.1.2,hh.2⟩

def vertices (s : Shape) := List.range (if s.ab=0 then 23 else 24)
def forced (s : Shape) := if s.ab != 0 then some 23 else [20,21,22].find? (fun v => pa (description s v)==3)
def admissible (s : Shape) (x y : Nat) :=
  x != y && !(special x && special y) && (mask (description s x) ||| mask (description s y)) == 31
def excess (s : Shape) := if pa s.ab=4 then 1 else twos s
def cost (s : Shape) (e : Nat) := weight s (e/24) + weight s (e%24)-5
def degree (es : List Nat) (v : Nat) := es.countP (fun e => e/24==v || e%24==v)
def overlap (s : Shape) (v : Nat) := s.es.countP fun e =>
  has (mask (description s (e/24))) v && has (mask (description s (e%24))) v

def positive (s : Shape) : List Shape :=
  let vs := vertices s
  let f := forced s
  let left := vs.filter (fun v => f != some v && weight s v == 3)
  let rr := left.flatMap fun x => left.filterMap fun y => if x<y && admissible s x y then some (edgeCode x y) else none
  let links : List (List Nat) := match f with
    | none => [[]]
    | some x =>
      let ys := vs.filter fun y => admissible s x y && 5 < weight s x+weight s y
      ((multi (5-pa (description s x)) ys).filter (fun (a : List Nat) => a.countP special ≤ 1)).map
        (fun (a : List Nat) => a.map (edgeCode x))
  links.flatMap fun es =>
    let used := (es.map (cost s)).sum
    if used > excess s then [] else (multi (excess s-used) rr).filterMap fun extra =>
      let all := sortNums (es++extra)
      if [20,21,22].all (fun v => degree all v ≤ 5-pa (description s v)) then some {s with es := all} else none

def capI (s : Shape) (v : Nat) :=
  if v<2 || (s.ab :: s.sp).any (fun d => d != 0 && repDir d==v) then 1 else 2
def extras (s : Shape) (v : Nat) := ((s.ab :: s.sp).map (fun d =>
  if d=0 then 0 else (has (mask d) v).toNat + (repDir d==v).toNat)).sum
def cap (s : Shape) := Five.tab fun v => (if v<2 then 15 else 16)-extras s v
def sumK (s : Shape) := 11+(threes s != 0 || pa s.ab==4).toNat-s.sp.countP (fun d => pa d==1)
def incOK (s : Shape) (i : Five) := i.v0+i.v1+i.v2+i.v3+i.v4==2 &&
  dirs.all (fun v => i.val v ≤ 1 && i.val v+overlap s v ≤ capI s v)

structure Group where
  nl : Nat
  nr : Nat
  leftStub : Nat
  rightStub : Nat
  leftPos : Nat
  rightPos : Nat
  deriving Inhabited, DecidableEq

def group (s : Shape) (q : Nat) : Group :=
  let spec := [20,21,22]
  let L := spec.filter (fun v => let d := description s v; pa d==1 && mask d==mask2 q)
  let R := spec.filter (fun v => let d := description s v; pa d==2 && mask d==31-mask2 q)
  let stub := fun v => 5-pa (description s v)-degree s.es v
  ⟨L.length,R.length,(L.map stub).sum,(R.map stub).sum,degree s.es q,degree s.es (10+q)⟩

def numberRight (g : Group) (k : Nat) :=
  (3*k+g.leftStub+g.rightPos-g.leftPos-g.rightStub)/2
def fits (g : Group) (k : Nat) :=
  let l := numberRight g k
  let z := 3*k+g.leftStub-g.leftPos
  let m := k+g.nl
  let n := l+g.nr
  g.leftPos ≤ 3*k && g.rightPos ≤ 2*l &&
  2*l+g.rightStub+g.leftPos == 3*k+g.leftStub+g.rightPos && z ≤ m*n &&
  g.leftStub ≤ n && g.rightStub ≤ m && z ≤ n+m*(m-1)/2+m/2 && z ≤ m+n*(n-1)/2+n/2

def row (q : Nat) (g : Group) : List Choice := (List.range 13).filterMap fun k =>
  if fits g k then some ⟨k,Five.tab (fun v => if hasDir q v then k else numberRight g k)⟩ else none
def plain : Group := ⟨0,0,0,0,0,0⟩
def plainRows := Array.ofFn fun q : Fin 10 => row q.val plain
def rows (s : Shape) := numbers.map fun q =>
  let g := group s q
  if g=plain then plainRows[q]! else row q g

def matchRep (s : Shape) (w : Nat) (rid : Nat) (p : Rename) :=
  rid<cert.reps.size && validRename p &&
  let r := cert.reps[rid]!
  let dir := H35Enum.cert.perms[p.1]!
  decide (mapped dir cert.orders[p.2]! r.cfg = s) &&
    (numbers.map (fun q => r.counts[q]! * 32^dir.2[q]!)).sum == w

def check (s : Shape) :=
  if dirs.any (fun v => capI s v < overlap s v) then true else
    let ws := search (incOK s) (rows s) (sumK s) (cap s)
    ws.all fun w =>
      let b := ((cert.buckets.toList.find? (fun e => e.1==fullCode s)).map Prod.snd).getD []
      b.any fun (key,r,p) => key==w && matchRep s w r p

def checkBase (b : Shape) := !(normalized b) || (positive b).all check

set_option maxHeartbeats 1000000000 in
theorem checked : bases.all checkBase=true := by decide +kernel

theorem square_coverage {b s : Shape} (hb : b ∈ bases) (hn : normalized b=true) (hs : s ∈ positive b)
    {xs : List Choice} {d : Five} (hrows : List.Forall₂ (fun r x => x ∈ r) (rows s) xs)
    (hK : (xs.map Choice.count).sum=sumK s) (hD : (totalGain xs).plus d=cap s)
    (hI : incOK s d=true) : ∃ r : Fin 5, ∃ p : Rename, validRename p=true ∧
      let dir := H35Enum.cert.perms[p.1]!
      mapped dir cert.orders[p.2]! cert.reps[r.val]!.cfg=s ∧
      (numbers.map (fun q => cert.reps[r.val]!.counts[q]! * 32^dir.2[q]!)).sum = word (xs.map Choice.count) := by
  have hh := List.all_eq_true.mp checked b hb
  simp only [checkBase,hn,Bool.not_true,Bool.false_or] at hh
  have hc := List.all_eq_true.mp hh s hs
  have hno : dirs.any (fun v => capI s v < overlap s v)=false := by
    apply Bool.eq_false_iff.mpr
    intro h'
    obtain ⟨v,hv,hle⟩ := List.any_eq_true.mp h'
    have hm := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hI).2 v hv)).2
    simp only [decide_eq_true_eq] at hm hle
    omega
  simp only [check,hno,Bool.false_eq_true,ite_false] at hc
  have hw := search_complete hrows d (incOK s) hI
  rw [hK,hD] at hw
  obtain ⟨⟨_,rid,p⟩,_,hr⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hw)
  have h := (Bool.and_eq_true_iff.mp hr).2
  simp only [matchRep,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨⟨rid,rep_count ▸ h.1.1⟩,p,h.1.2,h.2⟩

end H35Sq
#print axioms H35Sq.square_coverage
