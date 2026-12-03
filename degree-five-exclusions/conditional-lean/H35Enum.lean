import Mathlib

/-! Finite arithmetic covering of rooted profiles. The JSON contains candidate
witnesses (manifest row and direction permutation), with no elimination proofs. -/
set_option maxRecDepth 100000
namespace H35Enum
open Lean

structure Five where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  deriving DecidableEq, Repr, Inhabited

def Five.tab (f : Nat → Nat) : Five := ⟨f 0,f 1,f 2,f 3,f 4⟩
def Five.plus (a b : Five) : Five := ⟨a.v0+b.v0,a.v1+b.v1,a.v2+b.v2,a.v3+b.v3,a.v4+b.v4⟩
def Five.minus (a b : Five) : Five := ⟨a.v0-b.v0,a.v1-b.v1,a.v2-b.v2,a.v3-b.v3,a.v4-b.v4⟩
def Five.fits (a b : Five) : Bool :=
  a.v0 ≤ b.v0 && a.v1 ≤ b.v1 && a.v2 ≤ b.v2 && a.v3 ≤ b.v3 && a.v4 ≤ b.v4
def Five.zero : Five := ⟨0,0,0,0,0⟩
def Five.val (x : Five) (v : Nat) :=
  match v with | 0 => x.v0 | 1 => x.v1 | 2 => x.v2 | 3 => x.v3 | _ => x.v4

structure Choice where
  count : Nat
  gain : Five
  deriving Repr, Inhabited, DecidableEq

def totalGain : List Choice → Five
  | [] => Five.zero
  | x::xs => x.gain.plus (totalGain xs)

def word : List Nat → Nat
  | [] => 0
  | n::ns => n + 32*word ns

/-- Depth-first search with exact total group size and five separate capacities. -/
def search (accept : Five → Bool) : List (List Choice) → Nat → Five → List Nat
  | [], n, cap => if n == 0 && accept cap then [0] else []
  | row::rows, n, cap => row.flatMap fun x =>
    if x.count ≤ n && x.gain.fits cap then
      (search accept rows (n-x.count) (cap.minus x.gain)).map (x.count + 32*·)
    else []

theorem search_complete {rows : List (List Choice)} {xs : List Choice}
    (hr : List.Forall₂ (fun row x => x ∈ row) rows xs) (tail : Five) (accept : Five → Bool)
    (ha : accept tail = true) :
    word (xs.map Choice.count) ∈ search accept rows ((xs.map Choice.count).sum) ((totalGain xs).plus tail) := by
  induction hr with
  | nil =>
    have hz : Five.zero.plus tail = tail := by cases tail; simp [Five.zero,Five.plus]
    simp [search,word,totalGain,hz,ha]
  | @cons row x rows xs hx _ ih =>
    let rest := (totalGain xs).plus tail
    let cap := (x.gain.plus (totalGain xs)).plus tail
    have hfits : x.gain.fits cap = true := by simp [cap,Five.plus,Five.fits]; omega
    have hsub : cap.minus x.gain = rest := by
      cases h : x.gain
      cases h' : totalGain xs
      cases tail
      simp [cap,rest,h,h',Five.minus,Five.plus,Nat.add_assoc]
    simp only [List.map_cons,List.sum_cons,word,search,List.mem_flatMap]
    refine ⟨x,hx,?_⟩
    change _ ∈ (if x.count ≤ x.count+_ && x.gain.fits cap then _ else [])
    simp only [Nat.le_add_right,decide_true,Bool.true_and,hfits,ite_true,Nat.add_sub_cancel_left,
      List.mem_map]
    refine ⟨_,?_,rfl⟩
    change _ ∈ search accept rows _ (cap.minus x.gain)
    rw [hsub]
    exact ih

def pairs : Array (Nat × Nat) :=
  #[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def hasDir (p v : Nat) : Bool := let q := pairs[p]!; q.1 == v || q.2 == v

def numbers := List.range 10
def dirs := List.range 5

structure Shape where
  kind : Nat    -- plain / three / four / fourdup in manifest order
  pair : Nat    -- exceptional pair when present
  mark : Nat    -- repeated or missing direction when present
  edges : List Nat  -- ordinary 3--3 edge types (10*i+j)
  deriving FromJson, ToExpr, Inhabited, BEq, DecidableEq, Repr

def edgeTypes : List Nat := numbers.flatMap fun i => numbers.filterMap fun j =>
  if i < j && dirs.all (fun v => !(hasDir i v && hasDir j v)) then some (10*i+j) else none

def plainShapes : List Shape := edgeTypes.flatMap fun e => edgeTypes.flatMap fun f =>
  if e ≤ f then edgeTypes.filterMap (fun g => if f ≤ g then some ⟨0,0,0,[e,f,g]⟩ else none) else []

def threeShapes : List Shape := numbers.flatMap fun p => dirs.flatMap fun v =>
  if hasDir p v then edgeTypes.map (fun e => ⟨1,p,v,[e]⟩) else []

def fourShapes (dup : Bool) : List Shape := numbers.flatMap fun p => dirs.filterMap fun v =>
  if hasDir p v != dup then some ⟨if dup then 3 else 2,p,v,[]⟩ else none

def shapes := plainShapes ++ threeShapes ++ fourShapes false ++ fourShapes true

def shapeCode (d : Shape) : Nat :=
  (50*d.kind + 5*d.pair + d.mark)*1000000 + d.edges.foldr (fun n a => n+100*a) 0

def sumK (d : Shape) := if d.kind < 2 then 10 else 11

def positiveR (d : Shape) (j : Nat) : Nat :=
  d.edges.countP (fun e => e/10 == j || e%10 == j) + (if d.kind == 1 && d.pair == j then 2 else 0)
def positiveL (d : Shape) (j : Nat) : Nat := if 2 ≤ d.kind && d.pair == j then 1 else 0
def ell (d : Shape) (j k : Nat) := (3*k + positiveR d j - positiveL d j)/2

def localOK (d : Shape) (j k : Nat) : Bool :=
  let l := ell d j k
  2*l+positiveL d j == 3*k+positiveR d j &&
    (positiveL d j != 0 || k == 0 || (3 ≤ l && !(k == 2 && l == 3))) &&
    (!(d.kind == 1 && d.pair == j) || 2 ≤ l)

def row (d : Shape) (j : Nat) : List Choice := (List.range (sumK d + 1)).filterMap fun k =>
  if localOK d j k then some ⟨k, Five.tab (fun v => if hasDir j v then k else ell d j k)⟩ else none

def extra (d : Shape) (v : Nat) : Nat :=
  match d.kind with
  | 0 => 0
  | 1 => (hasDir d.pair v).toNat + (d.mark == v).toNat
  | 2 => (d.mark != v).toNat
  | _ => (!hasDir d.pair v).toNat + (d.mark == v).toNat

def capacity (d : Shape) := Five.tab fun v => 16-extra d v

def overlap (d : Shape) (v : Nat) :=
  d.edges.countP (fun e => !(hasDir (e/10) v || hasDir (e%10) v)) +
    (d.kind == 2 && hasDir d.pair v && d.mark != v).toNat

def incOK (d : Shape) (inc : Five) := dirs.all fun v =>
  inc.val v + overlap d v ≤ (if (d.kind == 1 || d.kind == 3) && d.mark == v then 1 else 3)

def solutions (d : Shape) := search (incOK d) (numbers.map (row d)) (sumK d) (capacity d)

structure Rep where
  name : String
  cfg : Shape
  counts : List Nat
  incidence : List Nat
  deriving FromJson, ToExpr, Inhabited

abbrev PermData := Array Nat × Array Nat
abbrev Witness := Nat × Nat
abbrev Bucket := Array (Nat × Witness)
structure Cert where
  reps : Array Rep
  perms : Array PermData
  buckets : Array (Nat × Bucket)
  deriving FromJson, ToExpr, Inhabited

elab "i3Cert%" : term => do
  let data : Except String Cert := (Json.parse (include_str "i3-cert.json")).bind fromJson?
  match data with
  | .ok rows => return toExpr rows
  | .error e => throwError "{e}"

def cert : Cert := i3Cert%

/-- The two finite maps are checked on the five directions and on the ten pairs. -/
def insertNum (v : Nat) : List Nat → List Nat
  | [] => [v]
  | x::xs => if v ≤ x then v::x::xs else x :: insertNum v xs

def sortNums (xs : List Nat) := xs.foldr insertNum []

def permOK (p : PermData) : Bool :=
  p.1.size == 5 && p.2.size == 10 &&
  sortNums p.1.toList == dirs && sortNums p.2.toList == numbers &&
  numbers.all (fun i => dirs.all (fun v => hasDir p.2[i]! p.1[v]! == hasDir i v))

def mapShape (p : PermData) (d : Shape) : Shape :=
  let e := d.edges.map fun n =>
    let i := p.2[n/10]!
    let j := p.2[n%10]!
    10*min i j + max i j
  ⟨d.kind,if d.kind == 0 then 0 else p.2[d.pair]!,
    if d.kind == 0 then 0 else p.1[d.mark]!,sortNums e⟩

def mapWord (p : PermData) (r : Rep) :=
  (numbers.map (fun i => (r.counts[i]!)*32^(p.2[i]!))).sum

def matchesRep (d : Shape) (w : Nat) (q : Witness) : Bool :=
  q.1 < cert.reps.size && q.2 < cert.perms.size &&
  let r := cert.reps[q.1]!
  let p := cert.perms[q.2]!
  decide (mapShape p r.cfg = d) && mapWord p r == w

def bucket (d : Shape) : Bucket :=
  ((cert.buckets.toList.find? (fun e => e.1 == shapeCode d)).map Prod.snd).getD #[]

def checkShape (d : Shape) : Bool :=
  let b := bucket d
  (solutions d).all (fun w => b.toList.any (fun (key,q) => key == w && matchesRep d w q))

theorem rep_count : cert.reps.size = 37 := rfl
set_option maxHeartbeats 1000000000 in
theorem perms_checked : cert.perms.toList.all permOK = true := by decide +kernel

set_option maxHeartbeats 1000000000 in
theorem coverage_checked : shapes.all checkShape = true := by decide +kernel

/-- Every vector of ordinary group sizes satisfying the local tests and the
five direction margins agrees with a manifest representative under a checked
permutation. No assumption about the implementation of the Python search is used. -/
theorem i3_coverage {d : Shape} (hd : d ∈ shapes) {xs : List Choice} {inc : Five}
    (hrows : List.Forall₂ (fun r x => x ∈ r) (numbers.map (row d)) xs)
    (hK : (xs.map Choice.count).sum = sumK d)
    (hD : (totalGain xs).plus inc = capacity d) (hI : incOK d inc = true) :
    ∃ r : Fin 37, ∃ p : PermData, permOK p = true ∧ mapShape p cert.reps[r.val]!.cfg = d ∧
      mapWord p cert.reps[r.val]! = word (xs.map Choice.count) := by
  have hw := search_complete hrows inc (incOK d) hI
  rw [hK,hD] at hw
  have hall := List.all_eq_true.mp coverage_checked d hd
  obtain ⟨⟨_,rid,pid⟩,_,hq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall _ hw)
  simp only [Bool.and_eq_true,beq_iff_eq] at hq
  obtain ⟨_,h⟩ := hq
  unfold matchesRep at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨hr,hp⟩,hs,hm⟩ := h
  have hmem : cert.perms[pid]! ∈ cert.perms.toList := by simp [getElem!_pos, hp]
  exact ⟨⟨rid,rep_count ▸ hr⟩,_,List.all_eq_true.mp perms_checked _ hmem,hs,hm⟩

end H35Enum
#print axioms H35Enum.i3_coverage
