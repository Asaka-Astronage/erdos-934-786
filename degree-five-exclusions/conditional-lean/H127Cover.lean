import H127EdgeOrbit
import H127FineModel

namespace H127Edge
open H127Circuit H127SAT H127Fine H35Gadgets
abbrev Resource := Nat × (Cell→Nat)
structure WordProblem where
  alphabet : List Cell
  resources : List Resource
  distinct : Bool
  excluded : List (List Cell)

def digits := (List.finRange 16).flatMap (fun a => (List.finRange 16).map (Prod.mk a))
def proper (reg : Bool) (c : Cell) := reg || !(bit c.1 3)
def coreProblem (reg : Bool) : WordProblem :=
  {alphabet := digits.filter (fun c => proper reg c && bits c.1==1 && bits c.2==1)
   resources := [], distinct := true, excluded := coreWords reg}

def intersect (a b : Mask) := (List.finRange 4).any fun i => bit a i && bit b i
def conflicts (e f : Cell) := intersect e.1 f.1 && intersect e.2 f.2
def fragOK (p : Frame) (f : Cell) := proper p.regular f && f.marked &&
  (!(p.regular && p.edges.any (conflicts · f))) &&
  (!p.free || (bits f.1==1 && bits f.2==1))
def extraWeight (s : Bool) (c : Cell) := bits (c.get s)-1
def shareWeight (s : Bool) (c : Cell) := if c.shared then bits (c.get (!s)) else 0
def resources (p : Frame) : List Resource :=
  let t := p.edges.length
  let deg := [false,true].flatMap fun s => (List.finRange 4).map fun i =>
    (4-p.edges.countP (fun c => bit (c.get s) i),fun c => (bit (c.get s) i).toNat)
  let budget := [false,true].map fun s =>
    let a := if p.regular then 2 else if s then 20 else 5
    let b := if p.regular then 1 else if s then 10 else 4
    let total := if p.regular then 6 else if s then 43 else 8
    (total-a*t,fun c => a*extraWeight s c+b*shareWeight s c)
  deg++budget

def bodyProblem (p : Frame) : WordProblem :=
  {alphabet := digits.filter (fragOK p), resources := resources p, distinct := p.free, excluded := bodyWords p}

def letters (p : WordProblem) := p.alphabet.filter fun c => p.resources.all fun (n,w) => w c≤n
def varID (i : Nat) (c : Cell) := 256*i+code c
def lit (i : Nat) (c : Cell) : Wire := .var (.atom (varID i c)) true

def resourceTerms (p : WordProblem) (k : Nat) (w : Cell→Nat) :=
  (List.finRange k).flatMap fun (i : Fin k) => (letters p).flatMap fun c => List.replicate (w c) (lit i c)
def exceptRow (w : List Cell) := w.zipIdx.map fun (c,i) => (lit i c).neg
def wcRows (p : WordProblem) (k : Nat) : List Row :=
  let alphabet := letters p
  let ok := (List.range k).map fun i => alphabet.map (lit i)
  let asc := (List.range (k-1)).flatMap fun i => alphabet.flatMap fun x => alphabet.filterMap fun y =>
    if code y<code x || (p.distinct && x==y) then some [(lit i x).neg,(lit (i+1) y).neg] else none
  let nums := p.resources.map fun (n,w) => upper n (resourceTerms p k w)
  let absent := (p.excluded.filter (fun w => w.length==k)).map exceptRow
  ok++asc++nums++absent
def wcCNF (p : WordProblem) (k : Nat) := formula (wcRows p k)

structure Legal (p : WordProblem) (xs : List Cell) : Prop where
  support : ∀ x∈xs, x∈p.alphabet
  bound : ∀ r∈p.resources, (xs.map r.2).sum≤r.1
  unique : p.distinct=true → xs.Nodup

lemma Legal.perm {p : WordProblem} {xs ys : List Cell} (h : Legal p xs) (perm : xs.Perm ys) : Legal p ys :=
  ⟨fun x hx => h.support x (perm.mem_iff.mpr hx), fun r hr => (perm.map r.2).sum_eq ▸ h.bound r hr,
    fun hd => perm.nodup_iff.mp (h.unique hd)⟩

private lemma code_lt (x : Cell) : code x<256 := by have := x.1.isLt; have := x.2.isLt; unfold code; omega
lemma var_inj {i j : Nat} {a b : Cell} (h : varID i a=varID j b) : i=j ∧ a=b := by
  unfold varID at h
  have := code_lt a; have := code_lt b
  exact ⟨by omega,code_inj (by omega)⟩

def record (xs : List Cell) (n : Nat) := decide (∃ (i : Fin xs.length), varID i (xs.get i)=n)
lemma eval_record (xs : List Cell) {i : Nat} (hi : i<xs.length) (c : Cell) :
    val (record xs) (lit i c)=(xs[i]==c) := by
  simp only [lit,val_atom,record]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨h1,h2⟩ := var_inj hj
    subst i; exact h2
  · intro h; exact ⟨⟨i,hi⟩,by simp [h]⟩

lemma legal_letters {p : WordProblem} {xs : List Cell} (hl : Legal p xs) {c} (hc : c∈xs) : c∈letters p := by
  apply List.mem_filter.mpr
  refine ⟨hl.support c hc,List.all_eq_true.mpr ?_⟩
  rintro ⟨n,w⟩ hr
  exact decide_eq_true ((List.le_sum_of_mem (List.mem_map.mpr ⟨c,hc,rfl⟩)).trans (hl.bound _ hr))

lemma alpha_nodup_core (reg : Bool) : (coreProblem reg).alphabet.Nodup := by
  apply List.Nodup.filter
  exact (by decide +kernel : digits.Nodup)
lemma alpha_nodup_body (p : Frame) : (bodyProblem p).alphabet.Nodup := by
  apply List.Nodup.filter
  exact (by decide +kernel : digits.Nodup)

private lemma select_weight (a : List Cell) (hn : a.Nodup) (x : Cell) (w : Cell→Nat) :
    (a.map (fun c => if x=c then w c else 0)).sum = if x∈a then w x else 0 := by
  induction a with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨hc,hcs⟩ := List.nodup_cons.mp hn
    by_cases e : x=c
    · subst x; simp [hc,ih hcs]
    · simp [e,ih hcs]
lemma resource_value {p : WordProblem} {xs : List Cell} (hl : Legal p xs) (hn : p.alphabet.Nodup) (w : Cell→Nat) :
    (resourceTerms p xs.length w).countP (val (record xs))=(xs.map w).sum := by
  unfold resourceTerms
  rw [countP_flat]
  calc
    _ = ((List.finRange xs.length).map fun j => w (xs.get j)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [countP_flat]
      simp only [List.countP_replicate,eval_record xs i.isLt,beq_iff_eq]
      exact (select_weight _ (hn.filter _) _ w).trans (if_pos (legal_letters hl (List.get_mem xs i)))
    _ = _ := by rw [show (fun j => w (xs.get j))=w ∘ xs.get from rfl,←List.map_map,List.map_get_finRange]

lemma missing_model {p : WordProblem} {xs : List Cell} (hl : Legal p xs) (hn : p.alphabet.Nodup)
    (ha : xs.Pairwise (fun a b => code a≤code b))
    (miss : ∀ w∈p.excluded, w≠xs) : ∃ σ, Satisfies (wcCNF p xs.length) σ := by
  apply H127Circuit.model _ (record xs)
  intro row hrow
  simp only [wcRows,List.mem_append] at hrow
  rcases hrow with ((h|h)|h)|h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hlt := List.mem_range.mp hi
    refine (row_iff ..).mpr ⟨_,List.mem_map.mpr ⟨xs[i],legal_letters hl (List.getElem_mem hlt),rfl⟩,?_⟩
    simp [eval_record xs hlt]
  · obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
    obtain ⟨x,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,_,h⟩ := List.mem_filterMap.mp h
    split at h
    next hh =>
      obtain rfl := Option.some.inj h
      have hlt := List.mem_range.mp hi
      have hi0 : i<xs.length := by omega
      have hi1 : i+1<xs.length := by omega
      by_cases e : xs[i]=x
      · have hy : xs[i+1]≠y := by
          intro h
          have he := List.pairwise_iff_getElem.mp ha i (i+1) hi0 hi1 (by omega)
          rw [e,h] at he
          simp only [Bool.or_eq_true_iff,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] at hh
          rcases hh with hh|⟨hd,hh⟩
          · omega
          · exact List.pairwise_iff_getElem.mp (hl.unique hd) i (i+1) hi0 hi1 (by omega) (e.trans (hh.trans h.symm))
        exact (row_iff ..).mpr ⟨(lit (i+1) y).neg,by simp,by simp [eval_record xs hi1,hy]⟩
      · exact (row_iff ..).mpr ⟨_,List.mem_cons_self,by simp [eval_record xs hi0,e]⟩
    next => contradiction
  · obtain ⟨⟨n,w⟩,hr,rfl⟩ := List.mem_map.mp h
    exact upper_sound ((resource_value hl hn w).trans_le (hl.bound _ hr))
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    obtain ⟨hm,hk⟩ := List.mem_filter.mp hw
    have hlen : w.length=xs.length := beq_iff_eq.mp hk
    have hn := miss w hm
    obtain ⟨i,hi,hi',hn⟩ : ∃ (i : Nat) (hi : i<w.length) (hi' : i<xs.length), w[i]≠xs[i] := by
      by_contra! h; exact hn (List.ext_getElem hlen h)
    apply (row_iff ..).mpr
    refine ⟨_,List.mem_map.mpr ⟨(w[i],i),?_,rfl⟩,?_⟩
    · exact List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [hi])
    · simp [eval_record xs hi',Ne.symm hn]

end H127Edge
