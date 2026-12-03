import H127EdgeBudget
import H127EdgeOrbit
open Finset SimpleGraph
open scoped BigOperators
open private H35c.active_mem H35c.adj_active H35c.mem_nbr H35c.nbr from H35_131c
namespace H127
open H127Edge
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev sideSet (q : Bool→V) (s : Bool) := (A G (q s)).erase (q (!s))
def hasCross (q : Bool→V) : Prop := ∃ x∈sideSet G q false, ∃ y∈sideSet G q true, G.Adj x y

structure EdgeRoot (reg : Bool) where
  pt : Bool→V
  joins : G.Adj (pt false) (pt true)
  degree : ∀ s, G.degree (pt s)=if reg || s then 5 else 4
  ind : ∀ s, arcs G (A G (pt s)) (A G (pt s))=0
  high : ∀ x∈live G, reg=true ∨ x≠pt false → G.degree x=5
  square : reg=true → ¬hasCross G pt → ∀ x∈live G,repeatsAt G x=0

lemma choose_edge51 (hf : Admissible G) (hd : ∀ x,G.degree x≤5) (hm : G.edgeFinset.card=127)
    (hn : (live G).card=51) : Nonempty (EdgeRoot G false) := by
  rcases sizeCases G hf hd hm.ge (by omega) with h|h
  · obtain ⟨u,hu⟩ := card_pos.mp (show 0<(low G).card by omega)
    have h4 := (mem_filter.mp hu).2
    have hA : (A G u).card=4 := h4
    obtain ⟨v,hv⟩ := card_pos.mp (show 0<(A G u).card by omega)
    have he := (mem_A G).mp hv
    obtain ⟨h0,h⟩ := budgets51 G hf hd hm hn h4
    have h1 := h v (first_live G u hv) he.ne.symm
    let q := fun s : Bool => if s then v else u
    refine ⟨⟨q,he,?_,?_,?_,by simp⟩⟩
    · intro s; cases s <;> simp [q,h4,h1.1]
    · intro s; cases s; exact h0.1; exact (h1.2.2 he.symm).1
    · intro x hx hne; exact (h x hx (by simpa [q] using hne)).1
  · omega

lemma choose_edge130 (hf : Admissible G) (hd : ∀ x,G.degree x≤5) (hm : G.edgeFinset.card=130)
    (hn : (live G).card=52) : Nonempty (EdgeRoot G true) := by
  classical
  have build {u v : V} (huv : G.Adj u v) (hcross : ¬hasCross G (fun s : Bool => if s then v else u) →
      ∀ x∈live G,repeatsAt G x=0) : Nonempty (EdgeRoot G true) := by
    let q := fun s : Bool => if s then v else u
    have hu := budgets130 G hf hd hm hn (H35c.adj_active G huv)
    have hv := budgets130 G hf hd hm hn (H35c.adj_active G huv.symm)
    refine ⟨⟨q,huv,?_,?_,fun x hx _ => (budgets130 G hf hd hm hn hx).1,fun _ => hcross⟩⟩
    · intro s; cases s <;> simp [q,hu.1,hv.1]
    · intro s; cases s; exact hu.2.1; exact hv.2.1
  by_cases h0 : ∀ x∈live G,repeatsAt G x=0
  · obtain ⟨u,hu⟩ := card_pos.mp (show 0<(live G).card by omega)
    obtain ⟨v,hv⟩ := card_pos.mp ((H35c.active_mem G).mp hu : 0<(A G u).card)
    exact build ((mem_A G).mp hv) (fun _ => h0)
  · push_neg at h0
    obtain ⟨u,hu,hr⟩ := h0
    obtain ⟨w,hw,hmul⟩ := sum_pos_iff.mp (show 0<∑ z∈B G u,((common G u z).card-1) by
      rw [repeatSum]; omega)
    have hle : ¬(common G u w).card≤1 := by omega
    rw [card_le_one] at hle
    push_neg at hle
    obtain ⟨v,hv,a,ha,hne⟩ := hle
    obtain ⟨hv,hvw⟩ := (H35c.mem_nbr G).mp hv
    obtain ⟨ha,haw⟩ := (H35c.mem_nbr G).mp ha
    apply build ((mem_A G).mp hv)
    intro h
    exact (h ⟨a,mem_erase.mpr ⟨hne.symm,ha⟩,w,mem_erase.mpr ⟨(mem_B G).mp hw |>.1.symm,
      (mem_A G).mpr hvw.symm⟩,haw.symm⟩).elim

variable {G} {reg : Bool}
lemma EdgeRoot.adj (R : EdgeRoot G reg) (s : Bool) : G.Adj (R.pt s) (R.pt (!s)) := by
  cases s; exact R.joins; exact R.joins.symm
lemma EdgeRoot.half_disjoint (R : EdgeRoot G reg) {s : Bool} {x : V} (hx : x∈sideSet G R.pt s) :
    x∉A G (R.pt (!s)) := by
  intro h
  exact neighbors_indep G (R.ind s) (mem_erase.mp hx).2 ((mem_A G).mpr (R.adj s)) ((mem_A G).mp h).symm

lemma EdgeRoot.root_nohalf (R : EdgeRoot G reg) (s d : Bool) : R.pt s∉sideSet G R.pt d := by
  intro h
  obtain ⟨ha,hb⟩ := mem_erase.mp h
  by_cases he : s=d
  · subst s; exact G.irrefl ((mem_A G).mp hb)
  · have : s=(!d) := by cases s <;> cases d <;> simp_all
    exact ha (congrArg R.pt this)

lemma EdgeRoot.halfcard (R : EdgeRoot G reg) (s : Bool) :
    (sideSet G R.pt s).card=(tips reg s).length := by
  rw [sideSet,card_erase_of_mem ((mem_A G).mpr (R.adj s))]
  change G.degree (R.pt s)-1=_
  rw [R.degree]
  cases reg <;> cases s <;> decide

structure EdgeName (R : EdgeRoot G reg) where
  num : ∀ s, ↥(sideSet G R.pt s) ≃ {i : Branch // i∈tips reg s}

lemma EdgeRoot.name (R : EdgeRoot G reg) : Nonempty (EdgeName R) := by
  classical
  have h (s : Bool) : Fintype.card ↥(sideSet G R.pt s)=Fintype.card {i : Branch // i∈tips reg s} := by
    rw [Fintype.card_coe,R.halfcard]
    have hn : (tips reg s).Nodup := by unfold tips; apply List.Nodup.filter; exact List.nodup_finRange 4
    rw [Fintype.card_subtype]
    change (tips reg s).length=_
    rw [← List.toFinset_card_of_nodup hn]
    apply congrArg Finset.card
    ext x; simp [tips]
  exact ⟨⟨fun s => Fintype.equivOfCardEq (h s)⟩⟩

variable {R : EdgeRoot G reg} (X : EdgeName R)
abbrev limb (s : Bool) (i : {i : Branch // i∈tips reg s}) := ((X.num s).symm i).val
lemma limb_mem (s : Bool) (i) : limb X s i∈sideSet G R.pt s := ((X.num s).symm i).property
lemma limb_adjRoot (s : Bool) (i) : G.Adj (R.pt s) (limb X s i) := (mem_A G).mp (mem_erase.mp (limb_mem X s i)).2

def maskAt (s : Bool) (x : V) := buildMask fun i =>
  if hi : i∈tips reg s then decide (G.Adj (limb X s ⟨i,hi⟩) x) else false
def sideCell (x : V) : Cell := (maskAt X false x,maskAt X true x)
lemma side_get (s : Bool) (x : V) : (sideCell X x).get s=maskAt X s x := by cases s <;> rfl
lemma maskAt_mem (s : Bool) (x : V) (i : Branch) : bit (maskAt X s x) i=true ↔
    ∃ hi : i∈tips reg s, G.Adj (limb X s ⟨i,hi⟩) x := by
  simp only [maskAt,bit_build]
  split <;> simp_all
def corner (R : EdgeRoot G reg) (x : V) : Prop := x≠R.pt false ∧ x≠R.pt true ∧
  x∉sideSet G R.pt false ∧ x∉sideSet G R.pt true
instance (R : EdgeRoot G reg) (x : V) : Decidable (corner R x) := by unfold corner; infer_instance
def bodySet (R : EdgeRoot G reg) := (live G).filter (corner R)
def tint (x : V) : Label :=
  if x=R.pt false then .root false else if x=R.pt true then .root true else
    if h : x∈sideSet G R.pt false then .arm false (X.num false ⟨x,h⟩).val else
    if h : x∈sideSet G R.pt true then .arm true (X.num true ⟨x,h⟩).val else .rest (sideCell X x)
lemma tint_rest (x : V) (c : Cell) : tint X x=.rest c ↔ corner R x ∧ sideCell X x=c := by
  unfold tint corner
  split_ifs <;> simp_all

def leftCross (s : Bool) (a : {i : Branch // i∈tips reg s}) :=
  (sideSet G R.pt (!s)).filter (G.Adj (limb X s a))
def edgePairs (R : EdgeRoot G reg) := ((sideSet G R.pt false) ×ˢ (sideSet G R.pt true)).filter fun (x,y) => G.Adj x y
def pairColor (t : V×V) : Cell :=
  let idx := fun s (x : V) => if h : x∈sideSet G R.pt s then single (X.num s ⟨x,h⟩).val else 0
  (idx false t.1,idx true t.2)
noncomputable def graphCore := (edgePairs R).toList.map (pairColor X)
noncomputable def graphCells := (bodySet R).toList.map (sideCell X)
noncomputable def graphFrame : Frame := ⟨reg,graphCore X,(graphCells X).filter Cell.marked⟩
end H127
