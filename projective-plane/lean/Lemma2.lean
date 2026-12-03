import Mathlib.Combinatorics.Configuration
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.LineGraph

namespace Lemma2

variable {P L W V : Type*} [Membership P L]

abbrev Vertex (P L W : Type*) := P ⊕ (L ⊕ W)

abbrev point (p : P) : Vertex P L W := .inl p
abbrev line (l : L) : Vertex P L W := .inr (.inl l)
abbrev new (w : W) : Vertex P L W := .inr (.inr w)

/-- An incidence deleted by the modification. -/
def Removed (A : Set P) (S : Set L) (p : P) (l : L) : Prop :=
  p ∈ l ∧ p ∈ A ∧ l ∈ S

/-- The incidences retained as edges of the modified graph. -/
def Retained (A : Set P) (S : Set L) (p : P) (l : L) : Prop :=
  p ∈ l ∧ ¬ (p ∈ A ∧ l ∈ S)

private def adjacent (A : Set P) (S : Set L) : Vertex P L W → Vertex P L W → Prop
  | .inl p, .inr (.inl l) | .inr (.inl l), .inl p => Retained A S p l
  | .inl p, .inr (.inr _) | .inr (.inr _), .inl p => p ∈ A
  | .inr (.inl l), .inr (.inr _) | .inr (.inr _), .inr (.inl l) => l ∈ S
  | _, _ => False

def graph (A : Set P) (S : Set L) (W : Type*) : SimpleGraph (Vertex P L W) where
  Adj := adjacent A S
  symm.symm := by
    rintro (p | l | w) (q | m | z) h <;> exact h
  loopless.irrefl := by
    rintro (p | l | w) h <;> exact h

/-- Every selected point and line is incident to a deleted edge. -/
def CoversRemoved (A : Set P) (S : Set L) : Prop :=
  (∀ p ∈ A, ∃ l, Removed A S p l) ∧
  (∀ l ∈ S, ∃ p, Removed A S p l)

/-- A walk of length at most two, expressed by its intermediate vertex when needed. -/
def Near (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v ∨ ∃ z, G.Adj u z ∧ G.Adj v z

def CloseEdges {G : SimpleGraph V} (e f : G.edgeSet) : Prop :=
  ∃ u ∈ (e : Sym2 V), ∃ v ∈ (f : Sym2 V), Near G u v

private theorem close_swap {G : SimpleGraph V} {e f : G.edgeSet}
    (h : CloseEdges f e) : CloseEdges e f := by
  obtain ⟨v, hv, u, hu, h | h | ⟨z, hvz, huz⟩⟩ := h
  · exact ⟨u, hu, v, hv, Or.inl h.symm⟩
  · exact ⟨u, hu, v, hv, Or.inr (Or.inl h.symm)⟩
  · exact ⟨u, hu, v, hv, Or.inr (Or.inr ⟨z, huz, hvz⟩)⟩

variable {A : Set P} {S : Set L}
local notation "G" => graph A S W

private theorem edge_cases (e : (G).edgeSet) :
    (∃ p l, Retained A S p l ∧ (e : Sym2 (Vertex P L W)) = s(point p, line l)) ∨
    ∃ w z, (G).Adj (new w) z ∧ (e : Sym2 (Vertex P L W)) = s(new w, z) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ u v =>
    change (G).Adj u v at he
    rcases u with (p | l | w) <;> rcases v with (q | m | z)
    · exact False.elim he
    · exact Or.inl ⟨p, m, he, rfl⟩
    · exact Or.inr ⟨z, point p, he, Sym2.eq_swap⟩
    · exact Or.inl ⟨q, l, he, Sym2.eq_swap⟩
    · exact False.elim he
    · exact Or.inr ⟨z, line l, he, Sym2.eq_swap⟩
    · exact Or.inr ⟨w, point q, he, rfl⟩
    · exact Or.inr ⟨w, line m, he, rfl⟩
    · exact False.elim he

variable [Configuration.ProjectivePlane P L]

private theorem old_new {e f : (G).edgeSet} {p : P} {l : L} {w : W} {z : Vertex P L W}
    (he : (e : Sym2 (Vertex P L W)) = s(point p, line l))
    (hf : (f : Sym2 (Vertex P L W)) = s(new w, z))
    (hz : (G).Adj (new w) z) : CloseEdges e f := by
  classical
  rcases z with (q | m | w')
  · change q ∈ A at hz
    by_cases hp : p ∈ A
    · exact ⟨point p, by simp [he], new w, by simp [hf], Or.inr (Or.inl hp)⟩
    by_cases hpq : p = q
    · subst q
      exact False.elim (hp hz)
    let k := Configuration.HasLines.mkLine (L := L) hpq
    obtain ⟨hpk, hqk⟩ := Configuration.HasLines.mkLine_ax (L := L) hpq
    have hpEdge : (G).Adj (point p) (line k) := ⟨hpk, fun h => hp h.1⟩
    by_cases hk : k ∈ S
    · exact ⟨point p, by simp [he], new w, by simp [hf],
        Or.inr (Or.inr ⟨line k, hpEdge, hk⟩)⟩
    · exact ⟨point p, by simp [he], point q, by simp [hf],
        Or.inr (Or.inr ⟨line k, hpEdge, ⟨hqk, fun h => hk h.2⟩⟩)⟩
  · change m ∈ S at hz
    by_cases hl : l ∈ S
    · exact ⟨line l, by simp [he], new w, by simp [hf], Or.inr (Or.inl hl)⟩
    by_cases hlm : l = m
    · subst m
      exact False.elim (hl hz)
    let q := Configuration.HasPoints.mkPoint (P := P) hlm
    obtain ⟨hql, hqm⟩ := Configuration.HasPoints.mkPoint_ax (P := P) hlm
    have hlEdge : (G).Adj (line l) (point q) := ⟨hql, fun h => hl h.2⟩
    by_cases hq : q ∈ A
    · exact ⟨line l, by simp [he], new w, by simp [hf],
        Or.inr (Or.inr ⟨point q, hlEdge, hq⟩)⟩
    · exact ⟨line l, by simp [he], line m, by simp [hf],
        Or.inr (Or.inr ⟨point q, hlEdge, ⟨hqm, fun h => hq h.1⟩⟩)⟩
  · exact False.elim hz

private theorem old_old [Nonempty W] {e f : (G).edgeSet} {p q : P} {l m : L}
    (he : (e : Sym2 (Vertex P L W)) = s(point p, line l))
    (hf : (f : Sym2 (Vertex P L W)) = s(point q, line m))
    (hp : Retained A S p l) (hq : Retained A S q m) : CloseEdges e f := by
  classical
  by_contra h
  have hpq : p ≠ q := by
    intro heq
    subst q
    exact h ⟨point p, by simp [he], point p, by simp [hf], Or.inl rfl⟩
  have hlm : l ≠ m := by
    intro heq
    subst m
    exact h ⟨line l, by simp [he], line l, by simp [hf], Or.inl rfl⟩
  have hPoints : p ∈ A ∨ q ∈ A := by
    by_contra hn
    let k := Configuration.HasLines.mkLine (L := L) hpq
    obtain ⟨hpk, hqk⟩ := Configuration.HasLines.mkLine_ax (L := L) hpq
    exact h ⟨point p, by simp [he], point q, by simp [hf],
      Or.inr (Or.inr ⟨line k, ⟨hpk, fun hk => hn (Or.inl hk.1)⟩,
        ⟨hqk, fun hk => hn (Or.inr hk.1)⟩⟩)⟩
  have hLines : l ∈ S ∨ m ∈ S := by
    by_contra hn
    let r := Configuration.HasPoints.mkPoint (P := P) hlm
    obtain ⟨hrl, hrm⟩ := Configuration.HasPoints.mkPoint_ax (P := P) hlm
    exact h ⟨line l, by simp [he], line m, by simp [hf],
      Or.inr (Or.inr ⟨point r, ⟨hrl, fun hk => hn (Or.inl hk.2)⟩,
        ⟨hrm, fun hk => hn (Or.inr hk.2)⟩⟩)⟩
  obtain ⟨w⟩ := ‹Nonempty W›
  rcases hPoints with hpa | hqa
  · have hms := hLines.resolve_left (fun hls => hp.2 ⟨hpa, hls⟩)
    exact h ⟨point p, by simp [he], line m, by simp [hf],
      Or.inr (Or.inr ⟨new w, hpa, hms⟩)⟩
  · have hls := hLines.resolve_right (fun hms => hq.2 ⟨hqa, hms⟩)
    exact h ⟨line l, by simp [he], point q, by simp [hf],
      Or.inr (Or.inr ⟨new w, hls, hqa⟩)⟩

/-- Any two edges have endpoints at distance at most two. -/
theorem closeEdges [Nonempty W] (e f : (G).edgeSet) : CloseEdges e f := by
  rcases edge_cases e with ⟨p, l, hp, he⟩ | ⟨w, z, hz, he⟩ <;>
    rcases edge_cases f with ⟨q, m, hq, hf⟩ | ⟨w', z', hz', hf⟩
  · exact old_old he hf hp hq
  · exact old_new he hf hz'
  · exact close_swap (old_new hf he hz)
  · have hwz : (G).Adj (new w') z := by
      rcases z with (p | l | v) <;> exact hz
    exact ⟨new w, by simp [he], new w', by simp [hf], Or.inr (Or.inr ⟨z, hz, hwz⟩)⟩

/-- Lemma 2 under the stated deleted-incidence hypothesis. -/
theorem lemma2 [Nonempty W] (_coverage : CoversRemoved A S) (e f : (G).edgeSet) :
    CloseEdges e f :=
  closeEdges e f

private theorem line_edist_le_one {H : SimpleGraph V} {e f : H.edgeSet} {v : V}
    (he : v ∈ (e : Sym2 V)) (hf : v ∈ (f : Sym2 V)) :
    H.lineGraph.edist e f ≤ 1 := by
  apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
  by_cases h : e = f
  · exact Or.inr h
  · exact Or.inl (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h, v, he, hf⟩)

private theorem line_edist_le_three {H : SimpleGraph V} {e f : H.edgeSet}
    (h : CloseEdges e f) : H.lineGraph.edist e f ≤ 3 := by
  obtain ⟨u, hu, v, hv, huv | huv | ⟨z, huz, hvz⟩⟩ := h
  · subst v
    exact (line_edist_le_one hu hv).trans (by decide)
  · let g : H.edgeSet := ⟨s(u, v), H.mem_edgeSet.mpr huv⟩
    have hug : u ∈ (g : Sym2 V) := by simp [g]
    have hvg : v ∈ (g : Sym2 V) := by simp [g]
    calc
      H.lineGraph.edist e f ≤ H.lineGraph.edist e g + H.lineGraph.edist g f :=
        H.lineGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add (line_edist_le_one hu hug) (line_edist_le_one hvg hv)
      _ ≤ 3 := by decide
  · let g : H.edgeSet := ⟨s(u, z), H.mem_edgeSet.mpr huz⟩
    let k : H.edgeSet := ⟨s(v, z), H.mem_edgeSet.mpr hvz⟩
    have hug : u ∈ (g : Sym2 V) := by simp [g]
    have hzg : z ∈ (g : Sym2 V) := by simp [g]
    have hzk : z ∈ (k : Sym2 V) := by simp [k]
    have hvk : v ∈ (k : Sym2 V) := by simp [k]
    calc
      H.lineGraph.edist e f ≤ H.lineGraph.edist e g + H.lineGraph.edist g f :=
        H.lineGraph.edist_triangle
      _ ≤ H.lineGraph.edist e g + (H.lineGraph.edist g k + H.lineGraph.edist k f) :=
        add_le_add le_rfl H.lineGraph.edist_triangle
      _ ≤ 1 + (1 + 1) :=
        add_le_add (line_edist_le_one hu hug)
          (add_le_add (line_edist_le_one hzg hzk) (line_edist_le_one hvk hv))
      _ ≤ 3 := by decide

/-- The line graph of the modified incidence graph has extended diameter at most three. -/
theorem lineGraph_ediam_le_three [Nonempty W] : (G).lineGraph.ediam ≤ 3 :=
  SimpleGraph.ediam_le_of_edist_le fun e f => line_edist_le_three (closeEdges e f)

end Lemma2

#print axioms Lemma2.closeEdges
#print axioms Lemma2.lemma2
#print axioms Lemma2.lineGraph_ediam_le_three
