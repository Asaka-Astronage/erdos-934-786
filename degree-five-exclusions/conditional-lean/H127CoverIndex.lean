import H127Cover

namespace H127Edge
open H35Gadgets
abbrev Query := Sum (Bool × Nat) (Fin nuclei.size × Nat)
def queries : List Query :=
  ([false,true].flatMap fun r => (List.range (if r then 4 else 2)).map fun n => Sum.inl (r,n)) ++
  allCores.flatMap (fun i => (List.range 7).map (fun n => Sum.inr (i,n)))
abbrev NQueries := queries.length
def problem : Query → WordProblem
  | .inl (reg,_) => coreProblem reg
  | .inr (i,_) => bodyProblem (coreFrame i)
def size : Query→Nat
  | .inl (_,k) | .inr (_,k) => k
def coverCNF (i : Fin NQueries) := let q := queries.get i; wcCNF (problem q) (size q)

lemma sorted_word (xs : List Cell) : (ordered xs).Pairwise (fun x y => code x≤code y) := by
  have hh := List.pairwise_mergeSort (le:=fun (a b : Cell) => decide (code a≤code b))
    (by intro a b c; simp only [decide_eq_true_eq]; omega)
    (by intro a b; simp only [Bool.or_eq_true_iff,decide_eq_true_eq]; omega) xs
  simpa [ordered] using hh

lemma realize_query (hunsat : ∀ i : Fin NQueries, ¬∃ σ, Satisfies (coverCNF i) σ)
    {q : Query} (hq : q∈queries) {xs : List Cell} (hk : xs.length=size q)
    (h : Legal (problem q) xs) : ∃ w∈(problem q).excluded, w.Perm xs := by
  classical
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hq
  by_contra! hmiss
  apply hunsat i
  unfold coverCNF
  rw [hi]
  change ∃ σ, Satisfies (wcCNF (problem q) (size q)) σ
  rw [← hk,← (ordered_perm xs).length_eq]
  refine missing_model (h.perm (ordered_perm xs).symm) ?_ (sorted_word xs) ?_
  · rcases q with ⟨reg,n⟩ | ⟨k,n⟩
    · exact alpha_nodup_core reg
    · exact alpha_nodup_body (coreFrame k)
  · rintro w hw rfl
    exact hmiss _ hw (ordered_perm xs)

lemma covered_core (hunsat : ∀ i : Fin NQueries, ¬∃ σ, Satisfies (coverCNF i) σ)
    (p : Frame) (hlegal : Legal (coreProblem p.regular) p.edges)
    (hlen : p.edges.length < if p.regular then 4 else 2) :
    ∃ i : Fin nuclei.size, ∃ g : Motion, (coreFrame i).regular=p.regular ∧ keeps p.regular g ∧
      p.edges.Perm ((coreFrame i).edges.map (ren g)) := by
  have hm : Sum.inl (p.regular,p.edges.length)∈queries := List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨p.regular,by cases p.regular <;> simp,List.mem_map.mpr ⟨_,List.mem_range.mpr hlen,rfl⟩⟩)
  obtain ⟨w,hw,hp⟩ := realize_query hunsat hm rfl hlegal
  obtain ⟨i,g,hr,hg,hw'⟩ := core_word hw
  exact ⟨i,g,hr,hg,hp.symm.trans hw'⟩

lemma covered_body (hunsat : ∀ i : Fin NQueries, ¬∃ σ, Satisfies (coverCNF i) σ)
    (k : Fin nuclei.size) (xs : List Cell) (hlegal : Legal (bodyProblem (coreFrame k)) xs) (hlen : xs.length≤6) :
    ∃ i : Fin NFrames, ∃ g : Motion, (entry i).regular=(coreFrame k).regular ∧ keeps (coreFrame k).regular g ∧
      (coreFrame k).edges.Perm ((entry i).edges.map (ren g)) ∧ xs.Perm ((entry i).special.map (ren g)) := by
  have hm : Sum.inr (k,xs.length)∈queries := List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨k,List.mem_finRange _,List.mem_map.mpr ⟨_,List.mem_range.mpr (by omega),rfl⟩⟩)
  obtain ⟨w,hw,hp⟩ := realize_query hunsat hm rfl hlegal
  obtain ⟨i,g,hr,hg,he,hw'⟩ := body_word hw
  exact ⟨i,g,hr,hg,he,hp.symm.trans hw'⟩

end H127Edge
#print axioms H127Edge.covered_body
