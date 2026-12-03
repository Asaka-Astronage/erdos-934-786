import H127Twin

namespace H127Twin
def codes : List (Nat × Nat × Nat) :=
  [0,2].flatMap fun low => (List.range 5).flatMap fun k => (List.range (5-k)).map fun r => (k,r,low)
abbrev Size := codes.length
def chart (i : Fin Size) := let (k,r,l) := codes[i]; make k r l
def indexed (i : Fin Size) := cnf (chart i)

example : Size=30 := by decide +kernel

theorem allCharts {k r l : Nat} (h : k+r≤4) (hl : l=0 ∨ l=2) :
    ∃ i : Fin Size, chart i=make k r l := by
  have hmem : (k,r,l) ∈ codes := List.mem_flatMap.mpr ⟨l,by simpa using hl,
    List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),List.mem_map.mpr
      ⟨r,List.mem_range.mpr (by omega),rfl⟩⟩⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
  refine ⟨i,?_⟩
  unfold chart
  change (let (a,b,c) := codes.get i; make a b c) = _
  rw [hi]

end H127Twin
