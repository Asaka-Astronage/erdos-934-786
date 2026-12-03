import H35DemandDefs

/-! Number-free graph obligations. A class-pair count is a count of actual
edges; a count with an anchored endpoint holds for every vertex of that color. -/
namespace H35Label
open H35 H35SAT H35Recipe Finset SimpleGraph
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Side.points (tag : V → Nat) (anchor : Nat → V) : Side → Finset V
  | .atName i => {anchor i}
  | .colors ts => (active G).filter fun v => tag v ∈ ts

structure LocalModel (k : Fin 50) (tag : V → Nat) : Prop where
  population : ∀ c, Fintype.card {i : Fin 54 // coordName (rootRecipe k) i.val=c} =
    Fintype.card {v : ↥(active G) // tag v.val=c}
  fixed : ∀ x ∈ active G, ∀ y ∈ active G,
    match betweenClass (rootRecipe k) (tag x) (tag y) with
    | .absent => ¬G.Adj x y | .present => G.Adj x y | .optional => True
  number : ∀ d ∈ demands (rootRecipe k), ∀ anchor : Nat → V,
    (∀ i < 54, anchor i ∈ active G ∧ tag (anchor i)=coordName (rootRecipe k) i) →
    cross G (d.left.points G tag anchor) (d.right.points G tag anchor)=d.n

end
end H35Label
