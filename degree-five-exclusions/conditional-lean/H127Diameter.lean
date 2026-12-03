import H127EdgeFits
open Finset SimpleGraph
open scoped BigOperators
open private H35c.mem_nbr H35c.nbr H35c.cross H35c.deficit H35c.count_active H35c.second_card_le_cross
  H35c.outer_degree H35c.outer_neighbor H35c.directions H35c.directions_cover H35c.outer from H35_131c
namespace H127
open H127Number H127Edge H127SAT
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable (C : EdgeCase G true)
include C
lemma regular_budget {u : V} (hu : u∈live G) : (∑ x∈U G u,pathLoss G u x)+7*repeatsAt G u≤31 := by
  have deg (v : V) (hv : v∈live G) := (budgets130 G C.far C.deg C.edges C.size hv).1
  have d0 (s : Finset V) (h : s⊆live G) : deficitOn G s=0 := sum_eq_zero fun x hx => by simp [deg x (h hx)]
  have d := budgets130 G C.far C.deg C.edges C.size hu
  have a : (A G u).card=5 := d.1
  have fs := firstSlots G C.deg u
  rw [a,d.2.1,d0 _ (first_live G u)] at fs
  have dh := internalDegreeSums G C.deg u
  have db := secondDegreeSums G C.deg u
  rw [d0 _ (outer_live G u)] at dh
  rw [d0 _ (second_live G u)] at db
  have size := H35c.count_active G hu
  change (live G).card=1+(A G u).card+(B G u).card+(U G u).card at size
  rw [C.size,a] at size
  norm_num at size
  have le : (B G u).card≤arcs G (B G u) (A G u) := H35c.second_card_le_cross G u
  have bound := path_budget G C.far C.deg u (fun x hx => deg x (outer_live G u hx))
  rw [a] at bound
  unfold repeatsAt at *
  omega

/-- Every exterior vertex is reached at distance three. -/
theorem positive_parent {u x : V} (hu : u∈live G) (hx : x∈U G u) : 0<parents G u x := by
  by_contra! hn
  have hp : nb G (B G u) x=∅ := card_eq_zero.mp (by omega : parents G u x=0)
  have xdirs : dirs G u x=∅ := by change (nb G (B G u) x).biUnion _=_; simp [hp]
  have costx : pathLoss G u x=6 := by simp [pathLoss,extraPaths,hp,directionCount,xdirs]
  let ns := G.neighborFinset x
  have sub : ns⊆U G u := by
    intro y hy
    have ha := (G.mem_neighborFinset x y).mp hy
    rcases H35c.outer_neighbor G hx ha with hy|hy
    · have hn := (H35c.mem_nbr G).mpr ⟨hy,ha⟩
      change y∈nb G (B G u) x at hn
      rw [hp] at hn; simpa using hn
    · exact hy
  have deg (v : V) (hv : v∈live G) := (budgets130 G C.far C.deg C.edges C.size hv).1
  have d5 : ns.card=5 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact deg x (outer_live G u hx)
  have a5 : (A G u).card=5 := deg u hu
  have each (y : V) (hy : y∈ns) : 6≤pathLoss G u y+extraPaths G u y := by
    have ho := sub hy
    have hd := H35c.directions_cover G C.far hx ho ((G.mem_neighborFinset x y).mp hy)
    change dirs G u x ∪ dirs G u y=A G u at hd
    rw [xdirs,empty_union] at hd
    have dims : directionCount G u y=5 := (congrArg Finset.card hd).trans a5
    have hlen : directionCount G u y≤parents G u y+extraPaths G u y := (path_count G u y) ▸ card_biUnion_le
    have hg := H35c.outer_degree G ho
    change parents G u y+inside G u y=G.degree y at hg
    rw [deg y (outer_live G u ho)] at hg
    have hc := path_loss_eq G C.deg ho (deg y (outer_live G u ho))
    rw [dims] at hc hlen
    omega
  have totals := sum_le_sum (s:=ns) each
  rw [sum_const,d5,sum_add_distrib] at totals
  change 30≤_ at totals
  have dis : x∉ns := by simp [ns]
  have sum_cost := sum_le_sum_of_subset (f:=fun y => pathLoss G u y) (insert_subset hx sub)
  rw [sum_insert dis,costx] at sum_cost
  have sum_q := sum_le_sum_of_subset (f:=extraPaths G u) sub
  have q := extra_total G C.deg u
  have cap := regular_budget C hu
  omega

end H127
#print axioms H127.positive_parent
