import order67_lean.hall27.Sum

/-! Public transfer. The lower edge hypothesis is needed only for the
two consequences. No histogram, witness or high-count premise enters the cut. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

variable {G : Host} {S : Set67}

theorem local_bound (tab : GroupTable) (h : Local27 G S) :
    269*(markedPairs G S - 216) + 257*barePairs G S + 185*shortfall G S ≤ 10623 :=
  hall_of_floors h (private_floor tab h)

theorem hall_of_table (tab : GroupTable) (G : Host) : Exterior41.Hall27 G :=
  fun _ h _ => local_bound tab h

noncomputable def bareEdges (G : Host) (S : Set67) : Int :=
  edges (cut G S) - edges (inherited G S)

theorem twice_bare (G : Host) (S : Set67) : barePairs G S = 2 * bareEdges G S := by
  unfold barePairs markedPairs bareEdges
  rw [twice_edges,twice_edges]
  omega

theorem unordered_iff (G : Host) (S : Set67) :
    (269*(markedPairs G S - 216) + 257*barePairs G S + 185*shortfall G S ≤ 10623) ↔
    (269*(2*edges (inherited G S) - 216) + 514*bareEdges G S + 185*shortfall G S ≤ 10623) := by
  unfold markedPairs
  rw [twice_edges,twice_bare]
  omega

theorem consequences (hall : Exterior41.Hall27 G) (h : Local27 G S)
    (many : 125 ≤ edges (inherited G S)) :
    bareEdges G S ≤ 2 ∧ barePairs G S ≤ 4 ∧ mass G (complement S) S ≤ 101 := by
  have cutPrice := (unordered_iff G S).mp (hall S h many)
  have := twice_bare G S
  have := short_nonneg h.four h.cap S
  have := bare_nonneg G S
  have m : markedPairs G S = 2 * edges (inherited G S) := twice_edges _
  have split := cross_mass G S
  rw [h.size] at split
  omega

end Erdos151.Order67.LocalHall
