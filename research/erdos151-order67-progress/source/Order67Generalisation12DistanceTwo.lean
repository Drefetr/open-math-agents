import Order67Generalisation12NonedgeCount
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! The marked-link distance-two bound for the G12 `C` count.

Useful marked contacts are ordered pairs at distance two inside a link.  Every
such pair is an ordered nonedge, and the ordered nonedges are exactly twice the
complement edges.  Hence

`#(distance-two ordered pairs) ≤ 2 * #Fᶜ.edgeFinset`.

Equivalently, after halving the ordered count, the useful marked contacts are
bounded by the complement-edge count `C(h,2) − m` from
`Order67Generalisation12NonedgeCount`. -/

namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordered distance-two pairs: distinct nonadjacent vertices with a common
neighbour. -/
noncomputable def distTwoPairs (F : SimpleGraph V) [DecidableRel F.Adj] : Finset (V × V) :=
  univ.filter fun p =>
    p.1 ≠ p.2 ∧ ¬ F.Adj p.1 p.2 ∧ ∃ z, F.Adj p.1 z ∧ F.Adj p.2 z

/-- The ordered nonedges. -/
noncomputable def orderedNonedges (F : SimpleGraph V) [DecidableRel F.Adj] :
    Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ ¬ F.Adj p.1 p.2

theorem distTwoPairs_subset_orderedNonedges (F : SimpleGraph V) [DecidableRel F.Adj] :
    distTwoPairs F ⊆ orderedNonedges F := by
  intro p hp
  rw [distTwoPairs, mem_filter] at hp
  rw [orderedNonedges, mem_filter]
  exact ⟨mem_univ _, hp.2.1, hp.2.2.1⟩

/-- The ordered nonedges are twice the complement edges. -/
theorem card_orderedNonedges (F : SimpleGraph V) [DecidableRel F.Adj] :
    #(orderedNonedges F) = 2 * #Fᶜ.edgeFinset := by
  classical
  have hset : orderedNonedges F =
      univ.filter fun p : V × V => Fᶜ.Adj p.1 p.2 := by
    ext p
    simp [orderedNonedges, compl_adj, ne_eq]
  rw [hset, ← SimpleGraph.two_mul_card_edgeFinset (G := Fᶜ)]

/-- Ordered distance-two pairs are at most twice the complement edges. -/
theorem card_distTwoPairs_le (F : SimpleGraph V) [DecidableRel F.Adj] :
    #(distTwoPairs F) ≤ 2 * #Fᶜ.edgeFinset := by
  classical
  rw [← card_orderedNonedges F]
  exact card_le_card (distTwoPairs_subset_orderedNonedges F)

#print axioms card_distTwoPairs_le
end Erdos151.Order67.G12
