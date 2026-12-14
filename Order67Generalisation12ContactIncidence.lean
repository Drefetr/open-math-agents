import Order67Generalisation12ContactObjects

/-! The markedness bridge for the G12 `contactU` incidence count.

If `y` is a common neighbour of the root `v` and the outsider `x`, and `z` is
another common neighbour adjacent to `y`, then both `v` and `x` are marked
(non-bare) neighbours of `y`: `z` is a common neighbour of `y` with each of them.

This is the fact that turns the rooted contact count into the per-vertex
distance-two count inside the marked link `H_y`. -/

namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- The marked-neighbour link of a vertex: neighbours that are not bare. -/
noncomputable def markedNbrs (G : SimpleGraph (Fin n)) (y : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun z => G.Adj y z ∧ ¬ Bare G y z

/-- A common neighbour of a vertex and two adjacent vertices is non-bare. -/
theorem not_bare_of_common {y v z : Fin n}
    (hyz : G.Adj y z) (hzv : G.Adj z v) : ¬ Bare G y v := by
  intro hb
  exact hb.2 ⟨z, hyz.symm, hzv⟩

/-- For an adjacent common-neighbour witness, both the root and the outsider are
marked neighbours of the middle vertex. -/
theorem common_witness_marked {v x y z : Fin n}
    (hy : y ∈ commonNeighbours G v x) (hz : z ∈ commonNeighbours G v x)
    (hyz : G.Adj y z) :
    v ∈ markedNbrs G y ∧ x ∈ markedNbrs G y := by
  obtain ⟨hvy, hxy⟩ := by
    simpa only [commonNeighbours, mem_filter, mem_univ, true_and] using hy
  obtain ⟨hvz, hxz⟩ := by
    simpa only [commonNeighbours, mem_filter, mem_univ, true_and] using hz
  refine ⟨?_, ?_⟩
  · simp only [markedNbrs, mem_filter, mem_univ, true_and]
    exact ⟨hvy.symm, not_bare_of_common hyz hvz.symm⟩
  · simp only [markedNbrs, mem_filter, mem_univ, true_and]
    exact ⟨hxy.symm, not_bare_of_common hyz hxz.symm⟩

/-- Every nonisolated common neighbour counted by `contactU` contributes a
marked-neighbour ordered pair of the middle vertex. -/
theorem contactU_witness_marked {v x y : Fin n}
    (hy : y ∈ commonNeighbours G v x)
    (hU : ∃ z ∈ commonNeighbours G v x, G.Adj y z) :
    v ∈ markedNbrs G y ∧ x ∈ markedNbrs G y := by
  obtain ⟨z, hz, hyz⟩ := hU
  exact common_witness_marked hy hz hyz

#print axioms not_bare_of_common
#print axioms common_witness_marked
#print axioms contactU_witness_marked
end Erdos151.Order67.G12
