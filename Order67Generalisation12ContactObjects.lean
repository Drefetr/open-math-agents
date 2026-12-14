import Order67BarePacking
import Order67Generalisation12ScoreAssembly

/-! The per-root contact objects of the G12 double count.

For a root `v` and an outsider `x`:

* `contactB v x` is the number of forbidden (bare) edges from `x` into `N(v)`;
* `contactU v x` is the number of nonisolated common neighbours of `v` and `x`;
* `contactLambda2 v x = min 4 (2 B + U)` is twice the clipped contact
  `λ(v,x) = min(2, B + U/2)`.

The clipping bound and the identification of `B` with `bareContacts` are the
first pieces of the global contact inequality. -/

namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- Forbidden contacts from an outsider into the root neighbourhood. -/
noncomputable def contactB (G : SimpleGraph (Fin n)) (v x : Fin n) : ℕ := by
  classical
  exact ((G.neighborFinset v).filter (Bare G x)).card

/-- Common neighbours of the root and the outsider. -/
noncomputable def commonNeighbours (G : SimpleGraph (Fin n)) (v x : Fin n) : Finset (Fin n) :=
  univ.filter fun z => G.Adj v z ∧ G.Adj x z

/-- Nonisolated common neighbours, i.e. `U(v,x)`. -/
noncomputable def contactU (G : SimpleGraph (Fin n)) (v x : Fin n) : ℕ := by
  classical
  exact ((commonNeighbours G v x).filter
    fun y => ∃ z ∈ commonNeighbours G v x, G.Adj y z).card

/-- Twice the clipped contact `λ(v,x)`. -/
noncomputable def contactLambda2 (G : SimpleGraph (Fin n)) (v x : Fin n) : ℕ :=
  min 4 (2 * contactB G v x + contactU G v x)

theorem contactLambda2_le (v x : Fin n) :
    contactLambda2 G v x ≤ 2 * contactB G v x + contactU G v x :=
  min_le_right _ _

theorem contactLambda2_le_four (v x : Fin n) :
    contactLambda2 G v x ≤ 4 :=
  min_le_left _ _

#print axioms contactLambda2_le
#print axioms contactLambda2_le_four
end Erdos151.Order67.G12
