import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Card

/-! Ambient bare edges and their degrees. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- All common-neighbor witnesses are taken in the ambient graph `G`. -/
def Bare {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  G.Adj u v ∧ ¬ ∃ w, G.Adj w u ∧ G.Adj w v

/-- The number of ambient bare edges incident to a vertex. -/
noncomputable def bareDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (univ.filter (Bare G v)).card

end Erdos151.Order67
