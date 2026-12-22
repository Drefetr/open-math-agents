import Order67G11CoreCharge

/-! Endpoints for local repairs of the neighbourhood of a degree-thirteen vertex. -/
namespace Erdos151.Order67.G11.Three
open Finset SimpleGraph G12
open scoped Classical

structure Assignment (G : SimpleGraph (Fin 67)) (v : Fin 67)
    (ends : Fin 67 → Finset (Fin 67)) : Prop where
  sub : ∀ x ∈ coverOutsiders G v, ends x ⊆ G.neighborFinset v
  num : ∀ x ∈ coverOutsiders G v, 1 ≤ (ends x).card
  adj : ∀ x ∈ coverOutsiders G v, ∀ i ∈ ends x, G.Adj x i
  safe : ∀ x ∈ coverOutsiders G v, Safe G (insert x (G.neighborFinset v \ ends x))
  apart : ∀ x ∈ coverOutsiders G v, ∀ y ∈ coverOutsiders G v,
    (ends x ∩ ends y).Nonempty → ¬ G.Adj x y
  small : ∀ x ∈ coverOutsiders G v, 2*(ends x).card ≤ 2*contactB G v x+contactU G v x

end Erdos151.Order67.G11.Three
