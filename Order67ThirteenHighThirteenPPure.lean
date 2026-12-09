import Order67ThirteenHighThirteenPSevenLow
import Order67NormalForm

/-!
# Purity on `P`

The top-level branch supplies `PureAt G u` for every vertex of bare degree at least
nine.  Every `(10,8)` high qualifies, so on `P` the ordinary and bare graphs
coincide.  This lets the independence/component analysis be carried out in the
bare graph, where the degree bound `≤ 2` and the internal-contact counts live.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem P_pure
    (hPure : ∀ u, 9 ≤ bareDegree G u → PureAt G u)
    {u : Fin 67} (hu : u ∈ eightTenHighs G H) :
    PureAt G u := by
  apply hPure u
  have hb : bareDegree G u = 10 := (mem_filter.mp hu).2.2
  omega

/-- On `P` adjacency is exactly bare adjacency. -/
theorem P_adj_iff_bare
    (hPure : ∀ u, 9 ≤ bareDegree G u → PureAt G u)
    {u v : Fin 67} (hu : u ∈ eightTenHighs G H) :
    G.Adj u v ↔ Bare G u v := by
  constructor
  · intro h
    exact P_pure hPure hu v h
  · intro h
    exact h.1

open Classical in
/-- An independent set in the bare sense on `P` is ordinarily independent. -/
theorem P_isIndepSet_of_bare
    (hPure : ∀ u, 9 ≤ bareDegree G u → PureAt G u)
    {J : Finset (Fin 67)} (hJsub : J ⊆ eightTenHighs G H)
    (hJ : ∀ u ∈ J, ∀ v ∈ J, u ≠ v → ¬ Bare G u v) :
    G.IsIndepSet J := by
  intro u hu v hv huv hadj
  exact hJ u (by simpa using hu) v (by simpa using hv) huv
    ((P_adj_iff_bare hPure (hJsub (by simpa using hu))).mp hadj)

#print axioms P_pure
#print axioms P_adj_iff_bare
#print axioms P_isIndepSet_of_bare

end Erdos151.Order67.ThirteenHighThirteen
