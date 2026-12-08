import Order67ManyHighUpperGrades
import Order67AtMostFiveHighTen
import Order67LowBareConcentration

/-!
# Thirteen highs at ordinary independence ten: initial structure

This starts the middle branch `h = 13`, `alpha(G) = 10`.  The independent bare
neighbourhood bounds the bare degree by ten, the concentration bound bounds the
low bare spokes by eight, and the local ten-anchor floor is `63`.  The unmarked
upper-grade budget then gives the retained effective cap
`effective + spokeDeficit <= 76 + |I ∩ H|` for every maximum ten-set.
-/

namespace Erdos151.Order67.ThirteenHighTen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
/-- At ordinary independence ten every bare degree is at most ten. -/
theorem thirteen_ten_bare_degree_le_ten (hAlpha : G.indepNum = 10) (v : Fin 67) :
    bareDegree G v ≤ 10 := by
  have h := Erdos151.Order67.bare_degree_le_independence_number (G := G) v
  omega

#print axioms thirteen_ten_bare_degree_le_ten

open Classical in
/-- Every high has at most eight low bare spokes at thirteen highs. -/
theorem thirteen_ten_spokes_le_eight
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) (v : Fin 67) :
    spokes G H v ≤ 8 :=
  bare_low_spokes_le_eight hG hNo14 hLow v

#print axioms thirteen_ten_spokes_le_eight

open Classical in
/-- The local ten-anchor effective floor is sixty-three. -/
theorem thirteen_ten_effective_floor
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) :
    63 ≤ effective G I := by
  have hLocal := ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_ten hG hNo14 hI hLocal hI10
  simpa [effective] using hFloor

#print axioms thirteen_ten_effective_floor

open Classical in
/-- The retained effective cap for a maximum ten-set at thirteen highs:
`effective + spokeDeficit <= 76 + |I ∩ H|`. -/
theorem thirteen_ten_cap
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI10 : I.card = 10) :
    effective G I + Erdos151.Order67.ManyHigh.spokeDeficit G H I ≤
      76 + (I ∩ H).card := by
  classical
  let c : Erdos151.Order67.ManyHigh.Context G H :=
    ⟨hG, hNo14, by omega, hLow, hSpokes⟩
  have hbudget := c.unmarked_budget hI
  change effective G I + Erdos151.Order67.ManyHigh.spokeDeficit G H I ≤
    5 * I.card + 2 * H.card + (I ∩ H).card at hbudget
  omega

#print axioms thirteen_ten_cap

end Erdos151.Order67.ThirteenHighTen
