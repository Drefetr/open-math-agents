import Order67TwelveHighTenInitial
import Order67ManyHighUpperGrades
import Order67ThirteenHighTenNineSixSpoke

/-!
# Thirteen highs at independence ten: the `(6,9)` retained-cap deficit bound

For the ten successor `K` of a `(6,9)` high (five highs, at least five retained low
spokes, omitting the centre), the marked budget at the centre gives

`spokeDeficit(K) + markedShortage(K) <= 13`.

Since `spokeDeficit(K) = δ7 + 5`, this is the reference's retained-cap inequality
`δ7 + markedShortage <= 8` (the cap `71 - δ7 - shortage >= 63`).
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (spokeDeficit markedShortage)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- The marked retained-cap deficit of a `(6,9)` successor is at most thirteen. -/
theorem thirteen_ten_six_spoke_deficit_cap
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hH : H.card = 13)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hWidth : (K ∩ H).card = 5)
    (hKeep : 5 ≤ bareContacts G (K \ H) v) :
    spokeDeficit G H K + markedShortage G H K v ≤ 13 := by
  classical
  let c : Erdos151.Order67.ManyHigh.Context G H :=
    ⟨hG, hNo14, by omega, hLow, fun z hz =>
      (ten_spokes_le_seven_of_thirteen_highs hG hNo14 hAlpha hLow hH hz).trans (by decide)⟩
  have hLocal : OrdinaryLocal G K :=
    ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_ten hG hNo14 hK hLocal hK10
  have hMark := c.marked_budget hK hv
  change (∑ x ∈ univ \ K, min (bareContacts G K x) 2) + bareContacts G (K \ H) v +
    spokeDeficit G H K + markedShortage G H K v ≤
    5 * K.card + 2 * H.card + (K ∩ H).card at hMark
  rw [hK10, hH, hWidth] at hMark
  have hFloor' : 63 ≤ ∑ x ∈ univ \ K, min (bareContacts G K x) 2 := hFloor
  omega

#print axioms thirteen_ten_six_spoke_deficit_cap

end

end Erdos151.Order67.ElevenHighThirteen
