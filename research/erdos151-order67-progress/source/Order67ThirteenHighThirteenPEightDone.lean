import Order67ThirteenHighThirteenPEightFive
import Order67ThirteenHighThirteenPEightSixClose

/-!
# The `(10,8)` family has at most seven members

At `|P| = 8` every maximum set selects at least five members of `P`, and at most
six.  Both cases are impossible (`P_eight_not_select_five`,
`P_eight_not_select_six`).  Hence `|P| ≠ 8`, and with `|P| ≤ 8` this gives
`|P| ≤ 7`.  Combined with `|P| ≥ 6` for nonempty `P`, only `|P| = 6` or `7`
remain.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
/-- Eight members of `P` are impossible. -/
theorem P_card_ne_eight
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅) :
    (eightTenHighs G H).card ≠ 8 := by
  classical
  intro hp8
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  obtain ⟨I0, hI0⟩ := G.exists_isNIndepSet_indepNum
  have hI0card : I0.card = 13 := by rw [hI0.card_eq, hAlpha]
  have hI0ind : G.IsIndepSet I0 := hI0.isIndepSet
  have hsel := P_eight_selected_ge_five hG hNo14 hH hLow hSpokes hAlpha hQ hp8 hI0ind hI0card
  have hsel' : 5 ≤ (I0 ∩ P).card := hsel
  have hw6 := P_eight_width_six hG hNo14 hH hLow hSpokes hAlpha hQ hp8 hI0ind hI0card
  have hle6 : (I0 ∩ P).card ≤ 6 := by
    rw [← hw6]
    exact card_le_card (inter_subset_inter_left hPsubH)
  by_cases hi6 : (I0 ∩ P).card = 6
  · have hi6' : (I0 ∩ eightTenHighs G H).card = 6 := hi6
    exact P_eight_not_select_six hG hNo14 hH hLow hSpokes hAlpha hQ hp8 hI0ind hI0card hi6'
  · have hi5 : (I0 ∩ P).card = 5 := by omega
    have hi5' : (I0 ∩ eightTenHighs G H).card = 5 := hi5
    exact P_eight_not_select_five hG hNo14 hH hLow hSpokes hAlpha hQ hp8 hI0ind hI0card hi5'

open Classical in
/-- At independence thirteen there are at most seven `(10,8)` highs. -/
theorem P_card_le_seven
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅) :
    (eightTenHighs G H).card ≤ 7 := by
  have hle : (eightTenHighs G H).card ≤ 8 :=
    P_card_le_eight hG hNo14 hH hLow hSpokes hAlpha hQ
  have hne := P_card_ne_eight hG hNo14 hH hLow hSpokes hAlpha hQ
  omega

#print axioms P_card_ne_eight
#print axioms P_card_le_seven

end Erdos151.Order67.ThirteenHighThirteen
