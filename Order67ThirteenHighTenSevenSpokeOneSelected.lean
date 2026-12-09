import Order67ThirteenHighTenSixSpokeDeficit
import Order67ThirteenHighTenSevenSpokeCount

/-!
# Thirteen highs at independence ten: the one-selected seven-spoke branch

If the ten successor `K` contains exactly one seven-spoke high, then
`δ7 = Σ_{K∩H}(7 - c_s) >= 4` (the seven-spoke high contributes zero, the other
four at least one each).  Combined with the retained-cap inequality
`δ7 + markedShortage <= 8`, a shortage bound `2 * (m - 1) <= markedShortage`
(one unit for the selected high, two for each of the `m - 1` omitted seven-spoke
highs) gives `m <= 3`.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (spokeDeficit markedShortage)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- `spokeDeficit` expressed through the `7`-spoke deficit. -/
theorem thirteen_ten_spokeDeficit_eq_delta7
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7) {K : Finset (Fin 67)} :
    spokeDeficit G H K = (∑ x ∈ K ∩ H, (7 - spokes G H x)) + (K ∩ H).card := by
  change (∑ x ∈ K ∩ H, (8 - spokes G H x)) =
    (∑ x ∈ K ∩ H, (7 - spokes G H x)) + (K ∩ H).card
  have hEach (x : Fin 67) (hx : x ∈ K ∩ H) : 8 - spokes G H x = (7 - spokes G H x) + 1 := by
    have := hSpokes x (mem_inter.mp hx).2
    omega
  rw [sum_congr rfl hEach, sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_one]

#print axioms thirteen_ten_spokeDeficit_eq_delta7

open Classical in
/-- If exactly one selected high has seven spokes, then the `7`-spoke deficit is at
least four. -/
theorem thirteen_ten_one_selected_delta7_ge_four
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7) {K : Finset (Fin 67)}
    (hWidth : (K ∩ H).card = 5) {w0 : Fin 67} (hw0 : w0 ∈ K ∩ H)
    (hw07 : spokes G H w0 = 7)
    (hOnly : ∀ x ∈ K ∩ H, spokes G H x = 7 → x = w0) :
    4 ≤ ∑ x ∈ K ∩ H, (7 - spokes G H x) := by
  have hw0term : 7 - spokes G H w0 = 0 := by rw [hw07]
  rw [← sum_erase_add (K ∩ H) (fun x => 7 - spokes G H x) hw0, hw0term, add_zero]
  have hEach (x : Fin 67) (hx : x ∈ (K ∩ H).erase w0) : 1 ≤ 7 - spokes G H x := by
    have hxK : x ∈ K ∩ H := mem_of_mem_erase hx
    have hne : x ≠ w0 := ne_of_mem_erase hx
    have hle := hSpokes x (mem_inter.mp hxK).2
    have hne7 : spokes G H x ≠ 7 := fun h => hne (hOnly x hxK h)
    omega
  have h := sum_le_sum (s := (K ∩ H).erase w0) (fun x hx => hEach x hx)
  have hcard : ((K ∩ H).erase w0).card = 4 := by
    rw [card_erase_of_mem hw0, hWidth]
  simpa [hcard] using h

#print axioms thirteen_ten_one_selected_delta7_ge_four

open Classical in
/-- One-selected branch: a shortage bound `2*(m-1) <= markedShortage` and the
deficit `δ7 >= 4` force `m <= 3`. -/
theorem thirteen_ten_seven_spoke_count_le_three_of_shortage
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hDelta : 4 ≤ ∑ x ∈ K ∩ H, (7 - spokes G H x))
    (hShort : 2 * ((H.filter (fun x => spokes G H x = 7)).card - 1) ≤
      markedShortage G H K v) :
    (H.filter (fun x => spokes G H x = 7)).card ≤ 3 := by
  have hSpokes : ∀ x ∈ H, spokes G H x ≤ 7 :=
    fun x hx => ten_spokes_le_seven_of_thirteen_highs hG hNo14 hAlpha hLow hH hx
  have hCap := thirteen_ten_six_spoke_deficit_cap hG hNo14 hAlpha hLow hH hK hK10 hv hWidth hKeep
  have hEq := thirteen_ten_spokeDeficit_eq_delta7 hSpokes (K := K)
  rw [hEq, hWidth] at hCap
  omega

#print axioms thirteen_ten_seven_spoke_count_le_three_of_shortage

end

end Erdos151.Order67.ElevenHighThirteen
