import Order67TwelveHighUpperEightStars
import Order67LowBareConcentration

/-! The twelve-high independence-thirteen case and the large-eight boundary at rank twelve. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.thirteen_impossible (c : Context G H) (hAlpha : G.indepNum = 13) : False := by
  let A := eightSpokeHighs G H
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hI13 := hI.card_eq.trans hAlpha
  have hSelected := c.thirteen_has_six_eight_spokes hI.isIndepSet hI13
  rw [selected_eight_spoke_highs] at hSelected
  have hSix : 6 ≤ A.card := hSelected.trans (card_le_card inter_subset_right)
  by_cases hNine : 9 ≤ A.card
  · exact c.impossible_of_nine_or_more_eights hNine
  · have hEight : A.card ≤ 8 := by omega
    by_cases hSeven : A.card ≤ 7
    · exact c.impossible_of_isolated_six_to_eight
        (c.six_or_seven_eights_isolated hSix hSeven) hSix hEight
    · have hA8 : A.card = 8 := by omega
      by_cases hCross : ∃ u ∈ A, ∃ v ∈ H \ A, G.Adj u v
      · obtain ⟨u, hu, v, hv, huv⟩ := hCross
        exact c.impossible_of_eight_eights_with_cross_edge hAlpha hA8 hu hv huv
      · have hIso : EightSpokesIsolated G H := c.eight_eights_isolated_of_no_cross_edge hA8
          (fun u hu v hv huv => hCross ⟨u, hu, v, hv, huv⟩)
        exact c.impossible_of_isolated_six_to_eight hIso hSix hEight

open Classical in
theorem Context.eight_spokes_count_le_eight (c : Context G H) : (eightSpokeHighs G H).card ≤ 8 := by
  by_contra! hNine
  exact c.impossible_of_nine_or_more_eights hNine

theorem Context.impossible_of_six_or_seven_eights (c : Context G H)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) (hSeven : (eightSpokeHighs G H).card ≤ 7) : False :=
  c.impossible_of_isolated_six_to_eight (c.six_or_seven_eights_isolated hSix hSeven)
    hSix (hSeven.trans (by decide))

end Erdos151.Order67.TwelveHighUpper

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem safe_fourteen_of_twelve_highs_of_independence_thirteen {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 12) (hAlpha : G.indepNum = 13) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hSafe⟩
  let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
  have hH12 : H.card = 12 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ v, hLarge⟩)
  let c : TwelveHighUpper.Context G H :=
    ⟨⟨hG, hNo14, hH12.le.trans (by decide), hLow,
      fun v _ => bare_low_spokes_le_eight hG hNo14 hLow v⟩, hH12, hAlpha.le⟩
  exact c.thirteen_impossible hAlpha

theorem transversal_le_53_of_twelve_highs_of_independence_thirteen {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 12) (hAlpha : G.indepNum = 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_twelve_highs_of_independence_thirteen hG hHigh hAlpha)

open Classical in
theorem safe_fourteen_of_twelve_highs_of_independence_twelve_of_nine_eight_spoke_highs
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 12)
    (hAlpha : G.indepNum = 12)
    (hNine : 9 ≤ (TwelveHighUpper.eightSpokeHighs G (univ.filter fun v => 6 ≤ bareDegree G v)).card) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hSafe⟩
  let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
  have hH12 : H.card = 12 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ v, hLarge⟩)
  have hAlphaUpper : G.indepNum ≤ 13 := by omega
  let c : TwelveHighUpper.Context G H :=
    ⟨⟨hG, hNo14, hH12.le.trans (by decide), hLow,
      fun v _ => bare_low_spokes_le_eight hG hNo14 hLow v⟩, hH12, hAlphaUpper⟩
  exact c.impossible_of_nine_or_more_eights hNine

open Classical in
theorem safe_fourteen_of_twelve_highs_of_independence_twelve_of_six_or_seven_eight_spoke_highs
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 12)
    (hAlpha : G.indepNum = 12)
    (hSix : 6 ≤ (TwelveHighUpper.eightSpokeHighs G (univ.filter fun v => 6 ≤ bareDegree G v)).card)
    (hSeven : (TwelveHighUpper.eightSpokeHighs G (univ.filter fun v => 6 ≤ bareDegree G v)).card ≤ 7) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hSafe⟩
  let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
  have hH12 : H.card = 12 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ v, hLarge⟩)
  have hAlphaUpper : G.indepNum ≤ 13 := by omega
  let c : TwelveHighUpper.Context G H :=
    ⟨⟨hG, hNo14, hH12.le.trans (by decide), hLow,
      fun v _ => bare_low_spokes_le_eight hG hNo14 hLow v⟩, hH12, hAlphaUpper⟩
  exact c.impossible_of_six_or_seven_eights hSix hSeven

#print axioms transversal_le_53_of_twelve_highs_of_independence_thirteen
#print axioms safe_fourteen_of_twelve_highs_of_independence_twelve_of_nine_eight_spoke_highs
#print axioms safe_fourteen_of_twelve_highs_of_independence_twelve_of_six_or_seven_eight_spoke_highs

end Erdos151.Order67
