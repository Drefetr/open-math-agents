import Order67ThirteenHighTwelveNoEightCrossingFinish

/-! Original-graph caller for the rank-twelve coexistence exclusion. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_original_grade_at_most_nine_of_nine_seven
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    (∀ t ∈ H, spokes G H t ≤ 7) →
    (∃ v ∈ H, bareDegree G v = 9 ∧ spokes G H v = 7) →
    ∀ p ∈ H, bareDegree G p ≤ 9 := by
  intro H hSp hA p hpH
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _, h⟩)
  have ctx : ManyHigh.Context G H :=
    ⟨hG, hNo14, by omega, hLow, fun v hv => (hSp v hv).trans (by decide)⟩
  obtain ⟨v, hvH, hv9, hv7⟩ := hA
  have hpCap := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hpH
  by_contra! h
  exact rank_twelve_no_eight_a_grade_ten_impossible ctx hH hAlpha hSp hpH (by omega) hvH hv9 hv7

#print axioms rank_twelve_no_eight_original_grade_at_most_nine_of_nine_seven
end Erdos151.Order67
