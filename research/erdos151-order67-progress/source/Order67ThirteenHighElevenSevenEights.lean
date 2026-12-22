import Order67ThirteenHighElevenSixEights

/-! Compatibility wrapper for the stronger six-isolates exclusion. -/

namespace Erdos151.Order67

open Finset

/-- Seven or more isolated eight-spoke highs are excluded by the stronger
rank-eleven theorem that rules out six or more. -/
theorem rank_eleven_seven_eights_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hCount : 7 ≤ (isolates G H).card) : False := by
  exact rank_eleven_six_eights_impossible c hH hAlpha (by omega)

#print axioms rank_eleven_seven_eights_impossible

end Erdos151.Order67
