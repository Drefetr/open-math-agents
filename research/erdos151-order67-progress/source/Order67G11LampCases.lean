import Order67G11LampEarly27
import Order67G11LampLate

namespace Erdos151.Order67.G11.Frontier.Transfer.Lamp
open Finset SimpleGraph Generalisation12.Luna G11 G12 G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}


theorem cases (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (small : (live G univ).card ≤ 41) (mid : poolExcess G ≤ 27) :
    let t := (live G univ).card
    let u := (densePool G univ).card
    let e := poolExcess G
    let d := poolShortfall G
    let w := Flow.afterLeaves X
    ((t ≤ 31 ∧ e ≤ 21 ∨ e ≤ 19) →
      3*1278 ≤ w ∨ 8*(t-u) ≤ ∑ v ∈ live G univ, coldWeight (G.degree v) (bareDegree G v)) ∧
    (t ≤ 30 → 3*1268 ≤ w ∨ 8*(t-u) ≤ t + 8*(dark G).card) ∧
    (31 ≤ t → 8*(Fork.five G).card ≤ 4*u+e ∨ 21+e ≤ u+d ∨ 3*1268 ≤ w) := by
  intro t u e d w
  refine ⟨fun h => cold h4 cap X (h.imp_right (fun low => ⟨small, low⟩)),fun h =>
    early h4 cap X h mid,?_⟩
  intro tall
  by_cases few : 8*(Fork.five G).card ≤ 4*u+e
  · exact .inl few
  right
  rcases late h4 cap X tall small mid (lt_of_not_ge few) with enough | ⟨_,fallback⟩
  · exact .inr (le_trans (by decide : 3*1268 ≤ 3*1284) enough)
  by_cases budget : 21+e ≤ u+d
  · exact .inl budget
  exact .inr (fallback (show u+d ≤ 20+e by omega))

#print axioms cases
end Erdos151.Order67.G11.Frontier.Transfer.Lamp