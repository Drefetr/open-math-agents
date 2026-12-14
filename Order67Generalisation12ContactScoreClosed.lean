import Order67Generalisation12Order67Contacts
import Order67Generalisation12ChargeLower

/-! Close the G12 contact-score interface with the per-root charge floor. -/

namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped BigOperators Classical

/-- The safe-cap-13 hypothesis already forces every degree to be at most thirteen. -/
theorem degree_le_thirteen_of_safe_cap (G : SimpleGraph (Fin 67))
    (hG : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13) :
    ∀ y, G.degree y ≤ 13 := by
  intro y
  have h := cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG y)
  simpa using h

open Classical in
/-- Both signed doubled contact score bounds at either order-67 stage, with the
per-root floor discharged by `contactFloor_le_lambdaSum`. -/
theorem order67_contact_score_bounds_closed (G : SimpleGraph (Fin 67))
    (hG : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (F : (y : Fin 67) → SimpleGraph {v // v ∈ markedNbrs G y})
    (hT : ∀ y, (F y).CliqueFree 3)
    (hExt : ∀ y a b, G.Adj a.val b.val → (F y).Adj a b)
    (S : Stage) (hS : S = fourteenStage ∨ S = fifteenStage) :
    let L := fun v => contactFloor S (G.degree v) (bareDegree G v)
    (-(4 * (contactPairBudget G : Int)) ≤
      (contactAllBudget2 G F : Int) - (∑ v, L v) - contactW2 G) ∧
    (-(4 * (contactPairBudget G : Int)) ≤
      (contactHighBudget2 G 13 : Int) - (∑ v ∈ highSet G, L v) - contactW2 G) := by
  exact order67_contact_score_bounds G (degree_le_thirteen_of_safe_cap G hG cap)
    F hT hExt (fun v => contactFloor_le_lambdaSum G v hG cap) S hS

open Classical in
/-- The same score bounds fed into the doubled population arithmetic, for the
actual stage coefficients. -/
theorem order67_population_score_nonneg (G : SimpleGraph (Fin 67))
    (hG : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (F : (y : Fin 67) → SimpleGraph {v // v ∈ markedNbrs G y})
    (hT : ∀ y, (F y).CliqueFree 3)
    (hExt : ∀ y a b, G.Adj a.val b.val → (F y).Adj a b)
    (S : Stage) (hS : S = fourteenStage ∨ S = fifteenStage)
    (r E score : Int) (hr : 0 ≤ r) (hE : E = 0)
    (hScore : score = S.a * r +
      100 * (S.c * ((contactAllBudget2 G F : Int) -
        (∑ v, contactFloor S (G.degree v) (bareDegree G v)) - contactW2 G) +
      S.g * ((contactHighBudget2 G 13 : Int) -
        (∑ v ∈ highSet G, contactFloor S (G.degree v) (bareDegree G v)) - contactW2 G) +
      2 * S.ell * E)) :
    0 ≤ score + 400 * (S.c + S.g) * (contactPairBudget G : Int) := by
  have hbounds := order67_contact_score_bounds_closed G hG cap F hT hExt S hS
  have hC : -(4 * (contactPairBudget G : Int)) ≤
      (contactAllBudget2 G F : Int) -
        (∑ v, contactFloor S (G.degree v) (bareDegree G v)) - contactW2 G :=
    hbounds.1
  have hD : -(4 * (contactPairBudget G : Int)) ≤
      (contactHighBudget2 G 13 : Int) -
        (∑ v ∈ highSet G, contactFloor S (G.degree v) (bareDegree G v)) - contactW2 G :=
    hbounds.2
  have ha : 0 ≤ S.a := by rcases hS with rfl | rfl <;> norm_num [fourteenStage, fifteenStage]
  have hc : 0 ≤ S.c := by rcases hS with rfl | rfl <;> norm_num [fourteenStage, fifteenStage]
  have hg : 0 ≤ S.g := by rcases hS with rfl | rfl <;> norm_num [fourteenStage, fifteenStage]
  exact doubled_population_arithmetic ha hc hg hr hC hD hE hScore

#print axioms degree_le_thirteen_of_safe_cap
#print axioms order67_contact_score_bounds_closed
#print axioms order67_population_score_nonneg
end Erdos151.Order67.G12
