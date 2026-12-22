import Order67G11DoubleSaving
import Order67G11TwentyFiveGap

/-! The two local bounds and the single global count needed for the
transfer. They use the same graph, chosen links and missed pairs. -/
namespace Erdos151.Order67.G11.Double
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

structure Conditions (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (K : Nat) (m : Fin 67 → Nat) : Prop where
  total : (∑ v, m v) ≤ ∑ z, Frontier.endpointCharge (bareDegree G z)
  pure : ∀ v, m v ≠ 0 → G.degree v = 10 ∧ bareDegree G v = 10
  raw : ∀ v, (rates K).raw (G.degree v) (bareDegree G v) (highBareContacts G v) +
    increase (G.degree v) (bareDegree G v) ≤ rawSupply G X v + m v
  clip : ∀ v,
    let d := G.degree v
    let b := bareDegree G v
    let t := highBareContacts G v
    (rates K).raw d b t + ((rates K).clip d b t - (rates K).raw d b t) +
      TwentyFive.lowSlack G v ≤
      (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) + clipSlack G v

end Erdos151.Order67.G11.Double
