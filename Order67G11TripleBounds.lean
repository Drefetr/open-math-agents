import Order67G11TripleHigh
import Order67G11TripleFlow
import Order67G11TripleSlack
import Order67G11TripleArith

/-! The ledger accepts additional lower bounds at roots of bare
degree at least nine. Raw units there use the part of the rate left
after the heavy correction. Clipped units use the full clipped rate. -/
namespace Erdos151.Order67.G11.Triple
open Finset SimpleGraph G12 Generalisation12.Luna
open Double (rates)
open scoped Classical

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)

structure Funds (m : Fin 67 → Nat) (extra boost : Boost) : Prop where
  base : Double.Conditions G X 26 m
  clip : Available G boost
  raw : ∀ v, let d := G.degree v
             let b := bareDegree G v
             let t := highBareContacts G v
             9 ≤ b → (rates 26).raw d b t + increase d b + extra d b t ≤ rawSupply G X v + 4*m v
  small : ∀ v, bareDegree G v ≤ 8 → extra (G.degree v) (bareDegree G v) (highBareContacts G v) = 0

structure CoversLow (v : Fin 67) : Prop where
  raw : strongContactFloorAt 67 13 (G.degree v) (bareDegree G v) + incoming G v ≤ rawSupply G X v
  clip : strongContactFloorAt 67 13 (G.degree v) (bareDegree G v) + lowSlack G v + debit G v +
    incoming G v ≤ clipped G X v
  choice : G.degree v = 13 → bareDegree G v < 6 →
    let ell := strongContactFloorAt 67 13 (G.degree v) (bareDegree G v)
    ell + 2 ≤ rawSupply G X v ∨ (ell+1 ≤ rawSupply G X v ∧
      ell+lowSlack G v+debit G v+1 ≤ clipped G X v) ∨ 6 ≤ outgoing G v

end Erdos151.Order67.G11.Triple
