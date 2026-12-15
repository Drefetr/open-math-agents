import Order67G11PairLimits

/-! Three sample consequences of the simultaneous degree bounds. -/
namespace Erdos151.Order67.G11.Pair
open Finset SimpleGraph
open scoped Classical
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

variable {n : Nat} (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3)
    (cap : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 13)
include ht cap

theorem odd_67 (hn : n = 67) (heavy : 84 ≤ ∑ x, (2*G.degree x-19)) :
    328 ≤ G.edgeFinset.card := by
  subst n
  exact lower_of_limit (kind := .odd) (T := 84) (by decide +kernel) G ht cap heavy

theorem square_67 (hn : n = 67) (heavy : 151 ≤ ∑ x, min ((G.degree x-9)^2) 14) :
    329 ≤ G.edgeFinset.card := by
  subst n
  exact lower_of_limit (kind := .square) (T := 151) (by decide +kernel) G ht cap heavy

theorem odd_66 (hn : n = 66) (heavy : 62 ≤ ∑ x, (2*G.degree x-19)) :
    314 ≤ G.edgeFinset.card := by
  subst n
  exact lower_of_limit (kind := .odd) (T := 62) (by decide +kernel) G ht cap heavy

#print axioms odd_67
#print axioms square_67
#print axioms odd_66
end Erdos151.Order67.G11.Pair
