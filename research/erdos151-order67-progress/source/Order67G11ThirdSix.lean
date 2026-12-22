import Order67G11ThirdChoice
import Order67G11ThirdColour

namespace Erdos151.Order67.G11.Frontier.Transfer
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11 G12 G11Core Pair
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

private theorem closed_after {x : Fin 67} (h4 : G.CliqueFree 4) (hx : x ∈ live G univ)
    (tiny : poolExcess G ≤ 15) : live G (univ.erase x) = ∅ := by
  by_contra! bad
  have low := (live_minimum_eight bad).2
  have drop := live_drop_eight h4 hx
  have := excess_le_pool G
  dsimp only at drop
  split at drop <;> omega

set_option maxRecDepth 32000 in
theorem square_book_seven (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (hc : Erdos151.Order67.highCount G = 26)
    (x7 : (Band.heavySet G).card ≤ 7) (ne : (live G univ).Nonempty)
    (tiny : poolExcess G ≤ 15) :
    306390 + 30*(∑ v, psi (G.degree v) (bareDegree G v)) ≤ 80*Flow.afterLeaves X +
      120*poolExcess G + 96*(densePool G univ).card + 135*poolShortfall G := by
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  obtain ⟨x,hx,price,fee⟩ := Third.choose h4 cap X x7 ne
  let R := (univ : Finset (Fin 67)).erase x
  have keep : highSet G ⊆ R := Surge.high_kept hd (subset_univ _) hx
  have sub : quiet G ⊆ R := Surge.quiet_kept (subset_univ _) hx
  obtain ⟨E,δ,fit,cut,paid⟩ := Third.comparison G R keep (Surge.bare_bound hd) cap sub
    (good_of_live_empty h4 (closed_after h4 hx tiny)) (Third.cost G x)
    (fun P => Third.price_at (Third.included X (fun v => stars_of_three (X v))) hd x rfl P)
  have cnt : Rᶜ.card = 1 := by simp [R]
  have low : 312 ≤ E := Surge.minimum cnt (by decide) (by decide) fit
  have width : 3*(36+4*E) + δ ≤ Flow.afterLeaves X + 12*(5-bareDegree G x) := by
    have step := Tide.price_step hx (subset_univ _)
    have init := leafWidth_univ G X
    have rb : residualBare G univ x = bareDegree G x := rfl
    rw [rb] at step
    unfold Flow.afterLeaves
    unfold R at paid
    omega
  have lo := (Surge.small_excess ne).1
  have mass : 18 ≤ poolExcess G + 2*(densePool G univ).card := by
    have := live_dense_eight G univ
    have := (live_minimum_eight ne).1
    have := excess_le_pool G
    have := dense_five ne
    omega
  rw [show R.card = 66 from Surge.order_eq cnt] at cut
  have := psi_upper hc
  by_cases small : E ≤ 315
  · have bound : squareLimit 66 E ≤ 57+32*(E-312) := by
      interval_cases E <;> decide +kernel
    omega
  omega

#print axioms square_book_seven
end Erdos151.Order67.G11.Frontier.Transfer
