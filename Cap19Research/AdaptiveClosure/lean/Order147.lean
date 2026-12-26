import Revenue
import Terminal
import Comparison19
import WitnessProject

/-! Necessary conditions at literal cap 19, order 147.
This file does not exclude all such hosts. -/
namespace Erdos151.Cap19
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive
open scoped Classical
noncomputable section
variable {G : SimpleGraph (Fin 147)}

/-- A single terminal walk satisfies all these cuts, for the intrinsic
floors and without a separate assumption on colourability or on H(147). -/
theorem necessary147 (h4 : G.CliqueFree 4) (cap : graphCap G 19) :
    ∃ k S p a, Walk G (k+1) S p a ∧ GraphColourable (restrict (markedGraph G) S) ∧
      Trace 19 19 16 G univ k ∧ Untouched 19 19 16 G k ∧ PaidTrace 19 19 16 G univ k p ∧
      19+k ≤ supportSize G ∧ 16+8*(k:ℤ) ≤ exc (J G) ∧
      payment 19 19 16 (supportSize G) k ≤ ((k:ℤ)+19)*p +
        2*(k+1:ℤ)*reserve 19 G univ + 36*exc (J G) ∧
      (∀ (R : ℕ → ℤ) (c d : ℤ), 0 ≤ c →
        (∀ y ∈ liveSet G univ, extraAt G univ y ≤ c) →
        LastFloor 19 19 16 G d →
        Scored 19 19 16 G k R →
        scorePayment 19 19 16 (supportSize G) k (exc (J G)) c d R ≤ p) := by
  have sz : OrderFloor G 19 := fun _ h => (Erdos151.Cap18.project_intrinsic16 h4 h).1
  have fl : ∀ Q, Witness G Q → 16 ≤ exc Q :=
    fun _ h => (Erdos151.Cap18.project_intrinsic16 h4 h).2
  obtain ⟨k,S,p,a,w,good,tr,cuts,paid,size,en,price⟩ :=
    adaptive_walk_untouched (by decide) (by decide) (by decide)
      h4 cap sz fl (no_colourable147 cap)
  refine ⟨k,S,p,a,w,good,tr,cuts,paid,size,en,?_,?_⟩
  · norm_num at price
    exact price
  intro R c d hc upper lower scored
  exact scored.payment_from_last (by decide) h4 sz fl hc upper lower paid

/-- Apply the terminal price to the walk supplied by necessary147.
Here B can use either payment floor, or any stronger justified bound. -/
theorem price147 (h4 : G.CliqueFree 4) (cap : graphCap G 19)
    {j P p credit} (w : Walk G j P p credit)
    (good : GraphColourable (restrict (markedGraph G) P))
    {B r t u v : ℤ} (paid : B ≤ p) (z : ℤ) (hr : 0 ≤ r+t) (ht : 0 ≤ t)
    (lines : ∀ d : ℕ, d ≤ 19 →
      max (u-r*d) (v-(r+2*t)*d) ≤
        2*((d:ℤ)*d + flo18 (147-j-d-1)) - ((147-j:ℕ):ℤ)*d) :
    2*((147-(supportSize G:ℤ))*u + ((supportSize G:ℤ)-j)*v) + (r+t)*B +
      t*(16*j + 2*barePrice G j z) ≤
      r*graphWidth G + 2*t*loadOn G univ (activeSet G) := by
  have bound := signed_terminal h4 cap w good floor18 z hr ht lines
  norm_num at bound
  linarith only [bound,mul_le_mul_of_nonneg_left paid hr]

/-- The (83,29) regression. Only three row bounds are used. -/
theorem exclude83 (cuts : Untouched 19 19 16 G 29)
    (size : supportSize G = 83) (en : exc (J G) = 280)
    (rows : ∀ y ∈ liveSet G univ,
      11 ≤ into (markedGraph G) (liveSet G univ) y ∧
      into (bare G) (liveSet G univ) y ≤ 2 ∧
      49 ≤ 3*into (markedGraph G) (liveSet G univ) y + 2*into (bare G) univ y) :
    False := by
  have hit := cuts.uniform (r := 3) (t := 7) (w := 11) (a := 2)
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num; exact rows) (by rw [size,en]; decide)
  rw [size,en] at hit
  norm_num at hit

/-- A weighted price strictly above 36 suffices for the (57,19) regression. -/
theorem exclude57 (cuts : Untouched 19 19 16 G 19)
    (size : supportSize G = 57) (en : exc (J G) = 200)
    (price : 36 < touchPrice 19 G 4 (-7) true) : False := by
  have cost : prefixCost 19 16 57 19 5 4 = 36 := by decide
  have hit := cuts 4 (-7) 5 true (by decide) (by decide) (by decide) (by decide)
  rw [size, en, cost] at hit
  omega

#print axioms necessary147
#print axioms price147
#print axioms exclude83
#print axioms exclude57
end
end Erdos151.Cap19
