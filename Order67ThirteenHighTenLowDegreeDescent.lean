import Order67ThirteenHighTenJointProbe
import Order67ThirteenHighTenLowDegreeFinalSpokes

/-! Consume the two retained-neighbour exclusions on a genuine grade-eight probe. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open scoped Classical

theorem grade_seven_cap_of_retained_root_exclusions {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 8)
    (hNine : ∀ (J : Finset (Fin 67)), G.IsIndepSet J → OrdinaryLocal G J → J.card = 9 →
      ∀ x ∈ H \ J, 7 ≤ bareContacts G J x → 7 ≤ (J ∩ H).card + bareContacts G (J \ H) x → False)
    (hTen : ∀ (J : Finset (Fin 67)), G.IsIndepSet J → OrdinaryLocal G J → J.card = 10 →
      ∀ x ∈ H \ J, 6 ≤ bareContacts G J x → False) :
    ∀ x ∈ H, bareDegree G x ≤ 7 := by
  intro x hx
  by_contra! hBig
  have hEight : bareDegree G x = 8 := by
    have := hGrade x hx
    omega
  obtain ⟨J,u,hJ,hLoc,_,hxJ,hOrders,hSize,hKeep,_,_,_⟩ :=
    actual_bare_probe ctx hAlpha (show 7 ≤ bareDegree G x by omega)
  have hxOut : x ∈ H \ J := mem_sdiff.mpr ⟨hx,hxJ⟩
  rcases hOrders with hJ9 | hJ10
  · have hPart := bareContacts_partition (G := G) (I := J) (H := H) x
    have hTop : bareContacts G (J ∩ H) x ≤ (J ∩ H).card := card_filter_le _ _
    exact hNine J hJ hLoc hJ9 x hxOut (by omega) (by omega)
  · exact hTen J hJ hLoc hJ10 x hxOut (by omega)

#print axioms grade_seven_cap_of_retained_root_exclusions
end Erdos151.Order67.RankTenJoint
