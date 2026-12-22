import Order67G11TwentyFiveFloor
import Order67G11ZeroFloor
import Order67G11TenRootClip
import Order67G11ElevenRootSmall
import Order67G11ElevenRootSix
import Order67G11TwelveClip

/-! The two contact inequalities hold at the same vertex, with the same
outsiders and the same inherited bare-neighbour count. -/
namespace Erdos151.Order67.G11.TwentyFive
open Finset SimpleGraph G12 PureAnchor
open scoped Classical

theorem contact_lower (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ U, Erdos151.Order67.Safe G U → U.card ≤ 13) (spare : Spare G)
    (hc : Erdos151.Order67.highCount G = 25) (v : Fin 67) :
    floor (G.degree v) (bareDegree G v) (highBareContacts G v) ≤
      (∑ z ∈ coverOutsiders G v, contactLambda2 G v z) ∧
    clipped (G.degree v) (bareDegree G v) (highBareContacts G v) ≤
      (∑ z ∈ coverOutsiders G v, contactLambda2 G v z) + clipSlack G v := by
  have old := TwentyFour.contact_lower G h4 cap spare v
  rw [cover_outsiders_eq_outsiderSet] at old ⊢
  have raw : floor (G.degree v) (bareDegree G v) (highBareContacts G v) ≤
      ∑ z ∈ outsiderSet G v, contactLambda2 G v z := by
    unfold floor
    split
    · next h =>
      split
      · next t => exact Ten.pure_ten_four h4 cap spare (h.1.trans h.2.symm) h.1 t
      · exact Ten.pure_ten h4 cap spare (h.1.trans h.2.symm) h.1
    · exact old
  refine ⟨raw,?_⟩
  unfold clipped
  split
  · next h =>
    exact Ten.pure_ten_clipped h4 cap spare (h.1.trans h.2.1.symm) h.1 hc.ge h.2.2
  split
  · next h =>
    have pure := h.1.trans h.2.1.symm
    by_cases small : (Z G v).card ≤ 5
    · exact Eleven.small_clipped h4 cap spare pure h.1 h.2.2 small
    · exact (Eleven.large_contact h4 cap spare pure h.1 (by omega)).trans (Nat.le_add_right _ _)
  split
  · next h => exact TwelveClip.twelve_clipped h4 cap spare (h.1.trans h.2.symm) h.1
  exact raw.trans (Nat.le_add_right _ _)

#print axioms contact_lower
end Erdos151.Order67.G11.TwentyFive
