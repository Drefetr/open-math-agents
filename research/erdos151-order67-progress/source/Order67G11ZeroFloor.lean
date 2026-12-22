import Order67G11ZeroLocate
import Order67G11ZeroMoney
import Order67G11ZeroOcta
import Order67G11ZeroPrism
import Order67G11ZeroHorizontal
import Order67G11PureSmall
import Order67G11TwentyFourFloor
import Order67G11CoreCharge

/-! The two strengthened contact bounds. The finite reduction is used only
on six through eight outsiders. Its two possible residual configurations
are ruled out in the original graph. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12
open scoped Classical

namespace PureAnchor
variable {G : SimpleGraph (Fin 67)} {x : Fin 67}

theorem large_defect (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 11)
    (large : 6 ≤ (Z G x).card) :
    2*(Z G x).card ≤ (∑ y ∈ S G x, m G x y) + 4 := by
  by_contra! bad
  have hi := card_Z_eleven h4 pure cap d
  obtain ⟨size,p,hz,oct|pair⟩ := ZeroCover.find_six h4 pure cap d rfl large
    (fun _ => ZeroCover.paid_entry large hi) (by omega)
  · have := octa_bound h4 pure cap d p hz oct
    omega
  · obtain ⟨major,dense,cross⟩ := prism_structure h4 pure cap d p hz pair (by omega)
    exact horizontal_count h4 pure cap d p hz (fun i j ne same => (pair i j ne same).1)
      major dense cross

theorem eleven_floor (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 11) :
    146 ≤ ∑ z ∈ outsiderSet G x, contactLambda2 G x z := by
  have num : (outsiderSet G x).card = 55 := by
    have eq : outsiderSet G x = univ \ insert x (G.neighborFinset x) := by
      ext z
      simp [outsiderSet]
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,d]
  have total : (∑ y ∈ S G x, m G x y) + (∑ y ∈ S G x, (P G x y).card) = 33 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _y ∈ S G x, r G x :=
        sum_congr rfl fun _ hy => Nat.sub_add_cancel (card_P pure cap hy)
      _ = 33 := by rw [sum_const,smul_eq_mul,card_S,r,d]
  have cost : 2*(Z G x).card ≤ (∑ y ∈ S G x, m G x y) + 4 := by
    by_cases small : (Z G x).card ≤ 5
    · exact small_defect h4 cap spare pure d small
    · exact large_defect h4 cap pure d (by omega)
  have := lambda_lower G x
  omega

#print axioms large_defect
#print axioms eleven_floor
end PureAnchor

namespace TwentyFour

theorem contact_lower (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (spare : Spare G) (v : Fin 67) :
    floor (G.degree v) (bareDegree G v) ≤
      ∑ z ∈ coverOutsiders G v, contactLambda2 G v z := by
  unfold floor
  split
  · next h =>
    rw [cover_outsiders_eq_outsiderSet]
    exact PureAnchor.eleven_floor h4 cap spare (h.1.trans h.2.symm) h.1
  · split
    · next h =>
      rw [cover_outsiders_eq_outsiderSet]
      exact PureAnchor.twelve_floor h4 cap spare (h.1.trans h.2.symm) h.1
    · exact strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl

#print axioms contact_lower
end TwentyFour
end Erdos151.Order67.G11
