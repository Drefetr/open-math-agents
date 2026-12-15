import Order67G11TopCheck
import Order67G11CoreCharge
import Order67Generalisation12SharedRoot

/-! Transfer both clipped graph counts to the local score functions.
Only the all-vertex count uses the lower bound on the chosen link size. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)

private theorem clip_cost_sum :
    contactW2 G = ∑ v, clipCost (bareDegree G v) (highBareContacts G v) := by
  rw [contactW2_eq_scan,mul_sum]
  rfl

private theorem all_cost_bound :
    contactAllBudget2 G (fun v => (X v).link) ≤
      ∑ v, allCost (G.degree v) (bareDegree G v) (X v).low := by
  unfold contactAllBudget2
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  have part := original_partition G v
  have he : G.degree v - bareDegree G v = (markedNbrs G v).card := by omega
  simp only [allCost,he,Nat.choose_two_right]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.sub_le_sub_left (X v).lower _) _)

private theorem high_cost_sum :
    contactHighBudget2 G 13 =
      ∑ v, highCost (G.degree v) (bareDegree G v) (highBareContacts G v) := by
  have he (v : Fin 67) : G.degree v - bareDegree G v = (markedNbrs G v).card := by
    have := original_partition G v
    omega
  unfold contactHighBudget2 highCost
  simp only [he,← mul_sum,sum_add_distrib,← sum_filter]
  rfl

theorem clipped_lower_of_floor
    (hd : ∀ v, G.degree v ≤ 13)
    (hL : ∀ v, strongContactFloor (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x) :
    (-(4 * (contactPairBudget G : Int)) ≤
      ∑ v, allContact (G.degree v) (bareDegree G v) (highBareContacts G v) (X v).low) ∧
    (-(4 * (contactPairBudget G : Int)) ≤
      ∑ v, highContact (G.degree v) (bareDegree G v) (highBareContacts G v)) := by
  obtain ⟨all,high⟩ := doubled_contact_score_bounds G 13 hd (fun v => (X v).link)
    (fun v => (X v).tri.comap (X v).iso.toCopy.isContained) (fun v => (X v).extendsG)
    (fun v => strongContactFloor (G.degree v) (bareDegree G v)) hL
  rw [clip_cost_sum] at all high
  rw [high_cost_sum] at high
  constructor
  · have bound := all_cost_bound G X
    simp only [allContact,Int.ofNat_eq_natCast,sum_sub_distrib,← Nat.cast_sum]
    omega
  · simp only [highContact,Int.ofNat_eq_natCast,sum_sub_distrib,← Nat.cast_sum,← sum_filter]
    exact high

theorem clipped_lower (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13) :
    (-(4 * (contactPairBudget G : Int)) ≤
      ∑ v, allContact (G.degree v) (bareDegree G v) (highBareContacts G v) (X v).low) ∧
    (-(4 * (contactPairBudget G : Int)) ≤
      ∑ v, highContact (G.degree v) (bareDegree G v) (highBareContacts G v)) := by
  exact clipped_lower_of_floor G X
    (fun v => by simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v))
    (fun v => strongContactFloor_le_lambdaSum G v h4 cap)

#print axioms clipped_lower_of_floor
#print axioms clipped_lower

end Erdos151.Order67.G11
