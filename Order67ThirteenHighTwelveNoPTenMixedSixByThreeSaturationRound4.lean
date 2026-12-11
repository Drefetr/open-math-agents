import Order67ThirteenHighTwelveNoPTenMixedLowThreeLeavesRound4
/-! Six covered highs saturate the two contacts of each of three discarded lows. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open Classical in
theorem rank_twelve_no_p_ten_mixed_six_by_three_saturation_round4
    {G : SimpleGraph (Fin 67)} {Q D : Finset (Fin 67)}
    (hQ6 : Q.card = 6) (hD3 : D.card = 3)
    (hMeet : ∀ q ∈ Q, 1 ≤ bareContacts G D q)
    (hCap : ∀ l ∈ D, bareContacts G Q l ≤ 2) :
    (∀ l ∈ D, bareContacts G Q l = 2) ∧
      (∀ q ∈ Q, bareContacts G D q = 1) := by
  have hLower : 6 ≤ ∑ q ∈ Q, bareContacts G D q := by
    have hh := sum_le_sum hMeet
    simpa [hQ6] using hh
  have hUpper : (∑ l ∈ D, bareContacts G Q l) ≤ 6 := by
    have hh := sum_le_sum hCap
    simpa [hD3] using hh
  have hCross : (∑ q ∈ Q, bareContacts G D q) = ∑ l ∈ D, bareContacts G Q l := sum_bareContacts_comm Q D
  have hEqL : (∑ l ∈ D, bareContacts G Q l) = ∑ _l ∈ D, (2 : Nat) := by
    simp only [sum_const,nsmul_eq_mul,hD3]
    omega
  have hEqQ : (∑ _q ∈ Q, (1 : Nat)) = ∑ q ∈ Q, bareContacts G D q := by
    simp only [sum_const,nsmul_eq_mul,hQ6]
    omega
  refine ⟨ (sum_eq_sum_iff_of_le hCap).mp hEqL,?_⟩
  intro q hq
  exact ((sum_eq_sum_iff_of_le hMeet).mp hEqQ q hq).symm
#print axioms rank_twelve_no_p_ten_mixed_six_by_three_saturation_round4
end Erdos151.Order67
