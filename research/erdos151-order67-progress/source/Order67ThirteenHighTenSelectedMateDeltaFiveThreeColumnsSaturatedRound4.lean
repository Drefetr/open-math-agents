import Order67ThirteenHighTenSelectedMateDeltaFiveTwoContactsExactRound4
/-! Six high contacts saturate three capped successor columns. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H J S : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_three_capped_columns_saturated_round4
    (hS : S.card = 3)
    (hCap : ∀ t ∈ S, bareContacts G J t ≤ 2)
    (hSum : 6 ≤ ∑ t ∈ S, bareContacts G (J ∩ H) t) :
    ∀ t ∈ S, bareContacts G (J ∩ H) t = 2 ∧
      bareContacts G J t = 2 ∧ bareContacts G (J \ H) t = 0 := by
  have hEach (t : Fin 67) (ht : t ∈ S) : bareContacts G (J ∩ H) t ≤ 2 := by
    have hp := bareContacts_partition (G := G) (I := J) (H := H) t
    have hc := hCap t ht
    omega
  have hSumUpper : (∑ t ∈ S, bareContacts G (J ∩ H) t) ≤
      ∑ _t ∈ S, (2 : Nat) := Finset.sum_le_sum hEach
  have hSumEq : (∑ t ∈ S, bareContacts G (J ∩ H) t) =
      ∑ _t ∈ S, (2 : Nat) := by
    simp only [sum_const, nsmul_eq_mul, hS] at hSumUpper ⊢
    omega
  have hAll := (Finset.sum_eq_sum_iff_of_le hEach).mp hSumEq
  intro t ht
  have he := hAll t ht
  have hp := bareContacts_partition (G := G) (I := J) (H := H) t
  have hc := hCap t ht
  exact ⟨ he, by omega, by omega⟩
#print axioms thirteen_ten_three_capped_columns_saturated_round4
end
end Erdos151.Order67.ElevenHighThirteen
