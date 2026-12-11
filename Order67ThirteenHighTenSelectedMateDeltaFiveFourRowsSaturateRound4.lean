import Order67ThirteenHighTenSelectedMateDeltaFiveThreeColumnsSaturatedRound4
/-! A four-row and one full column saturate the three old selected highs. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H J S R : Finset (Fin 67)} {p : Fin 67}
open Classical in
theorem thirteen_ten_four_rows_and_full_column_saturate_round4
    (hS : S.card = 3) (hR : R.card = 4) (hpR : p ∉ R)
    (hRJ : R ⊆ J ∩ H) (hpJ : p ∈ J ∩ H)
    (hRows : ∀ r ∈ R, bareContacts G S r = 1)
    (hpTwo : bareContacts G S p = 2)
    (hCap : ∀ t ∈ S, bareContacts G J t ≤ 2) :
    ∀ t ∈ S, bareContacts G (J ∩ H) t = 2 ∧
      bareContacts G J t = 2 ∧ bareContacts G (J \ H) t = 0 := by
  have hRsum : (∑ r ∈ R, bareContacts G S r) = 4 := by
    calc
      _ = ∑ _r ∈ R, (1 : Nat) := Finset.sum_congr rfl hRows
      _ = 4 := by simp [hR]
  have hAsub : insert p R ⊆ J ∩ H := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact hpJ
    · exact hRJ ht
  have hAsum : (∑ r ∈ insert p R, bareContacts G S r) = 6 := by
    rw [sum_insert hpR,hpTwo,hRsum]
  have hMono := sum_le_sum_of_subset_of_nonneg (f := fun r => bareContacts G S r)
    hAsub (fun _ _ _ => Nat.zero_le _)
  rw [hAsum] at hMono
  rw [sum_bareContacts_comm] at hMono
  exact thirteen_ten_three_capped_columns_saturated_round4 hS hCap hMono
#print axioms thirteen_ten_four_rows_and_full_column_saturate_round4
end
end Erdos151.Order67.ElevenHighThirteen
