import Order67ThirteenHighTwelveEightTenFamilyBudget

/-! A selected eight-spoke ten must send its two high contacts inside or outside that type. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (sum_outside_contacts)

open Classical in
theorem rank_twelve_eight_ten_support_outside_sum
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)}
    (hS : S ⊆ eightTenHighs G H) (hI : G.IsIndepSet S) :
    let P := eightTenHighs G H
    2 * S.card ≤ 2 * (P.card - S.card) + (∑ x ∈ S, bareContacts G (H \ P) x) := by
  intro P
  have hPH : P ⊆ H := filter_subset _ _
  have hTwo (x : Fin 67) (hx : x ∈ P) : bareContacts G H x = 2 := by
    obtain ⟨_,h8,h10⟩ := mem_filter.mp hx
    obtain ⟨h1,h2⟩ := bare_row_cut (G := G) (H := H) x
    omega
  have hSum : (∑ x ∈ S, bareContacts G H x) = 2 * S.card := by
    rw [show (∑ x ∈ S, bareContacts G H x) = ∑ _x ∈ S, (2 : ℕ) from
      sum_congr rfl (fun x hx => hTwo x (hS hx)), sum_const, smul_eq_mul, Nat.mul_comm]
  have hUpper : (∑ x ∈ P \ S, bareContacts G S x) ≤ 2 * (P.card - S.card) := by
    have hh := sum_le_sum (s := P \ S) (f := bareContacts G S) (g := fun _ => (2 : ℕ))
      (fun x hx => (card_le_card (filter_subset_filter (Bare G x) (hS.trans hPH))).trans
        (hTwo x (mem_sdiff.mp hx).1).le)
    rw [sum_const, smul_eq_mul, Nat.mul_comm, card_sdiff_of_subset hS] at hh
    exact hh
  have hh : (∑ x ∈ S, bareContacts G H x) =
      (∑ x ∈ S, bareContacts G P x) + (∑ x ∈ S, bareContacts G (H \ P) x) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by
      have h := bareContacts_partition (G := G) (I := H) (H := P) x
      rw [inter_eq_right.mpr hPH] at h
      omega
  rw [hSum, ← sum_outside_contacts (H := P) hI] at hh
  omega

#print axioms rank_twelve_eight_ten_support_outside_sum
end Erdos151.Order67
