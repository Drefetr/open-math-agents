import Order67ThirteenHighTwelveNoEightNoTenOneLowerRegular

/-! The single lower high sees exactly the (9,6) highs, so its deficit records their count. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_no_ten_one_lower_spoke_sets
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (huH : u ∈ H) (hu8 : bareDegree G u ≤ 8)
    (hOnly : ∀ v ∈ H, v ≠ u → bareDegree G v = 9) :
    let P := H.erase u
    let A := H.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 7)
    let M := H.filter (Bare G u)
    A.card + M.card = 12 ∧
    (∑ v ∈ P, spokes G H v) + M.card = 84 ∧
    M.card ≤ 7 - spokes G H u + 1 := by
  intro P A M
  have hP12 : P.card = 12 := by
    change (H.erase u).card = 12
    rw [card_erase_of_mem huH, hH]
  have hTypes := rank_twelve_no_eight_no_ten_one_lower_types ctx hH hAlpha hSp hB haH ha9 ha7 huH hu8 hOnly
  have hC7 : P.filter (fun v => spokes G H v = 7) = A := by
    ext v
    constructor
    · intro h
      obtain ⟨hvP, hv7⟩ := mem_filter.mp h
      obtain ⟨hvu, hvH⟩ := mem_erase.mp hvP
      exact mem_filter.mpr ⟨hvH, hOnly v hvH hvu, hv7⟩
    · intro h
      obtain ⟨hvH, hv9, hv7⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun he => by rw [he] at hv9; omega, hvH⟩, hv7⟩
  have hC6 : P.filter (fun v => spokes G H v ≠ 7) = M := by
    ext v
    constructor
    · intro h
      obtain ⟨hvP, hv7⟩ := mem_filter.mp h
      obtain ⟨hvu, hvH⟩ := mem_erase.mp hvP
      exact mem_filter.mpr ⟨hvH, ((hTypes v hvH hvu).resolve_left hv7).2⟩
    · intro h
      obtain ⟨hvH, huv⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨huv.1.ne.symm, hvH⟩, ?_⟩
      intro hv7
      have hv9 := hOnly v hvH huv.1.ne.symm
      have := rank_twelve_no_eight_no_ten_a_high_neighbor_grade_nine ctx hH hAlpha hSp hB
        hvH hv9 hv7 huH (flipBare huv)
      omega
  have hCount := card_filter_add_card_filter_not (s := P) (fun v => spokes G H v = 7)
  rw [hC7, hC6, hP12] at hCount
  have hACard : (∑ v ∈ A, spokes G H v) = 7 * A.card := by
    rw [show (∑ v ∈ A, spokes G H v) = ∑ _v ∈ A, (7 : ℕ) from
      sum_congr rfl (fun v hv => (mem_filter.mp hv).2.2)]
    simp [Nat.mul_comm]
  have hMCard : (∑ v ∈ M, spokes G H v) = 6 * M.card := by
    rw [show (∑ v ∈ M, spokes G H v) = ∑ _v ∈ M, (6 : ℕ) from
      sum_congr rfl (by
        intro v hv
        rw [← hC6] at hv
        obtain ⟨hvP, hv7⟩ := mem_filter.mp hv
        obtain ⟨hvu, hvH⟩ := mem_erase.mp hvP
        exact ((hTypes v hvH hvu).resolve_left hv7).1)]
    simp [Nat.mul_comm]
  have hPart := sum_filter_add_sum_filter_not (s := P) (fun v => spokes G H v = 7) (spokes G H)
  rw [hC7, hC6, hACard, hMCard] at hPart
  have hCut := bare_row_cut (G := G) (H := H) u
  have hM : M.card = bareContacts G H u := rfl
  exact ⟨hCount, by omega, by omega⟩

#print axioms rank_twelve_no_eight_no_ten_one_lower_spoke_sets
end Erdos151.Order67
