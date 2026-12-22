import Order67ThirteenHighTwelveNoEightAllNineRetainedCost
import Order67BareContactParity

/-! Eleven seven-spoke highs and any six-spoke high force two six-spoke highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut bareRow)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_all_nine_eleven_a_types
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hpH : p ∈ H) (hp6 : spokes G H p = 6)
    (hA11 : (H.filter (fun v => spokes G H v = 7)).card = 11) :
    ∃ q ∈ H, p ≠ q ∧ spokes G H q = 6 ∧ H \ H.filter (fun v => spokes G H v = 7) = {p, q} := by
  let A := H.filter (fun v => spokes G H v = 7)
  let D := H \ A
  change A.card = 11 at hA11
  have hAH : A ⊆ H := filter_subset _ _
  have hD2 : D.card = 2 := by change (H \ A).card = 2; rw [card_sdiff_of_subset hAH, hH, hA11]
  have hpA : p ∉ A := fun h => by have h7 := (mem_filter.mp h).2; omega
  have hpD : p ∈ D := mem_sdiff.mpr ⟨hpH, hpA⟩
  obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (D.erase p).card from by rw [card_erase_of_mem hpD, hD2]; decide)
  obtain ⟨hqp, hqD⟩ := mem_erase.mp hq
  have hDPair : D = {p, q} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hpD (singleton_subset_iff.mpr hqD))
    rw [card_pair hqp.symm, hD2]
  have hCut (v : Fin 67) (hv : v ∈ H) : bareContacts G H v + spokes G H v = 9 := by
    have h := (bare_row_cut (G := G) (H := H) v).1
    rwa [(bare_row_cut (G := G) (H := H) v).2, hB v hv] at h
  obtain ⟨hqH, hqA⟩ := mem_sdiff.mp hqD
  have hqCap : spokes G H q ≤ 6 := by
    have h := hSp q hqH
    by_contra! h'
    exact hqA (mem_filter.mpr ⟨hqH, by omega⟩)
  have hqDeg := hCut q hqH
  have hpDeg := hCut p hpH
  obtain ⟨a, ha, hqa⟩ : ∃ a ∈ A, Bare G q a := by
    by_contra! h
    have hs : H.filter (Bare G q) ⊆ D.erase q := by
      intro v hv
      obtain ⟨hvH, hqv⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨hqv.1.ne.symm, mem_sdiff.mpr ⟨hvH, fun ha => h v ha hqv⟩⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem hqD, hD2] at hc
    change bareContacts G H q ≤ 1 at hc
    omega
  obtain ⟨haH, ha7⟩ := mem_filter.mp ha
  obtain ⟨J, R, hKeep, _, _, hCost⟩ := rank_twelve_no_eight_a_retained_cost ctx hH hAlpha hSp haH (hB a haH) ha7
  have hqJ := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, flipBare hqa⟩, hqH⟩)
  have hqDef := single_le_sum (s := J ∩ H) (f := fun v => 7 - spokes G H v) (fun _ _ => Nat.zero_le _)
    (mem_inter.mpr ⟨hqJ, hqH⟩)
  have hASum : (∑ v ∈ A, bareContacts G H v) = 22 := by
    rw [show (∑ v ∈ A, bareContacts G H v) = ∑ _v ∈ A, (2 : ℕ) from sum_congr rfl (by
      intro v hv
      obtain ⟨hvH, hv7⟩ := mem_filter.mp hv
      have h := hCut v hvH
      omega), sum_const, smul_eq_mul, hA11]
  have hSum := sum_sdiff (f := bareContacts G H) hAH
  change (∑ v ∈ D, bareContacts G H v) + _ = _ at hSum
  rw [hDPair, sum_insert (by simp [hqp.symm]), sum_singleton, hASum] at hSum
  obtain ⟨k, hk⟩ := even_sum_bareContacts_self (G := G) H
  exact ⟨q, hqH, hqp.symm, by omega, hDPair⟩

#print axioms rank_twelve_no_eight_all_nine_eleven_a_types
end Erdos151.Order67
