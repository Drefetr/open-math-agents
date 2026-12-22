import Order67ThirteenHighTwelveNoEightNoTenOneLowerExclusives
import Order67ThirteenHighTwelveNoEightNoTenOneLowerSpokeSets

/-! Exclusive lows and selected lows with zero incidences consume the same low pool. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective)
open ManyHigh (spokeDeficit)

open Classical in
theorem thirteen_high_relative_exclusive_incidence_of_contact_cap
    {G : SimpleGraph (Fin 67)} {H P Z : Finset (Fin 67)}
    (hH : H.card = 13) (k : ℕ)
    (hZ : Z ⊆ lows H) (hZero : ∀ l ∈ Z, bareContacts G P l = 0)
    (hContacts : ∀ l ∈ lows H \ Z, bareContacts G P l ≤ k) :
    (∑ v ∈ P, spokes G H v) +
      (k - 1) * ((lows H).filter (fun l => bareContacts G P l = 1)).card ≤ k * (54 - Z.card) := by
  let L := lows H
  let U := L \ Z
  have hL54 : L.card = 54 := by change (univ \ H).card = 54; simp [card_sdiff, hH]
  have hUCard : U.card = 54 - Z.card := by rw [show U = L \ Z from rfl, card_sdiff_of_subset hZ, hL54]
  have hInc : (∑ v ∈ P, bareContacts G U v) = ∑ v ∈ P, spokes G H v := by
    change (∑ v ∈ P, bareContacts G U v) = ∑ v ∈ P, bareContacts G L v
    rw [sum_bareContacts_comm P U, sum_bareContacts_comm P L]
    exact sum_subset sdiff_subset (fun l hl hn =>
      hZero l (by by_contra hm; exact hn (mem_sdiff.mpr ⟨hl, hm⟩)))
  have hEx : U.filter (fun l => bareContacts G P l = 1) = L.filter (fun l => bareContacts G P l = 1) := by
    ext l
    simp only [U, mem_filter, mem_sdiff]
    exact ⟨fun ⟨⟨hl, _⟩, hc⟩ => ⟨hl, hc⟩,
      fun ⟨hl, hc⟩ => ⟨⟨hl, fun hm => by rw [hZero l hm] at hc; omega⟩, hc⟩⟩
  have hCap : (∑ v ∈ P, bareContacts G U v) +
      (k - 1) * (U.filter (fun l => bareContacts G P l = 1)).card ≤ k * U.card := by
    rw [sum_bareContacts_comm P U]
    have hCount : (∑ l ∈ U, if bareContacts G P l = 1 then (1 : ℕ) else 0) =
        (U.filter (fun l => bareContacts G P l = 1)).card := by
      rw [← sum_filter]
      simp
    have hK : (∑ _l ∈ U, k) = k * U.card := by simp [Nat.mul_comm]
    rw [← hCount, mul_sum, ← sum_add_distrib, ← hK]
    apply sum_le_sum
    intro l hl
    have h := hContacts l hl
    split <;> omega
  rw [hInc, hEx, hUCard] at hCap
  exact hCap

open Classical in
theorem thirteen_high_relative_exclusive_incidence_cap
    {G : SimpleGraph (Fin 67)} {H P Z : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hZ : Z ⊆ lows H) (hZero : ∀ l ∈ Z, bareContacts G P l = 0) :
    (∑ v ∈ P, spokes G H v) +
      4 * ((lows H).filter (fun l => bareContacts G P l = 1)).card ≤ 5 * (54 - Z.card) := by
  apply thirteen_high_relative_exclusive_incidence_of_contact_cap hH 5 hZ hZero
  intro l hl
  have hl5 := ctx.lowGrade l (mem_sdiff.mp (mem_sdiff.mp hl).1).2
  exact (card_le_card (filter_subset_filter (Bare G l) (subset_univ P))).trans hl5

open Classical in
theorem rank_twelve_no_eight_maximum_low_contact_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) :
    (∑ v ∈ I ∩ H, (7 - spokes G H v)) + ∑ v ∈ H \ I, bareContacts G (I \ H) v ≤ 2 := by
  let S := I ∩ H
  let L := I \ H
  let Y := H \ I
  have hf : 84 ≤ effective G I := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI
    (ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)) hI12
  have hBudget := effective_sum_add_low_contacts_to_highs_le hI
    (fun l hl => ctx.lowGrade l (mem_sdiff.mp hl).2)
  change effective G I + (∑ v ∈ Y, bareContacts G L v) ≤
    5 * L.card + (∑ v ∈ S, spokes G H v) + 2 * Y.card at hBudget
  have hL : L.card + S.card = 12 := (card_sdiff_add_card_inter I H).trans hI12
  have hY : Y.card + S.card = 13 := by
    have h := card_sdiff_add_card_inter H I
    rw [inter_comm] at h
    exact h.trans hH
  have hSum : (∑ v ∈ S, spokes G H v) + (∑ v ∈ S, (7 - spokes G H v)) = 7 * S.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ S, (7 : ℕ) := sum_congr rfl (by
        intro v hv
        have := hSp v (mem_inter.mp hv).2
        omega)
      _ = _ := by simp [Nat.mul_comm]
  change (∑ v ∈ S, (7 - spokes G H v)) + ∑ v ∈ Y, bareContacts G L v ≤ 2
  omega

#print axioms thirteen_high_relative_exclusive_incidence_cap
#print axioms rank_twelve_no_eight_maximum_low_contact_budget
end Erdos151.Order67
