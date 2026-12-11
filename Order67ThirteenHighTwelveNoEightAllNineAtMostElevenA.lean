import Order67ThirteenHighTwelveNoEightAllNineRetainedCost

/-! Incidence budgets exclude twelve or thirteen `(9,7)` highs at rank twelve. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_all_nine_at_most_eleven_a
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9) :
    (H.filter (fun v => spokes G H v = 7)).card ≤ 11 := by
  let A := H.filter (fun v => spokes G H v = 7)
  let L := lows H
  by_contra! hA
  change 11 < A.card at hA
  have hAH : A ⊆ H := filter_subset _ _
  have hL : L.card = 54 := by simp [L, lows, card_sdiff_of_subset (subset_univ H), hH]
  have hRows (p : Fin 67) : ∃ R : Finset (Fin 67), p ∈ A → ∃ J : Finset (Fin 67),
      (bareRow G p ∩ H) ⊆ J ∧ R ⊆ L.filter (Bare G p) ∧ R.card = 5 ∧
      (∑ l ∈ R, (bareContacts G H l - 1)) + ∑ v ∈ J ∩ H, (7 - spokes G H v) ≤ 2 := by
    by_cases hp : p ∈ A
    · obtain ⟨hpH, hp7⟩ := mem_filter.mp hp
      obtain ⟨J, R, hJ⟩ := rank_twelve_no_eight_a_retained_cost ctx hH hAlpha hSp hpH (hB p hpH) hp7
      exact ⟨R, fun _ => ⟨J, hJ⟩⟩
    · exact ⟨∅, fun h => (hp h).elim⟩
  choose R hR using hRows
  let cost := fun p => ∑ l ∈ R p, (bareContacts G H l - 1)
  have hRSub (p : Fin 67) (hp : p ∈ A) : R p ⊆ L.filter (Bare G p) := by
    obtain ⟨_, _, h, _, _⟩ := hR p hp
    exact h
  have hRow5 (p : Fin 67) (hp : p ∈ A) : (R p).card = 5 := by
    obtain ⟨_, _, _, h, _⟩ := hR p hp
    exact h
  have hCost (p : Fin 67) (hp : p ∈ A) : cost p ≤ 2 := by
    obtain ⟨_, _, _, _, h⟩ := hR p hp
    change cost p + _ ≤ 2 at h
    omega
  have hRowsum : (∑ p ∈ A, (R p).card) = 5 * A.card := by
    rw [show (∑ p ∈ A, (R p).card) = ∑ _p ∈ A, (5 : ℕ) from sum_congr rfl hRow5, sum_const, smul_eq_mul]
    exact Nat.mul_comm _ _
  have hLow (l : Fin 67) (hl : l ∈ L) : bareContacts G H l ≤ 5 :=
    (card_le_card (filter_subset_filter (Bare G l) (subset_univ H))).trans (ctx.lowGrade l (mem_sdiff.mp hl).2)
  have hWeighted := retained_rows_weighted_budget hLow R hAH hRSub
  rw [hRowsum, hL] at hWeighted
  change 2 * (∑ p ∈ H, spokes G H p) + 8 * (5 * A.card) ≤ 540 + 5 * (∑ p ∈ A, cost p) at hWeighted
  have hACap := (card_le_card hAH).trans hH.le
  have hSpA : (∑ p ∈ A, spokes G H p) = 7 * A.card := by
    rw [show (∑ p ∈ A, spokes G H p) = ∑ _p ∈ A, (7 : ℕ) from
      sum_congr rfl (fun p hp => (mem_filter.mp hp).2), sum_const, smul_eq_mul]
    exact Nat.mul_comm _ _
  by_cases hA13 : A.card = 13
  · have he : A = H := eq_of_subset_of_card_le hAH (by omega)
    have hc := sum_le_sum (g := fun _ => (2 : ℕ)) hCost
    rw [sum_const, smul_eq_mul, hA13] at hc
    have hs : (∑ p ∈ H, spokes G H p) = 91 := by
      have hs := congrArg (fun U : Finset (Fin 67) => ∑ p ∈ U, spokes G H p) he
      omega
    rw [hs, hA13] at hWeighted
    omega
  have hA12 : A.card = 12 := by omega
  have hDiff : (H \ A).card = 1 := by rw [card_sdiff_of_subset hAH, hH, hA12]
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (H \ A).card from hDiff.symm ▸ (by decide : 0 < 1))
  obtain ⟨hzH, hzA⟩ := mem_sdiff.mp hz
  have hEq : A = H.erase z := eq_of_subset_of_card_le (fun v hv =>
    mem_erase.mpr ⟨fun e => hzA (e ▸ hv), hAH hv⟩) (by rw [card_erase_of_mem hzH, hH, hA12])
  have hz6 : spokes G H z ≤ 6 := by
    have h := hSp z hzH
    by_contra! hn
    exact hzA (mem_filter.mpr ⟨hzH, by omega⟩)
  have hCut := (bare_row_cut (G := G) (H := H) z).1
  have he := (bare_row_cut (G := G) (H := H) z).2
  rw [he, hB z hzH] at hCut
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (H.filter (Bare G z)).card from by
    change 0 < bareContacts G H z; omega)
  obtain ⟨hpH, hzp⟩ := mem_filter.mp hp
  have hpA : p ∈ A := hEq.symm ▸ mem_erase.mpr ⟨hzp.1.ne.symm, hpH⟩
  obtain ⟨J, hKeep, _, _, hRow⟩ := hR p hpA
  have hzJ : z ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, flipBare hzp⟩, hzH⟩)
  have hzCost := single_le_sum (s := J ∩ H) (f := fun v => 7 - spokes G H v)
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hzJ, hzH⟩)
  change cost p + _ ≤ 2 at hRow
  have hRest := sum_le_sum (s := A.erase p) (f := cost) (g := fun _ => (2 : ℕ))
    (fun q hq => hCost q (mem_of_mem_erase hq))
  rw [sum_const, smul_eq_mul, card_erase_of_mem hpA, hA12] at hRest
  have hSplit := sum_erase_add A cost hpA
  have hSpSplit := sum_erase_add H (spokes G H) hzH
  rw [← hEq, hSpA, hA12] at hSpSplit
  omega

#print axioms rank_twelve_no_eight_all_nine_at_most_eleven_a
end Erdos151.Order67
