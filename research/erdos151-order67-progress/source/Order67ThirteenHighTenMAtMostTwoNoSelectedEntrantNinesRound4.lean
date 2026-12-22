import Order67ThirteenHighTenMAtMostTwoNoSelectedExactProfileRound4
/-! The four entrants include at least two grade-nine highs. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_four_entrants_two_nines_round4
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9) {U : Finset (Fin 67)}
    (hUH : U ⊆ H) (hU : U.card = 4)
    (hSum : 34 ≤ ∑ x ∈ U, bareDegree G x) :
    2 ≤ (U.filter (fun x => bareDegree G x = 9)).card := by
  let N := U.filter (fun x => bareDegree G x = 9)
  have hNsub : N ⊆ U := filter_subset _ _
  have hPart := card_sdiff_add_card_inter U N
  have hi : U ∩ N = N := inter_eq_right.mpr hNsub
  rw [hi] at hPart
  have hNsum : (∑ x ∈ N, bareDegree G x) ≤ 9 * N.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := N) (fun x hx => hB x (hUH (hNsub hx)))
  have hOtherSum : (∑ x ∈ U \ N, bareDegree G x) ≤ 8 * (U \ N).card := by
    have ht : ∀ x ∈ U \ N, bareDegree G x ≤ 8 := by
      intro x hx
      have hxU := (mem_sdiff.mp hx).1
      have hxN := (mem_sdiff.mp hx).2
      have hb := hB x (hUH hxU)
      have hne : bareDegree G x ≠ 9 := by
        intro he
        exact hxN (mem_filter.mpr ⟨hxU, he⟩)
      omega
    simpa [Nat.mul_comm] using sum_le_sum (s := U \ N) ht
  have hCut := sum_sdiff (f := bareDegree G) hNsub
  change 2 ≤ N.card
  omega
#print axioms thirteen_ten_four_entrants_two_nines_round4
end
end Erdos151.Order67.ElevenHighThirteen
