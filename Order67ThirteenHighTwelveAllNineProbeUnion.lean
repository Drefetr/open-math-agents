import Order67ThirteenHighTwelveAllNineProbeIncidenceBound

/-! Counting directed low contacts bounds the overlap of the retained rows. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph

open Classical in
theorem retained_rows_union_bound
    {G : SimpleGraph (Fin 67)} {D : Finset (Fin 67)} {R : Fin 67 → Finset (Fin 67)}
    {r c : ℕ}
    (hBare : ∀ d ∈ D, ∀ l ∈ R d, Bare G d l)
    (hRet : ∀ d ∈ D, r ≤ (R d).card)
    (hOff : ∀ d ∈ D, (∑ l ∈ R d, (bareContacts G D l - 1)) ≤ c) :
    2 * (r * D.card) ≤ 2 * (D.biUnion R).card + c * D.card := by
  let U := D.biUnion R
  let mult (l : Fin 67) := (D.filter fun d => l ∈ R d).card
  let w (l : Fin 67) := bareContacts G D l - 1
  have hSub (d : Fin 67) (hd : d ∈ D) : R d ⊆ U := fun l hl => mem_biUnion.mpr ⟨d,hd,hl⟩
  have hSwap (s : Fin 67 → ℕ) :
      (∑ d ∈ D, ∑ l ∈ R d, s l) = ∑ l ∈ U, mult l * s l := by
    have hSrc (d : Fin 67) (hd : d ∈ D) : R d = U.filter (fun l => l ∈ R d) := by
      ext l
      exact ⟨fun h => mem_filter.mpr ⟨hSub d hd h,h⟩, fun h => (mem_filter.mp h).2⟩
    calc
      _ = ∑ d ∈ D, ∑ l ∈ U, if l ∈ R d then s l else 0 := by
        exact sum_congr rfl (fun d hd => by rw [← sum_filter, ← hSrc d hd])
      _ = ∑ l ∈ U, ∑ d ∈ D, if l ∈ R d then s l else 0 := sum_comm
      _ = _ := by
        exact sum_congr rfl (fun l _ => by rw [← sum_filter, sum_const, smul_eq_mul])
  have hMult (l : Fin 67) (hl : l ∈ U) : 1 ≤ mult l ∧ mult l ≤ bareContacts G D l := by
    obtain ⟨d, hd, hld⟩ := mem_biUnion.mp hl
    refine ⟨card_pos.mpr ⟨d, mem_filter.mpr ⟨hd,hld⟩⟩, ?_⟩
    exact card_le_card (fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1,
      flipBare (hBare q (mem_filter.mp hq).1 l (mem_filter.mp hq).2)⟩)
  have hPoint (l : Fin 67) (hl : l ∈ U) : 2 * mult l ≤ 2 + mult l * w l := by
    obtain ⟨hPos, hM⟩ := hMult l hl
    change 2 * mult l ≤ 2 + mult l * (bareContacts G D l - 1)
    by_cases h : bareContacts G D l ≤ 2
    · interval_cases bareContacts G D l <;> omega
    · have hle : 2 ≤ bareContacts G D l - 1 := by omega
      have hp := Nat.mul_le_mul_left (mult l) hle
      omega
  have hCount := hSwap (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at hCount
  have hRetSum := sum_le_sum (s := D) (f := fun _ => r) (g := fun d => (R d).card) hRet
  rw [sum_const, smul_eq_mul, Nat.mul_comm D.card r] at hRetSum
  have hOffSum := sum_le_sum (s := D) (f := fun d => ∑ l ∈ R d, w l) (g := fun _ => c) hOff
  rw [sum_const, smul_eq_mul, Nat.mul_comm D.card c, hSwap w] at hOffSum
  have hUp := sum_le_sum hPoint
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hUp
  change 2 * (r * D.card) ≤ 2 * U.card + c * D.card
  omega

#print axioms retained_rows_union_bound
end Erdos151.Order67.RankTwelveCrossing
