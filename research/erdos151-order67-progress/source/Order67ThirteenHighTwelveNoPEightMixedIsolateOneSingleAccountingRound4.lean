import Order67ThirteenHighTwelveNoPEightMixedIsolateOneDoubleCrossingRound4
/-! Single-leaf center crossing deficits are complementary to bare edges. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open RankTwelveCrossing (flipBare)
open Classical in
theorem no_p_eight_single_deficit_accounting_round4
    {G : SimpleGraph (Fin 67)} {R T : Finset (Fin 67)} {F : Fin 67 → Finset (Fin 67)}
    {p : Fin 67} {c b : Nat}
    (hSub : T ⊆ R) (hSingle : ∀ q ∈ T, (F q).card = 1)
    (hBudget : c + (∑ q ∈ R, (2 - (F q).card - (if Bare G q p then 1 else 0))) ≤ b) :
    c + T.card ≤ b + bareContacts G T p := by
  let d : Fin 67 → Nat := fun q => 2 - (F q).card - (if Bare G q p then 1 else 0)
  have hSubSum := sum_le_sum_of_subset_of_nonneg (f := d) hSub (fun _ _ _ => Nat.zero_le _)
  have hPoint (q : Fin 67) (hq : q ∈ T) :
      d q + (if Bare G q p then 1 else 0) = 1 := by
    have hh := hSingle q hq
    by_cases he : Bare G q p <;> simp [d,hh,he]
  have hEq := sum_congr rfl hPoint
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hEq
  have hFilter : T.filter (fun q => Bare G q p) = T.filter (Bare G p) := by
    ext q
    simp only [mem_filter]
    exact and_congr_right (fun _ => ⟨flipBare,flipBare⟩)
  have hBool : (∑ q ∈ T, if Bare G q p then (1 : Nat) else 0) = bareContacts G T p := by
    rw [sum_boole,hFilter]
    rfl
  rw [hBool] at hEq
  change c + (∑ q ∈ R, d q) ≤ b at hBudget
  omega
#print axioms no_p_eight_single_deficit_accounting_round4
end Erdos151.Order67
