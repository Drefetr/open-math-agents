import Order67ThirteenHighElevenIsolatedBudget

/-! Keep crossing shortages on a specified omitted class disjoint from the isolates. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem rank_eleven_isolated_marked_budget_with_omitted_shortages (c : ManyHigh.Context G H)
    (hH : H.card = 13)
    (hIso : ∀ v ∈ isolates G H, ∀ w ∈ H, ¬ G.Adj v w) {I Z : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hu : u ∈ H \ I)
    (hZ : Z ⊆ (H \ I).erase u) (hZD : Disjoint Z (isolates G H)) :
    effective G I + bareContacts G (I \ H) u + sevenDeficit G H I +
    bareRemainingExcess G H I u + (∑ z ∈ Z, (2 - bareContacts G (I ∩ H) z)) + 2 * (isolates G H).card ≤
      5 * I.card + 26 + 3 * (I ∩ isolates G H).card +
        (if u ∈ isolates G H then 2 else 0) := by
  let A := isolates G H
  let S := I ∩ H
  let U := (H \ I).erase u
  have hBudget := bare_terminal_remaining_excess_cap hI (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
    (fun v hv => c.spokesCap v (mem_inter.mp hv).2) (floor := effective G I) le_rfl
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I + markedShortage G H I u +
    bareRemainingExcess G H I u ≤ 5 * I.card + S.card + 2 * H.card at hBudget
  rw [hH] at hBudget
  have hEach (v : Fin 67) (hv : v ∈ S) :
      (8 - spokes G H v) + (if spokes G H v = 8 then 1 else 0) =
        (7 - spokes G H v) + 1 := by
    have hMax := c.spokesCap v (mem_inter.mp hv).2
    split <;> omega
  have hSelected : S.filter (fun v => spokes G H v = 8) = I ∩ A := by
    ext v
    simp [S, A, isolates, and_assoc]
  have hDeficit := sum_congr rfl hEach
  simp only [sum_add_distrib, ← sum_filter, hSelected, sum_const, smul_eq_mul, mul_one] at hDeficit
  change spokeDeficit G H I + (I ∩ A).card = sevenDeficit G H I + S.card at hDeficit
  have hNone (v : Fin 67) (hv : v ∈ U ∩ A) : bareContacts G S v = 0 := by
    change (S.filter (Bare G v)).card = 0
    rw [card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun w hw =>
      hIso v (mem_inter.mp hv).2 w
        (mem_inter.mp (mem_filter.mp hw).1).2 (mem_filter.mp hw).2.1
  have hLoss := sum_le_sum (s := U ∩ A) (f := fun _ => 2)
    (g := fun v => 2 - bareContacts G S v) (fun v hv => by simp [hNone v hv])
  rw [sum_const, smul_eq_mul] at hLoss
  let f := fun v => 2 - bareContacts G S v
  have hDis : Disjoint Z (U ∩ A) := hZD.mono Subset.rfl inter_subset_right
  have hs : Z ∪ (U ∩ A) ⊆ U := union_subset hZ inter_subset_left
  have hCharge := sum_le_sum_of_subset_of_nonneg (f := f) hs (fun _ _ _ => Nat.zero_le _)
  rw [sum_union hDis] at hCharge
  change (∑ z ∈ Z, f z) + (∑ z ∈ U ∩ A, f z) ≤ markedShortage G H I u at hCharge
  change (U ∩ A).card * 2 ≤ ∑ z ∈ U ∩ A, f z at hLoss
  have hTotal : (∑ z ∈ Z, (2 - bareContacts G (I ∩ H) z)) + (U ∩ A).card * 2 ≤ markedShortage G H I u := by
    change (∑ z ∈ Z, (2 - bareContacts G (I ∩ H) z)) + (∑ z ∈ U ∩ A, f z) ≤
      markedShortage G H I u at hCharge
    omega
  have hOmitted : U ∩ A = (A \ I).erase u := by
    ext v
    simp only [U, mem_inter, mem_erase, mem_sdiff]
    constructor
    · tauto
    · rintro ⟨hne, hvA, hvI⟩
      exact ⟨⟨hne, isolates_subset hvA, hvI⟩, hvA⟩
  rw [hOmitted] at hTotal
  have hPart := card_sdiff_add_card_inter A I
  rw [inter_comm A I] at hPart
  change effective G I + bareContacts G (I \ H) u + sevenDeficit G H I +
    bareRemainingExcess G H I u + (∑ z ∈ Z, (2 - bareContacts G (I ∩ H) z)) + 2 * A.card ≤
    5 * I.card + 26 + 3 * (I ∩ A).card + (if u ∈ A then 2 else 0)
  by_cases huA : u ∈ A
  · have hErase := card_erase_add_one (show u ∈ A \ I from mem_sdiff.mpr ⟨huA, (mem_sdiff.mp hu).2⟩)
    rw [if_pos huA]
    omega
  · have hNot : u ∉ A \ I := fun h => huA (mem_sdiff.mp h).1
    rw [erase_eq_of_notMem hNot] at hTotal
    rw [if_neg huA]
    omega

#print axioms rank_eleven_isolated_marked_budget_with_omitted_shortages
end Erdos151.Order67
