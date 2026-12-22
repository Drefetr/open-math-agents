import Order67ThirteenHighTwelveLocalEndpoint

/-! Rooted budgets charge each omitted high's low contacts and shortage once. -/
namespace Erdos151.Order67.LocalEndpoint.Endpoint

open Finset SimpleGraph
open ElevenHighThirteen (effective spokes)
open TwelveHighUpper (eightTenHighs)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} (e : Endpoint G H I)

theorem rooted_budget (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    {x : Fin 67} (hxH : x ∈ H) (hxJ : x ∉ e.J) :
    e.floor + e.retainedLow x + e.deficit + e.lowExcess +
      (∑ y ∈ (H \ e.J).erase x, (2 - bareContacts G (e.J ∩ H) y)) ≤
    5 * e.J.card + 26 + e.markCount := by
  let O := H \ e.J
  have hxO : x ∈ O := mem_sdiff.mpr ⟨hxH,hxJ⟩
  have hBalance := e.exact_balance ctx hH
  rw [TerminalIdentity.selected_low_contacts e.independent H,
    ← sum_erase_add O (bareContacts G (e.J \ H)) hxO,
    ← sum_erase_add O (fun y => 2 - e.totalContacts y) hxO] at hBalance
  have hCost (y : Fin 67) (_ : y ∈ O.erase x) :
      2 - bareContacts G (e.J ∩ H) y ≤ e.retainedLow y + (2 - e.totalContacts y) := by
    have h := bareContacts_partition (G := G) (I := e.J) (H := H) y
    change e.retainedLow y + bareContacts G (e.J ∩ H) y = e.totalContacts y at h
    omega
  have hCostSum := sum_le_sum hCost
  rw [sum_add_distrib] at hCostSum
  change effective G e.J + ((∑ y ∈ O.erase x, e.retainedLow y) + e.retainedLow x) +
    _ + e.lowExcess + ((∑ y ∈ O.erase x, (2 - e.totalContacts y)) + (2 - e.totalContacts x)) +
    e.deficit = _ at hBalance
  have hF := e.floor_le ctx
  change _ + (∑ y ∈ O.erase x, _) ≤ _
  omega

private theorem omitted_marks_count {x : Fin 67} (hxH : x ∈ H) (hxJ : x ∉ e.J) :
    (((H \ e.J).erase x).filter fun y => spokes G H y = 8).card + e.markCount +
      (if spokes G H x = 8 then 1 else 0) = e.marks.card := by
  let M := ((H \ e.J).erase x).filter fun y => spokes G H y = 8
  have hPart := card_sdiff_add_card_inter e.marks e.J
  rw [inter_comm] at hPart
  change (e.marks \ e.J).card + e.markCount = e.marks.card at hPart
  have hM : M = (e.marks \ e.J).erase x := by
    ext y
    simp only [M,marks,mem_filter,mem_erase,mem_sdiff]
    tauto
  have hSplit : M.card + (if spokes G H x = 8 then 1 else 0) = (e.marks \ e.J).card := by
    rw [hM]
    by_cases hc : spokes G H x = 8
    · have hm : x ∈ e.marks \ e.J := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxH,hc⟩,hxJ⟩
      rw [if_pos hc,card_erase_of_mem hm]
      have := card_pos.mpr ⟨x,hm⟩
      omega
    · have hm : x ∉ e.marks \ e.J := fun h => hc (mem_filter.mp (mem_sdiff.mp h).1).2
      simp [hc,erase_eq_of_notMem hm]
  change M.card + e.markCount + _ = _
  omega

theorem marked_budget (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    {x : Fin 67} (hxH : x ∈ H) (hxJ : x ∉ e.J) :
    e.floor + e.marks.card + e.retainedLow x + e.deficit + e.lowExcess ≤
      5 * e.J.card + 26 + (if spokes G H x = 8 then 1 else 0) + 2 * e.markCount := by
  let O := (H \ e.J).erase x
  have hBudget := e.rooted_budget ctx hH hxH hxJ
  have hEach (y : Fin 67) (hy : y ∈ O) :
      (if spokes G H y = 8 then 1 else 0) ≤ 2 - bareContacts G (e.J ∩ H) y := by
    split
    next hc =>
      have hyH := (mem_sdiff.mp (mem_erase.mp hy).2).1
      have hCap := rank_twelve_no_p_eight_spoke_high_contact_cap ctx hH hAlpha hP hyH hc
      have hLe : bareContacts G (e.J ∩ H) y ≤ bareContacts G H y :=
        card_le_card (filter_subset_filter _ inter_subset_right)
      omega
    next => exact Nat.zero_le _
  have hCharge := sum_le_sum hEach
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at hCharge
  have hCount := e.omitted_marks_count hxH hxJ
  change (O.filter fun y => spokes G H y = 8).card + _ + _ = _ at hCount
  change _ + (∑ y ∈ O, _) ≤ _ at hBudget
  omega

theorem isolated_budget (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hIso : ∀ y ∈ H, spokes G H y = 8 → bareContacts G H y = 0)
    {x : Fin 67} (hxH : x ∈ H) (hxJ : x ∉ e.J) :
    e.floor + 2 * e.marks.card + e.retainedLow x + e.deficit + e.lowExcess ≤
      5 * e.J.card + 26 + (if spokes G H x = 8 then 2 else 0) + 3 * e.markCount := by
  let O := (H \ e.J).erase x
  have hBudget := e.rooted_budget ctx hH hxH hxJ
  have hEach (y : Fin 67) (hy : y ∈ O) :
      (if spokes G H y = 8 then 2 else 0) ≤ 2 - bareContacts G (e.J ∩ H) y := by
    split
    next hc =>
      have hCap := hIso y (mem_sdiff.mp (mem_erase.mp hy).2).1 hc
      have hLe : bareContacts G (e.J ∩ H) y ≤ bareContacts G H y :=
        card_le_card (filter_subset_filter _ inter_subset_right)
      omega
    next => exact Nat.zero_le _
  have hCharge := sum_le_sum hEach
  rw [← sum_filter,sum_const,smul_eq_mul] at hCharge
  have hCount := e.omitted_marks_count hxH hxJ
  change (O.filter fun y => spokes G H y = 8).card + _ + _ = _ at hCount
  change _ + (∑ y ∈ O, _) ≤ _ at hBudget
  by_cases hc : spokes G H x = 8 <;> simp [hc] at hCount ⊢ <;> omega

#print axioms rooted_budget
#print axioms marked_budget
#print axioms isolated_budget

end Erdos151.Order67.LocalEndpoint.Endpoint
