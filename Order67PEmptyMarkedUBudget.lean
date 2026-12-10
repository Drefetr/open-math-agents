import Order67ThirteenHighThirteenPEmptyBounds

/-! Marked effective budget for an omitted eight-spoke high. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)
open TwelveHighUpper (eightTenHighs)

open Classical in
/-- For any independent set and any valid effective floor, an omitted
 eight-spoke high incurs its retained spokes and every other omitted U high
 incurs at least one shortage. -/
private theorem noP_marked_budget_core
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67} {floor : ℕ}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) (hI : G.IsIndepSet I)
    (huH : u ∈ H) (huI : u ∉ I)
    (hFloor : floor ≤ effective G I) :
    let U := H.filter fun y => spokes G H y = 8
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    floor + U.card + bareContacts G (I \ H) u + δ + bareRemainingExcess G H I u ≤
      5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (I ∩ U).card := by
  classical
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let O := (U \ I).erase u
  let Y := (H \ I).erase u
  let d (x : Fin 67) := 7 - spokes G H x
  let D (x : Fin 67) := 8 - spokes G H x
  have hOsub : O ⊆ Y := by
    intro y hy
    obtain ⟨hne, hy⟩ := mem_erase.mp hy
    exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hy).1).1, (mem_sdiff.mp hy).2⟩⟩
  have hShort : O.card ≤ ∑ y ∈ Y, (2 - bareContacts G S y) := by
    calc
      O.card = ∑ _y ∈ O, (1 : ℕ) := by simp
      _ ≤ ∑ y ∈ O, (2 - bareContacts G S y) := by
        apply sum_le_sum
        intro y hy
        have hyU := (mem_sdiff.mp (mem_erase.mp hy).2).1
        have hOne := noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes hAlpha hP
          (mem_filter.mp hyU).1 (mem_filter.mp hyU).2
        have hMono : bareContacts G S y ≤ bareContacts G H y :=
          card_le_card (filter_subset_filter _ inter_subset_right)
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hOsub (fun _ _ _ => Nat.zero_le _)
  have hDef : (∑ x ∈ S, D x) + (I ∩ U).card = S.card + ∑ x ∈ S, d x := by
    have hEq (x : Fin 67) (hx : x ∈ S) :
        D x + (if x ∈ U then 1 else 0) = 1 + d x := by
      have hsp := hSpokes x (mem_inter.mp hx).2
      by_cases h : x ∈ U
      · have hx8 := (mem_filter.mp h).2
        simp [D, d, h, hx8]
      · have hx8 : spokes G H x ≠ 8 := fun hh => h (mem_filter.mpr ⟨(mem_inter.mp hx).2, hh⟩)
        simp only [if_neg h]
        dsimp [D, d]
        omega
    have he := sum_congr rfl hEq
    rw [sum_add_distrib, sum_add_distrib] at he
    have hSelected : (S.filter fun x => x ∈ U) = I ∩ U := by
      ext x
      simp only [S, U, mem_filter, mem_inter]
      tauto
    rw [← sum_filter, hSelected] at he
    simpa using he
  have hOcard : O.card + (if spokes G H u = 8 then 1 else 0) + (I ∩ U).card = U.card := by
    have hPart := card_sdiff_add_card_inter U I
    rw [inter_comm U I] at hPart
    by_cases hu8 : spokes G H u = 8
    · have huMem : u ∈ U \ I := mem_sdiff.mpr ⟨mem_filter.mpr ⟨huH, hu8⟩, huI⟩
      simp only [if_pos hu8, O, card_erase_add_one huMem]
      exact hPart
    · have huNot : u ∉ U \ I := fun h => hu8 (mem_filter.mp (mem_sdiff.mp h).1).2
      simp only [if_neg hu8, O, erase_eq_of_notMem huNot, add_zero]
      exact hPart
  have hBudget := bare_terminal_remaining_excess_cap hI huH huI
    (fun x hx => hLow x (mem_sdiff.mp hx).2)
    (fun x hx => hSpokes x (mem_inter.mp hx).2) hFloor
  change floor + bareContacts G (I \ H) u + (∑ x ∈ S, D x) +
      (∑ y ∈ Y, (2 - bareContacts G S y)) + bareRemainingExcess G H I u ≤
        5 * I.card + S.card + 2 * H.card at hBudget
  rw [hH] at hBudget
  change floor + U.card + bareContacts G (I \ H) u + (∑ x ∈ S, d x) +
    bareRemainingExcess G H I u ≤ 5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (I ∩ U).card
  omega

open Classical in
/-- For any independent set and any valid effective floor, an omitted
 eight-spoke high incurs its retained spokes and every other omitted U high
 incurs at least one shortage. -/
theorem noP_marked_eight_spoke_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67} {floor : ℕ}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) (hI : G.IsIndepSet I)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (huI : u ∉ I)
    (hFloor : floor ≤ effective G I) :
    let U := H.filter fun y => spokes G H y = 8
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    floor + U.card + bareContacts G (I \ H) u + δ + bareRemainingExcess G H I u ≤
      5 * I.card + 27 + 2 * (I ∩ U).card := by
  simpa [hu8] using noP_marked_budget_core hG hNo14 hH hLow hSpokes hAlpha hP hI huH huI hFloor

open Classical in
/-- For any independent set and any valid effective floor, a non-eight-spoke
 omitted high incurs its retained spokes and every omitted U high
 incurs at least one shortage. -/
theorem noP_marked_non_eight_spoke_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67} {floor : ℕ}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) (hI : G.IsIndepSet I)
    (huH : u ∈ H) (hu8 : spokes G H u ≠ 8) (huI : u ∉ I)
    (hFloor : floor ≤ effective G I) :
    let U := H.filter fun y => spokes G H y = 8
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    floor + U.card + bareContacts G (I \ H) u + δ + bareRemainingExcess G H I u ≤
      5 * I.card + 26 + 2 * (I ∩ U).card := by
  simpa [hu8] using noP_marked_budget_core hG hNo14 hH hLow hSpokes hAlpha hP hI huH huI hFloor

#print axioms noP_marked_non_eight_spoke_budget

#print axioms noP_marked_eight_spoke_budget
end Erdos151.Order67.ThirteenHighThirteen
