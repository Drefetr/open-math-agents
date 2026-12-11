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
theorem marked_budget_with_eight_spoke_shortages
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67} {floor : ℕ}
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hUcap : ∀ v ∈ H, spokes G H v = 8 → bareContacts G H v ≤ 1) (hI : G.IsIndepSet I)
    (huH : u ∈ H) (huI : u ∉ I)
    (hFloor : floor ≤ effective G I) :
    let U := H.filter fun y => spokes G H y = 8
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    floor + U.card + bareContacts G (I \ H) u + δ + bareRemainingExcess G H I u +
      (∑ y ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) y - (if y ∈ U then 1 else 0))) ≤
      5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (I ∩ U).card := by
  classical
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let O := (U \ I).erase u
  let Y := (H \ I).erase u
  let d (x : Fin 67) := 7 - spokes G H x
  let D (x : Fin 67) := 8 - spokes G H x
  let q (y : Fin 67) := 2 - bareContacts G S y
  let cut (y : Fin 67) := if y ∈ U then 1 else 0
  have hO : Y.filter (fun y => y ∈ U) = O := by
    ext y
    simp only [Y, O, U, mem_filter, mem_erase, mem_sdiff]
    tauto
  have hShort : O.card + (∑ y ∈ Y, (q y - cut y)) = ∑ y ∈ Y, q y := by
    have hPoint (y : Fin 67) (hy : y ∈ Y) : cut y + (q y - cut y) = q y := by
      by_cases hyU : y ∈ U
      · obtain ⟨hyH, hy8⟩ := mem_filter.mp hyU
        have hOne := hUcap y hyH hy8
        have hMono : bareContacts G S y ≤ bareContacts G H y :=
          card_le_card (filter_subset_filter _ inter_subset_right)
        simp only [cut, if_pos hyU, q]
        omega
      · simp [cut, hyU]
    have h := sum_congr rfl hPoint
    rw [sum_add_distrib] at h
    unfold cut at h
    rw [← sum_filter, hO, sum_const, smul_eq_mul, mul_one] at h
    exact h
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
  change floor + bareContacts G (I \ H) u + (∑ x ∈ S, D x) +
      (∑ y ∈ Y, q y) + bareRemainingExcess G H I u ≤ 5 * I.card + S.card + 26 at hBudget
  change floor + U.card + bareContacts G (I \ H) u + (∑ x ∈ S, d x) +
    bareRemainingExcess G H I u + (∑ y ∈ Y, (q y - cut y)) ≤
      5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (I ∩ U).card
  omega

open Classical in
theorem noP_marked_budget_with_shortages
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67} {floor : ℕ}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) (hI : G.IsIndepSet I)
    (huH : u ∈ H) (huI : u ∉ I)
    (hFloor : floor ≤ effective G I) :
    let U := H.filter fun y => spokes G H y = 8
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    floor + U.card + bareContacts G (I \ H) u + δ + bareRemainingExcess G H I u +
      (∑ y ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) y - (if y ∈ U then 1 else 0))) ≤
      5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (I ∩ U).card :=
  marked_budget_with_eight_spoke_shortages hH hLow hSpokes
    (fun x hx hs => noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes hAlpha hP hx hs)
    hI huH huI hFloor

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
  have hm := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP hI huH huI hFloor
  simp only [hu8, if_pos] at hm
  dsimp only
  omega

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
  have hm := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP hI huH huI hFloor
  simp only [hu8, if_neg, not_false_eq_true, add_zero] at hm
  dsimp only
  omega

#print axioms noP_marked_non_eight_spoke_budget

#print axioms noP_marked_eight_spoke_budget
#print axioms noP_marked_budget_with_shortages
end Erdos151.Order67.ThirteenHighThirteen
