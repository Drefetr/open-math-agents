import Order67AtMostFiveHighNine
import Order67AtMostFiveHighTen

/-! The at-most-five-high branch from the local floors at orders 9 through 13. -/
namespace Erdos151.Order67

open Finset SimpleGraph

namespace AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

private def localFloor : Nat → Nat
  | 9 => 52
  | 10 => 63
  | 11 => 74
  | 12 => 84
  | 13 => 95
  | _ => 0

private theorem effective_le_bare_sum (hI : G.IsIndepSet I) :
    effective G I ≤ ∑ v ∈ I, bareDegree G v := by
  rw [bareDegree_sum_eq_effective_add_excess hI]
  exact Nat.le_add_right _ _

private theorem Context.local_floor (c : Context G H) (hI : G.IsIndepSet I)
    (hLocal : OrdinaryLocal G I) (hLower : 9 ≤ I.card) (hUpper : I.card ≤ 13) :
    localFloor I.card ≤ effective G I := by
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 ∨ I.card = 12 ∨ I.card = 13 := by omega
  rcases hCases with h | h | h | h | h
  · simpa only [localFloor, h] using effective_floor_at_local_nine c.fourFree c.no14 hI hLocal h
  · simpa only [localFloor, h] using effective_floor_at_local_ten c.fourFree c.no14 hI hLocal h
  · simpa only [localFloor, h] using effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal h
  · simpa only [localFloor, h] using effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal h
  · simpa only [localFloor, h] using effective_floor_at_independent_thirteen c.no14 hI h

open Classical in
private theorem Context.large_max_rank (c : Context G H)
    (hLower : 11 ≤ G.indepNum) (hUpper : G.indepNum ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = G.indepNum) :
    4 ≤ (I ∩ H).card := by
  have hFloor := c.local_floor hI (ordinary_local_of_maximum_independent hI hSize) (by omega) (by omega)
  have hRank := c.raw_rank_cap (I := I)
  have hRaw := effective_le_bare_sum hI
  have hPart := card_sdiff_add_card_inter I H
  by_contra! hFew
  have hCases : G.indepNum = 11 ∨ G.indepNum = 12 ∨ G.indepNum = 13 := by omega
  rw [hSize] at hFloor
  rcases hCases with h | h | h <;> rw [h] at hRank hFloor <;> simp only [localFloor] at hFloor <;> omega

open Classical in
private theorem Context.large_low_bound_first (c : Context G H)
    (hLower : 11 ≤ G.indepNum) (hUpper : G.indepNum ≤ 13)
    (hI : G.IsIndepSet I) (hIL : I ⊆ lows H) : I.card ≤ G.indepNum - 2 := by
  by_contra! hLarge
  obtain ⟨J, hJI, hJSize⟩ := exists_subset_card_eq (show G.indepNum - 1 ≤ I.card by omega)
  have hJL := hJI.trans hIL
  have hJ := hI.mono (coe_subset.mpr hJI)
  have hJLocal : OrdinaryLocal G J := by
    by_contra hNot
    obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ hNot
    have hKSize : K.card = G.indepNum := by have h := hStep.size; omega
    have hGrow := step_high_bound (H := H) hStep
    rw [low_inter_empty hJL, card_empty] at hGrow
    have hRank := c.large_max_rank hLower hUpper hK hKSize
    omega
  have hFloor := c.local_floor hJ hJLocal (by omega) (by omega)
  have hRaw := effective_le_bare_sum hJ
  have hCap := c.low_raw_cap hJL
  rw [hJSize] at hFloor hCap
  have hCases : G.indepNum = 11 ∨ G.indepNum = 12 ∨ G.indepNum = 13 := by omega
  rcases hCases with h | h | h <;> rw [h] at hFloor hCap <;> norm_num [localFloor] at hFloor hCap <;> omega

open Classical in
private theorem Context.large_max_all_highs (c : Context G H)
    (hLower : 11 ≤ G.indepNum) (hUpper : G.indepNum ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = G.indepNum) : H ⊆ I := by
  have hFloor := c.local_floor hI (ordinary_local_of_maximum_independent hI hSize) (by omega) (by omega)
  have hSpokes (v : Fin 67) (_ : v ∈ I ∩ H) : spokes G H v ≤ G.indepNum - 2 :=
    c.large_low_bound_first hLower hUpper (bareNeighbors_independent G (lows H) v) (filter_subset _ _)
  have hCap := c.effective_rank_cap hI hSpokes
  have hPart := card_sdiff_add_card_inter I H
  have hOmit := c.high_partition I
  have hFive : 5 ≤ (I ∩ H).card := by
    by_contra! hFew
    rw [hSize] at hFloor
    have hCases : G.indepNum = 11 ∨ G.indepNum = 12 ∨ G.indepNum = 13 := by omega
    rcases hCases with h | h | h <;> rw [h] at hFloor hCap <;> norm_num [localFloor] at hFloor hCap <;> omega
  have he : I ∩ H = H := eq_of_subset_of_card_le inter_subset_right (by rw [c.five]; exact hFive)
  exact fun v hv => (mem_inter.mp (he.symm ▸ hv)).1

open Classical in
private theorem Context.large_one_below_rank (c : Context G H)
    (hLower : 11 ≤ G.indepNum) (hUpper : G.indepNum ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = G.indepNum - 1) :
    3 ≤ (I ∩ H).card := by
  by_contra! hFew
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hKSize : K.card = G.indepNum := by have h := hStep.size; omega
    have hAll := c.large_max_all_highs hLower hUpper hK hKSize
    have hEq : K ∩ H = H :=
      subset_antisymm inter_subset_right (fun _ hx => mem_inter.mpr ⟨hAll hx, hx⟩)
    have hGrow := step_high_bound (H := H) hStep
    rw [hEq, c.five] at hGrow
    omega
  have hFloor := c.local_floor hI hLocal (by omega) (by omega)
  have hRaw := effective_le_bare_sum hI
  have hCap := c.raw_rank_cap (I := I)
  have hPart := card_sdiff_add_card_inter I H
  rw [hSize] at hFloor
  have hCases : G.indepNum = 11 ∨ G.indepNum = 12 ∨ G.indepNum = 13 := by omega
  rcases hCases with h | h | h <;> rw [h] at hFloor hCap <;> norm_num [localFloor] at hFloor hCap <;> omega

open Classical in
private theorem Context.large_low_bound_second (c : Context G H)
    (hLower : 11 ≤ G.indepNum) (hUpper : G.indepNum ≤ 13)
    (hI : G.IsIndepSet I) (hIL : I ⊆ lows H) : I.card ≤ G.indepNum - 3 := by
  by_contra! hLarge
  obtain ⟨J, hJI, hJSize⟩ := exists_subset_card_eq (show G.indepNum - 2 ≤ I.card by omega)
  have hJL := hJI.trans hIL
  have hJ := hI.mono (coe_subset.mpr hJI)
  have hLocal : OrdinaryLocal G J := by
    by_contra hNot
    obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ hNot
    have hKSize : K.card = G.indepNum - 1 := by have h := hStep.size; omega
    have hRank := c.large_one_below_rank hLower hUpper hK hKSize
    have hGrow := step_high_bound (H := H) hStep
    rw [low_inter_empty hJL, card_empty] at hGrow
    omega
  have hFloor := c.local_floor hJ hLocal (by omega) (by omega)
  have hRaw := effective_le_bare_sum hJ
  have hCap := c.low_raw_cap hJL
  rw [hJSize] at hFloor hCap
  have hCases : G.indepNum = 11 ∨ G.indepNum = 12 ∨ G.indepNum = 13 := by omega
  rcases hCases with h | h | h <;> rw [h] at hFloor hCap <;> norm_num [localFloor] at hFloor hCap <;> omega

open Classical in
theorem Context.large_independence_impossible (c : Context G H)
    (hLower : 11 ≤ G.indepNum) (hUpper : G.indepNum ≤ 13) : False := by
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hSize := hMax.card_eq
  have hAll := c.large_max_all_highs hLower hUpper hI hSize
  have hLocal := ordinary_local_of_maximum_independent hI hSize
  have hFloor := c.local_floor hI hLocal (by omega) (by omega)
  have hSpokes (v : Fin 67) : spokes G H v ≤ G.indepNum - 3 :=
    c.large_low_bound_second hLower hUpper (bareNeighbors_independent G (lows H) v) (filter_subset _ _)
  have hEmpty : H \ I = ∅ := sdiff_eq_empty_iff_subset.mpr hAll
  have hGrade (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ G.indepNum - 3 := by
    have h := selected_bare_degree_le_spokes_add_omitted (H := H) hI (mem_inter.mp hv).1
    rw [hEmpty, card_empty, add_zero] at h
    exact h.trans (hSpokes v)
  have hCap := independent_bare_sum_high_low_cap c.lowGrade hGrade
  have hRaw := effective_le_bare_sum hI
  have hPart := card_sdiff_add_card_inter I H
  have hFive := c.high_partition I
  rw [hEmpty, card_empty, zero_add] at hFive
  rw [hSize] at hFloor
  have hCases : G.indepNum = 11 ∨ G.indepNum = 12 ∨ G.indepNum = 13 := by omega
  rcases hCases with h | h | h <;> rw [h] at hFloor hCap <;> norm_num [localFloor] at hFloor hCap <;> omega

end AtMostFiveHigh

open Classical in
/-- Once ordinary independence is at least nine, at most five high vertices
force a safe fourteen-set at order 67. -/
theorem safe_fourteen_of_at_most_five_highs_of_independence_nine
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4)
    (hAlpha : 9 ≤ G.indepNum) (hHigh : highCount G ≤ 5) :
    ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ Safe G S := by
  by_cases hFour : highCount G ≤ 4
  · exact safe_fourteen_of_at_most_four_highs_of_independence_nine hG hAlpha hFour
  by_contra hNo
  have hNo14 : ∀ S, Safe G S → S.card ≤ 13 := by
    intro S hS
    by_contra! hLarge
    exact hNo ⟨S, by omega, hS⟩
  let H := univ.filter fun v => 6 ≤ bareDegree G v
  have hFive : H.card = 5 := by
    change H.card ≤ 5 at hHigh
    change ¬ H.card ≤ 4 at hFour
    omega
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    have hn : ¬6 ≤ bareDegree G v := fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)
    omega
  let c : AtMostFiveHigh.Context G H :=
    ⟨hG, hNo14, hFive, fun v hv => (mem_filter.mp hv).2, hLow⟩
  have hUpper := indepNum_le_thirteen_of_no_safe_fourteen hNo
  have hCases : G.indepNum = 9 ∨ G.indepNum = 10 ∨ 11 ≤ G.indepNum := by omega
  rcases hCases with h | h | h
  · exact c.independence_nine_impossible h
  · exact c.independence_ten_impossible h
  · exact c.large_independence_impossible h hUpper

#print axioms AtMostFiveHigh.Context.large_independence_impossible
#print axioms safe_fourteen_of_at_most_five_highs_of_independence_nine

end Erdos151.Order67
