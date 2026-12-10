import Order67PEmptyMaximumBudget
import Order67PEmptySpokeOverlap
import Order67PEmptyWeightedExcess
import Order67ThirteenHighThirteenPSevenSupport

/-! The nine-selected-hub raw grade and weighted overlap contradiction. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)

open Classical in
theorem noP_nine_selected_eight_spoke_hubs_contradiction
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hAll : ∀ x ∈ I ∩ H, spokes G H x = 8)
    (hWidth : (I ∩ H).card = 9)
    (hTotal : (H.filter (fun y => spokes G H y = 8)).card = 9)
    (hOverlap : 3 * ((I ∩ H).filter (fun x => 0 < bareContacts G H x)).card ≤
      ∑ y ∈ lows H, bareContacts G I y * (bareContacts G I y - 2)) :
    False := by
  let S := I ∩ H
  let U := H.filter fun y => spokes G H y = 8
  let M := S.filter fun x => 0 < bareContacts G H x
  let E := ∑ y ∈ lows H, (bareContacts G I y - 2)
  let W := ∑ y ∈ lows H, bareContacts G I y * (bareContacts G I y - 2)
  change 3 * M.card ≤ W at hOverlap
  have hWidthS : S.card = 9 := hWidth
  have hTotalU : U.card = 9 := hTotal
  have hSelect : I ∩ U = S := by
    ext x
    constructor
    · intro hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_filter.mp (mem_inter.mp hx).2).1⟩
    · intro hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_filter.mpr ⟨(mem_inter.mp hx).2, hAll x hx⟩⟩
  have hBudget := noP_maximum_low_excess_budget hG hNo14 hH hLow hSpokes hAlpha hP hI hI13
  change 4 + U.card + (∑ x ∈ S, (7 - spokes G H x)) + E ≤ 2 * (I ∩ U).card at hBudget
  rw [hSelect, hWidthS, hTotalU] at hBudget
  have hE : E ≤ 5 := by omega
  have hContact (y : Fin 67) (hy : y ∈ lows H) : bareContacts G I y ≤ 5 := by
    exact (card_le_card (filter_subset_filter (Bare G y) (subset_univ I))).trans
      (hLow y (mem_sdiff.mp hy).2)
  have hSharp : W ≤ 23 := weighted_excess_le_twenty_three (lows H) (bareContacts G I) hContact hE
  have hW5 : W ≤ 5 * E := by
    have hSum : W ≤ ∑ y ∈ lows H, 5 * (bareContacts G I y - 2) :=
      sum_le_sum fun y hy => Nat.mul_le_mul_right _ (hContact y hy)
    rw [← mul_sum] at hSum
    exact hSum
  have hGrade (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x ≤ 8 + (if 0 < bareContacts G H x then 1 else 0) := by
    have hSp := hAll x hx
    have hCap := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha
      hP (mem_inter.mp hx).2 hSp
    have hSplit := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) x
    split <;> omega
  have hHigh := sum_le_sum hGrade
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    hWidthS, mul_one] at hHigh
  change (∑ x ∈ S, bareDegree G x) ≤ 72 + M.card at hHigh
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hLowSum : (∑ x ∈ I \ H, bareDegree G x) ≤ 20 := by
    have hSum := sum_le_sum (s := I \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at hSum
    omega
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  change (∑ x ∈ I \ (I ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
    ∑ x ∈ I, bareDegree G x at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hRaw := maximum_raw_sum_ge_ninety_five_add_low_excess (H := H) hNo14 hI hI13
  change 95 + E ≤ ∑ x ∈ I, bareDegree G x at hRaw
  omega

#print axioms noP_nine_selected_eight_spoke_hubs_contradiction

open Classical in
theorem selected_spoke_excess_count
    {G : SimpleGraph (Fin 67)} {I H M : Finset (Fin 67)}
    (hM : M ⊆ I) {q : ℕ}
    (hSpoke : ∀ u ∈ M, q ≤
      ∑ y ∈ (lows H).filter (Bare G u), (bareContacts G I y - 2)) :
    M.card * q ≤ ∑ y ∈ lows H, bareContacts G I y * (bareContacts G I y - 2) := by
  have hEach (y : Fin 67) (_ : y ∈ lows H) :
      (M.filter (fun u => Bare G u y)).card ≤ bareContacts G I y := by
    apply card_le_card
    intro u hu
    obtain ⟨huM, huy⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hM huM, huy.1.symm, fun ⟨z, hzy, hzu⟩ => huy.2 ⟨z, hzu, hzy⟩⟩
  have hSum := sum_le_sum hSpoke
  rw [sum_const, smul_eq_mul] at hSum
  exact hSum.trans (sum_spoke_excess_le_weighted M (lows H) (fun u y => Bare G u y)
    (bareContacts G I) hEach)

#print axioms selected_spoke_excess_count

open Classical in
theorem noP_nine_selected_hubs_of_qualifying_terminals
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hAll : ∀ x ∈ I ∩ H, spokes G H x = 8)
    (hWidth : (I ∩ H).card = 9)
    (hTotal : (H.filter (fun y => spokes G H y = 8)).card = 9)
    (hPure : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∉ H, G.Adj x y → Bare G x y)
    (hTerminal : ∀ {u v : Fin 67}, u ∈ I ∩ H → v ∈ H → Bare G u v →
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ v ∈ J ∧
        11 ≤ (J ∩ H.filter (fun x => spokes G H x = 8)).card +
          (((lows H).filter (Bare G u)) ∩ J).card) :
    False := by
  let U := H.filter fun x => spokes G H x = 8
  have hK : (I ∩ U).card = 9 := by
    have hEq : I ∩ U = I ∩ H := by
      ext x
      simp only [U, mem_inter, mem_filter]
      exact ⟨fun ⟨hxI,hxH,_⟩ => ⟨hxI,hxH⟩,
        fun ⟨hxI,hxH⟩ => ⟨hxI,hxH,hAll x (mem_inter.mpr ⟨hxI,hxH⟩)⟩⟩
    rw [hEq, hWidth]
  apply noP_nine_selected_eight_spoke_hubs_contradiction
    hG hNo14 hH hLow hSpokes hAlpha hP hI hI13 hAll hWidth hTotal
  rw [Nat.mul_comm]
  apply selected_spoke_excess_count (fun x hx => (mem_inter.mp (mem_filter.mp hx).1).1)
  intro u hu
  obtain ⟨huIH, hPositive⟩ := mem_filter.mp hu
  obtain ⟨v, hv⟩ := card_pos.mp hPositive
  obtain ⟨hvH, huv⟩ := mem_filter.mp hv
  obtain ⟨J, hJ, hvJ, hJBound⟩ := hTerminal huIH hvH huv
  have huJ : u ∉ J := fun h => hJ h hvJ huv.1.ne huv.1
  have hOverlap := noP_overlap_of_low_purity hG hNo14 hH hLow hSpokes hAlpha hP
    hI hJ (mem_inter.mp huIH).2 (hAll u huIH) (mem_inter.mp huIH).1 huJ hvH hvJ huv hPure
  change (I ∩ U).card + (J ∩ U).card + (((lows H).filter (Bare G u)) ∩ J).card ≤
    U.card + 8 + ∑ y ∈ (lows H).filter (Bare G u), (bareContacts G I y - 2) at hOverlap
  change 11 ≤ (J ∩ U).card + (((lows H).filter (Bare G u)) ∩ J).card at hJBound
  have hU9 : U.card = 9 := hTotal
  omega

#print axioms noP_nine_selected_hubs_of_qualifying_terminals

end Erdos151.Order67.ThirteenHighThirteen