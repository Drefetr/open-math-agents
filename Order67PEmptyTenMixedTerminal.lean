import Order67PEmptyGradeCaps
import Order67PEmptyQualifyingTerminal

/-! Exact terminal counts at a mixed edge with ten eight-spoke highs. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)

open Classical in
theorem noP_ten_mixed_terminal_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hTotal : (H.filter (fun y => spokes G H y = 8)).card = 10)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      v ∈ J ∧ u ∉ J ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧ (J ∩ U).card = 6 ∧
        bareContacts G (J \ H) u = 5 ∧
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 0 ∧ bareRemainingExcess G H J u = 0 := by
  let U := H.filter fun y => spokes G H y = 8
  obtain ⟨hGrade,hNear⟩ := noP_grade_caps_of_nine_eight_spoke_highs
    hG hNo14 hH hLow hSpokes hAlpha hP (by rw [hTotal]; decide)
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hn10,hn13,ht,hr⟩ :=
    noP_eight_spoke_cone_terminal_keeps_high hG hNo14 hH hLow hSpokes hAlpha hP hu hu8 hv huv
  let S := J ∩ H
  let k := (J ∩ U).card
  let r := bareContacts G (J \ H) u
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let B := ∑ x ∈ J, bareDegree G x
  let E := bareRemainingExcess G H J u
  have hRaw := noP_double_raw_grade_budget (I := J) hG hNo14 hH hLow hSpokes hAlpha hP hGrade hNear
  change 2 * B + 2 * k ≤ 10 * J.card + 10 * S.card + δ at hRaw
  change 17 ≤ J.card + r at hr
  change S.card + 17 ≤ 2 * J.card at ht
  have hCenter := effective_add_center_excess_le_raw (H := H) hJ huJ
  change effective G J + (r - 2) ≤ B at hCenter
  have hV : v ∉ J ∩ U := fun h => hv8 (mem_filter.mp (mem_inter.mp h).2).2
  have hk : k + 1 ≤ S.card := by
    have hSub : insert v (J ∩ U) ⊆ S := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨hvJ,hv⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
    have hC := card_le_card hSub
    rw [card_insert_of_notMem hV] at hC
    exact hC
  have hUM : U.card = 10 := hTotal
  have budget (f : ℕ) (hf : f ≤ effective G J) :
      f + 10 + r + δ + E ≤ 5 * J.card + 27 + 2 * k := by
    have hm := noP_marked_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP hJ hu hu8 huJ hf
    change f + U.card + r + δ + E ≤ 5 * J.card + 27 + 2 * k at hm
    rw [hUM] at hm
    exact hm
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    have := budget 63 hf
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have := budget 74 hf
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hm := budget 84 hf
    have ht7 : S.card = 7 := by omega
    have hk6 : k = 6 := by omega
    have hr5 : r = 5 := by omega
    have hδ : δ = 0 := by omega
    have hE : E = 0 := by omega
    exact ⟨J,hJ,hLocal,hvJ,huJ,h,ht7,hk6,hr5,hδ,hE⟩
  · have hf : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ h
    have := budget 95 hf
    omega

#print axioms noP_ten_mixed_terminal_profile

open Classical in
theorem noP_ten_mixed_terminal_other_highs_saturated
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hTotal : (H.filter (fun y => spokes G H y = 8)).card = 10)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (huJ : u ∉ J)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hSize : J.card = 12)
    (hRetain : 5 ≤ bareContacts G (J \ H) u)
    (hK : (J ∩ H.filter (fun y => spokes G H y = 8)).card ≤ 6) :
    ∀ y ∈ (H \ J).erase u,
      (if spokes G H y = 8 then 1 else 2) ≤ bareContacts G (J ∩ H) y := by
  let U := H.filter fun y => spokes G H y = 8
  let Y := (H \ J).erase u
  let short (y : Fin 67) := 2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0)
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hSize
  have hBudget := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP
    hJ hu huJ hFloor
  change 84 + U.card + bareContacts G (J \ H) u + _ + _ + (∑ y ∈ Y, short y) ≤
    5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (J ∩ U).card at hBudget
  have huCount : U.card = 10 := hTotal
  rw [huCount, hSize, if_pos hu8] at hBudget
  change (J ∩ U).card ≤ 6 at hK
  intro y hy
  have hyH := (mem_sdiff.mp (mem_erase.mp hy).2).1
  have hZero : short y = 0 := by
    have hLe := single_le_sum (s := Y) (f := short) (fun _ _ => Nat.zero_le _) hy
    omega
  by_cases h8 : spokes G H y = 8
  · have hyU : y ∈ U := mem_filter.mpr ⟨hyH,h8⟩
    simp only [short, if_pos hyU] at hZero
    rw [if_pos h8]
    omega
  · have hyU : y ∉ U := fun h => h8 (mem_filter.mp h).2
    simp only [short, if_neg hyU, Nat.sub_zero] at hZero
    rw [if_neg h8]
    omega

#print axioms noP_ten_mixed_terminal_other_highs_saturated

end Erdos151.Order67.ThirteenHighThirteen
