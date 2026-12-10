import Order67PEmptyLowPuritySuccessors

/-! The first local profile exclusion for the large eight-spoke class. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (spokes effective)
open Erdos151.Order67 (bareRemainingExcess)
open Erdos151.Order67.ManyHigh (spokeDeficit)
open Erdos151.Order67.TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
/-- When at least eleven highs have eight low spokes, a local ten-set cannot
retain seven low spokes of an omitted eight-spoke centre with width at most 3. -/
theorem noP_large_eight_spoke_ten_profile_false
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hA : 11 ≤ (H.filter fun v => spokes G H v = 8).card)
    {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hLocal : OrdinaryLocal G I)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (huI : u ∉ I)
    (hWidth : (I ∩ H).card ≤ 3)
    (hRetain : 7 ≤ bareContacts G (I \ H) u) : False := by
  let U := H.filter fun v => spokes G H v = 8
  let k := (I ∩ U).card
  let δ := ∑ v ∈ I ∩ H, (7 - spokes G H v)
  have hk : k ≤ 3 := by
    have hkWidth : k ≤ (I ∩ H).card := by
      apply card_le_card
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1,
        (mem_filter.mp (mem_inter.mp hx).2).1⟩
    omega
  have hFloor : 63 ≤ effective G I :=
    effective_floor_at_local_ten hG hNo14 hI hLocal hI10
  have hMarked := noP_marked_eight_spoke_budget hG hNo14 hH hLow hSpokes
    hAlpha hP hI huH hu8 huI hFloor
  have hMarked' : 63 + U.card + bareContacts G (I \ H) u + δ +
      bareRemainingExcess G H I u ≤ 5 * I.card + 27 + 2 * (I ∩ U).card := by
    simpa [U, δ] using hMarked
  have hUCount : 11 ≤ U.card := by simpa [U] using hA
  have hkLower : 2 ≤ k := by
    have hRem : 0 ≤ bareRemainingExcess G H I u := Nat.zero_le _
    omega
  have hRaw := noP_raw_sum_selected_U_discount (I := I)
    hG hNo14 hH hLow hSpokes hAlpha hP
  change (∑ v ∈ I, bareDegree G v) + k ≤
      5 * I.card + 5 * (I ∩ H).card + δ at hRaw
  have hCenterMono : bareContacts G (I \ H) u ≤ bareContacts G I u := by
    unfold bareContacts
    exact card_le_card (filter_subset_filter _ sdiff_subset)
  have hCenterExcess : 5 ≤ bareContacts G I u - 2 := by omega
  have hRawLower := raw_sum_ge_floor_add_center_excess hI huI hFloor
  have hRawLower' : 68 ≤ (∑ v ∈ I, bareDegree G v) := by omega
  have hDeltaUpper : δ ≤ 2 * k - 4 := by
    have hRem : 0 ≤ bareRemainingExcess G H I u := Nat.zero_le _
    omega
  have hRawUpper : (∑ v ∈ I, bareDegree G v) ≤ 65 + δ - k := by omega
  omega

#print axioms noP_large_eight_spoke_ten_profile_false

end Erdos151.Order67.ThirteenHighThirteen
