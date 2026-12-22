import Order67PEmptySevenMixedIsolateAllSinglesFinish
import Order67PEmptySevenMixedIsolateTwoDoubles
import Order67PEmptySevenMixedIsolateThreeDoublesFinish

/-! Exclusion of exactly seven eight-spoke hubs when P is empty. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_seven_eight_spoke_hubs_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let Z := U.filter fun x => bareContacts G H x = 0
  let n (i : ℕ) := (X.filter fun x => bareContacts G U x = i).card
  have hProfiles := noP_seven_mixed_exact_leaf_profiles hG hNo14 hH hLow hSpokes hAlpha hP hCount
  change (Z.card = 0 ∧ _) ∨ (Z.card = 1 ∧
    ((n 0 = 0 ∧ n 1 = 6 ∧ n 2 = 0) ∨ (n 0 = 1 ∧ n 1 = 4 ∧ n 2 = 1) ∨
     (n 0 = 2 ∧ n 1 = 2 ∧ n 2 = 2) ∨ (n 0 = 3 ∧ n 1 = 0 ∧ n 2 = 3))) at hProfiles
  rcases hProfiles with ⟨hZero,_⟩ | ⟨hOne,hCases⟩
  · exact noP_seven_mixed_isolate_free_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (by simpa [Z,U,filter_filter,and_comm] using hZero)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Z.card by omega)
  obtain ⟨hzU,hz0⟩ := mem_filter.mp hz
  have hX6 : X.card = 6 := by
    change (H \ U).card = 6
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),hH,show U.card = 7 from hCount]
  rcases hCases with ⟨_,hB,_⟩ | ⟨_,hB,hA⟩ | ⟨hR,hB,hA⟩ | ⟨hR,_,hA⟩
  · have hEq : X.filter (fun x => bareContacts G U x = 1) = X :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [hX6]; exact hB.ge)
    exact noP_seven_mixed_isolate_all_singles_impossible hG hNo14 hH hLow hSpokes
      hAlpha hP hCount (fun x hx => by
        change x ∈ X at hx
        have hh : x ∈ X.filter (fun y => bareContacts G U y = 1) := hEq.symm ▸ hx
        exact (mem_filter.mp hh).2) z hzU hz0
  · obtain ⟨p,hp⟩ := card_pos.mp (show 0 < n 2 by omega)
    obtain ⟨hpX,hp2⟩ := mem_filter.mp hp
    exact noP_seven_mixed_isolate_one_double_impossible hG hNo14 hH hLow hSpokes
      hAlpha hP hCount z hzU hz0 p hpX hp2 hB
  · obtain ⟨p,hp⟩ := card_pos.mp (show 0 < n 2 by omega)
    obtain ⟨hpX,hp2⟩ := mem_filter.mp hp
    let B := X.filter (fun y => bareContacts G U y = 1)
    obtain ⟨s,hs,t,ht,hst⟩ := one_lt_card.mp (show 1 < B.card by change 1 < n 1; omega)
    obtain ⟨hsX,hs1⟩ := mem_filter.mp hs
    obtain ⟨htX,ht1⟩ := mem_filter.mp ht
    exact noP_seven_mixed_isolate_double_two_singles_two_inactives_impossible hG hNo14
      hH hLow hSpokes hAlpha hP hCount z hzU hz0 p hpX hp2 s hsX hs1 t htX ht1 hst hR.ge
  · exact noP_seven_mixed_isolate_no_222000 hG hNo14 hH hLow hSpokes hAlpha hP hCount
      z hzU hz0 hR hA

#print axioms noP_seven_eight_spoke_hubs_impossible
end Erdos151.Order67.ThirteenHighThirteen
