import Order67PEmptySevenMixedPairFinish

/-! Exact leaf-count profiles after excluding the seven-hub internal pair. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

set_option maxHeartbeats 800000 in
open Classical in
theorem noP_seven_mixed_exact_leaf_profiles
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let z := (U.filter fun x => bareContacts G H x = 0).card
    let n (i : ℕ) := (X.filter fun x => bareContacts G U x = i).card
    (z = 0 ∧ ((n 0 = 0 ∧ n 1 = 5 ∧ n 2 = 1) ∨
              (n 0 = 1 ∧ n 1 = 3 ∧ n 2 = 2) ∨
              (n 0 = 2 ∧ n 1 = 1 ∧ n 2 = 3))) ∨
    (z = 1 ∧ ((n 0 = 0 ∧ n 1 = 6 ∧ n 2 = 0) ∨
              (n 0 = 1 ∧ n 1 = 4 ∧ n 2 = 1) ∨
              (n 0 = 2 ∧ n 1 = 2 ∧ n 2 = 2) ∨
              (n 0 = 3 ∧ n 1 = 0 ∧ n 2 = 3))) := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let Z := U.filter fun x => bareContacts G H x = 0
  let n (i : ℕ) := (X.filter fun x => bareContacts G U x = i).card
  have hU7 : U.card = 7 := hCount
  have hUH : U ⊆ H := filter_subset _ _
  have hX6 : X.card = 6 := by
    change (H \ U).card = 6
    rw [card_sdiff_of_subset hUH,hH,hU7]
  have hZ := (noP_seven_mixed_isolates_and_pairs hG hNo14 hH hLow hSpokes hAlpha hP hCount).1
  change Z.card ≤ 1 at hZ
  have hNo (a : Fin 67) (ha : a ∈ U) : bareContacts G U a = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨hbU,hab⟩ := mem_filter.mp hb
    exact noP_seven_mixed_no_internal_bare_pair hG hNo14 hH hLow hSpokes hAlpha hP
      hCount (hUH ha) (mem_filter.mp ha).2 (hUH hbU) (mem_filter.mp hbU).2 hab
  have hEach (a : Fin 67) (ha : a ∈ U) :
      bareContacts G X a = if a ∈ Z then 0 else 1 := by
    have h1 := noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes hAlpha hP
      (hUH ha) (mem_filter.mp ha).2
    have hh := bareContacts_partition (G := G) (I := H) (H := U) a
    rw [inter_eq_right.mpr hUH,hNo a ha] at hh
    change bareContacts G X a + 0 = bareContacts G H a at hh
    by_cases hz : a ∈ Z
    · have h0 := (mem_filter.mp hz).2
      simp [hz]
      omega
    · have hn : bareContacts G H a ≠ 0 := fun h => hz (mem_filter.mpr ⟨ha,h⟩)
      simp [hz]
      omega
  have hInc : (∑ a ∈ X, bareContacts G U a) + Z.card = 7 := by
    rw [sum_bareContacts_comm X U,sum_congr rfl hEach]
    have he : (∑ a ∈ U, (if a ∈ Z then 0 else 1)) = (U \ Z).card := by
      have hIf (a : Fin 67) (ha : a ∈ U) :
          (if a ∈ Z then (0 : ℕ) else 1) = if a ∉ Z then 1 else 0 := by
        by_cases hz : a ∈ Z <;> simp [hz]
      rw [sum_congr rfl hIf]
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      congr 1
      ext a
      simp
    rw [he]
    exact (card_sdiff_add_card_eq_card (show Z ⊆ U from filter_subset _ _)).trans hU7
  have hCap (a : Fin 67) (ha : a ∈ X) : bareContacts G U a ≤ 2 :=
    noP_seven_center_has_at_most_two_leaves hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (mem_sdiff.mp ha).1
  have hOne (a : Fin 67) (ha : a ∈ X) :
      (if bareContacts G U a = 0 then 1 else 0) +
      (if bareContacts G U a = 1 then 1 else 0) +
      (if bareContacts G U a = 2 then 1 else 0) = 1 := by
    have := hCap a ha
    split <;> split <;> split <;> omega
  have hVal (a : Fin 67) (ha : a ∈ X) :
      (if bareContacts G U a = 1 then 1 else 0) +
      (if bareContacts G U a = 2 then 2 else 0) = bareContacts G U a := by
    have := hCap a ha
    split <;> split <;> omega
  have hCountEq := sum_congr rfl hOne
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter] at hCountEq
  simp only [sum_const,smul_eq_mul,mul_one] at hCountEq
  change n 0 + n 1 + n 2 = X.card at hCountEq
  have hValEq := sum_congr rfl hVal
  rw [sum_add_distrib,← sum_filter,← sum_filter] at hValEq
  simp only [sum_const,smul_eq_mul,mul_one] at hValEq
  change n 1 + n 2 * 2 = ∑ a ∈ X, bareContacts G U a at hValEq
  change (Z.card = 0 ∧ ((n 0 = 0 ∧ n 1 = 5 ∧ n 2 = 1) ∨
    (n 0 = 1 ∧ n 1 = 3 ∧ n 2 = 2) ∨ (n 0 = 2 ∧ n 1 = 1 ∧ n 2 = 3))) ∨
    (Z.card = 1 ∧ ((n 0 = 0 ∧ n 1 = 6 ∧ n 2 = 0) ∨
    (n 0 = 1 ∧ n 1 = 4 ∧ n 2 = 1) ∨ (n 0 = 2 ∧ n 1 = 2 ∧ n 2 = 2) ∨
    (n 0 = 3 ∧ n 1 = 0 ∧ n 2 = 3)))
  omega

#print axioms noP_seven_mixed_exact_leaf_profiles

end Erdos151.Order67.ThirteenHighThirteen
