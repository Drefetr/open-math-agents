import Order67ElevenHighThirteenAfterNine
import Order67ElevenHighTwelveEightSpokes
import Order67ElevenHighTwelveInitial
import Order67ElevenHighTwelveNineRigidity

/-! Bare grade restrictions at independence twelve after bounding the low spokes. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem Context.twelve_spokes_eight (c : Context G H)
    (hAlpha : G.indepNum = 12) {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 8 :=
  c.twelve_spokes_eight_of_nine_rigid hAlpha (c.twelve_spokes_nine hAlpha)
    (fun _ hv hNine => c.twelve_nine_spokes_grade_of_bound hAlpha
      (c.twelve_spokes_nine hAlpha) hv hNine) hu

open Classical in
private theorem chosen_eight_spoke_sum_le {I : Finset (Fin 67)}
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) :
    (∑ v ∈ I ∩ H, spokes G H v) ≤
      7 * (I ∩ H).card + ((I ∩ H).filter fun v => spokes G H v = 8).card := by
  have hEach (v : Fin 67) (hv : v ∈ I ∩ H) :
      spokes G H v ≤ 7 + if spokes G H v = 8 then 1 else 0 := by
    have := hSpokes v (mem_inter.mp hv).2
    split <;> omega
  have hSum := sum_le_sum (s := I ∩ H) hEach
  rw [sum_add_distrib, ← sum_filter] at hSum
  simpa [Nat.mul_comm] using hSum

open Classical in
theorem Context.twelve_selected_eight_spokes_ge_two (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hSize : I.card = 12) :
    2 ≤ ((I ∩ H).filter fun v => spokes G H v = 8).card := by
  have hCap := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  change effective G I + _ ≤ 5 * (I \ H).card +
    (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card at hCap
  have hFloor := c.local_rank_floor hI (ordinary_local_of_maximum_independent hI
    (hSize.trans hAlpha.symm)) (by omega) (by omega)
  simp [rankFloor, hSize] at hFloor
  have hSum := chosen_eight_spoke_sum_le (I := I) hSpokes
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  omega

open Classical in
theorem Context.twelve_grade_twelve_spokes_le_five (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hGrade : bareDegree G u = 12) : spokes G H u ≤ 5 := by
  let B := univ.filter (Bare G u)
  have hB : B.card = 12 := hGrade
  have hI : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hWidth : (B ∩ H).card = bareContacts G H u := by
    have hEq : B ∩ H = H.filter (Bare G u) := by ext v; simp [B, and_comm]
    exact congrArg card hEq
  have hPart := bare_grade_spoke_split (G := G) (H := H) u
  obtain ⟨huOut, hRetain⟩ := bare_chain_retained_spoke_count (H := H) hI
    (EnlargementChain.refl B) (by omega)
  have hMark := c.marked_spoke_budget hI (mem_sdiff.mpr ⟨hu, huOut⟩)
  have hSum := chosen_eight_spoke_sum_le (I := B) hSpokes
  have hCount := card_filter_le (s := B ∩ H) (p := fun v => spokes G H v = 8)
  have hLow := card_sdiff_add_card_inter B H
  have hHigh := c.high_partition B
  have hFloor := c.local_rank_floor hI (ordinary_local_of_maximum_independent hI
    (hB.trans hAlpha.symm)) (by omega) (by omega)
  simp [rankFloor, hB] at hFloor
  omega

open Classical in
/-- A grade-eleven high has at most six spokes, and an eight-spoke high has grade at most nine. -/
theorem Context.twelve_grade_add_spokes_le_seventeen_of_eight_bound (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u + spokes G H u ≤ 17 := by
  by_contra! hAdd
  have hGradeCap (v : Fin 67) : bareDegree G v ≤ 12 := by
    simpa [hAlpha] using bare_degree_le_independence_number G v
  have hGradeHi := hGradeCap u
  have hSpoke := hSpokes u hu
  have hNotTwelve : bareDegree G u ≠ 12 := by
    intro h
    have := c.twelve_grade_twelve_spokes_le_five hAlpha hSpokes hu h
    omega
  let B := univ.filter (Bare G u)
  have hB : B.card = bareDegree G u := rfl
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hSize := (enlargement_chain_bounds hChain).1
  have hUpper := hI.card_le_indepNum
  have hBH : (B ∩ H).card = bareContacts G H u := by
    have hEq : B ∩ H = H.filter (Bare G u) := by ext v; simp [B, and_comm]
    exact congrArg card hEq
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  have hPart := bare_grade_spoke_split (G := G) (H := H) u
  obtain ⟨huOut, hRetain⟩ := bare_chain_retained_spoke_count (H := H) hI hChain (by omega)
  have hMark := c.marked_spoke_budget hI (mem_sdiff.mpr ⟨hu, huOut⟩)
  have hSum := chosen_eight_spoke_sum_le (I := I) hSpokes
  let K := (I ∩ H).filter fun v => spokes G H v = 8
  have hSub : K ⊆ I ∩ H := filter_subset _ _
  have hCount := card_le_card hSub
  have hLow := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hCases : I.card = 10 ∨ I.card = 11 ∨ I.card = 12 := by omega
  rcases hCases with h | h | h
  · simp [rankFloor, h] at hFloor
    have hRaw := c.retained_raw_budget (s := 12) hOld hI hChain (by omega)
      (fun v _ => hGradeCap v)
    omega
  · simp [rankFloor, h] at hFloor
    have hK : (I ∩ H).card ≤ K.card := by
      change (∑ v ∈ I ∩ H, spokes G H v) ≤ 7 * (I ∩ H).card + K.card at hSum
      omega
    have hAll : K = I ∩ H := eq_of_subset_of_card_le hSub hK
    have hGrade (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 11 := by
      have hvK : v ∈ K := hAll.symm ▸ hv
      have hEight := (mem_filter.mp hvK).2
      by_contra! hLarge
      have hTwelve := c.twelve_grade_twelve_spokes_le_five hAlpha hSpokes (mem_inter.mp hv).2
        (by have := hGradeCap v; omega)
      omega
    have hRaw := c.retained_raw_budget (s := 11) hOld hI hChain (by omega) hGrade
    omega
  · simp [rankFloor, h] at hFloor
    change (∑ v ∈ I ∩ H, spokes G H v) ≤ 7 * (I ∩ H).card + K.card at hSum
    omega

#print axioms Context.twelve_spokes_eight
#print axioms Context.twelve_selected_eight_spokes_ge_two
#print axioms Context.twelve_grade_add_spokes_le_seventeen_of_eight_bound

end Erdos151.Order67.ElevenHighThirteen
