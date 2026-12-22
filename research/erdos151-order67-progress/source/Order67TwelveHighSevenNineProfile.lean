import Order67TwelveHighTwelveNoEight

/-! The retained ten- and eleven-set profiles for a bare-degree-nine seven-spoke hub. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective bare_chain_retained_spoke_count retained_center_contact)
open ManyHigh (bareRow bare_row_cut markedShortage spokeDeficit)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem seven_loss_zero {I : Finset (Fin 67)} {v : Fin 67}
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (hZero : sevenSpokeLoss G H I = 0)
    (hv : v ∈ I ∩ H) : spokes G H v = 7 := by
  have hOne := single_le_sum (f := fun w => 7 - spokes G H w) (fun _ _ => Nat.zero_le _) hv
  change 7 - spokes G H v ≤ sevenSpokeLoss G H I at hOne
  have := hSpokes v (mem_inter.mp hv).2
  omega

open Classical in
theorem Context.nine_seven_local_eleven_profile (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 9)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 9) (hs : spokes G H u = 7)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hChain : EnlargementChain (bareRow G u) I 2) :
    (bareRow G u ∩ H) ⊆ I ∧ (I ∩ H).card = 6 ∧
      (∀ v ∈ I ∩ H, bareDegree G v = 9 ∧ spokes G H v = 7) ∧
      (∑ v ∈ univ \ I, (bareContacts G I v - 2)) = 5 := by
  let B := bareRow G u
  let S := I ∩ H
  have hB9 : B.card = 9 := hb
  have hSize := (enlargement_chain_bounds hChain).1
  change I.card = B.card + 2 at hSize
  have hI11 : I.card = 11 := by omega
  have hBHigh := (bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = bareDegree G u at hBHigh
  have hB2 : (B ∩ H).card = 2 := by omega
  obtain ⟨huI, hKeep⟩ := bare_chain_retained_spoke_count (H := H) hI hChain (by omega)
  have hFloor : 74 ≤ effective G I :=
    effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal hI11
  have hMark := c.no_eight_marked_budget hSpokes hI (mem_sdiff.mpr ⟨hu, huI⟩)
  have hZero : sevenSpokeLoss G H I = 0 := by omega
  have hGrade (v : Fin 67) (hv : v ∈ S) : bareDegree G v ≤ 9 :=
    hSeven v (mem_inter.mp hv).2 (seven_loss_zero hSpokes hZero hv)
  have hRaw := independent_bare_sum_high_low_cap (I := I) c.many.lowGrade hGrade
  change _ ≤ 5 * (I \ H).card + 9 * S.card at hRaw
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change S.card + ((B ∩ H) \ I).card ≤ (B ∩ H).card + 2 * 2 at hWidth
  have hCenter := centered_raw_bound hI huI
  have hMono : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hS6 : S.card = 6 := by omega
  have hRetained : B ∩ H ⊆ I := by
    intro v hv
    by_contra hvI
    have hh := card_pos.mpr ⟨v, mem_sdiff.mpr ⟨hv, hvI⟩⟩
    omega
  have hCountHigh : 2 ≤ bareContacts G S u := by
    rw [← hB2]
    exact card_le_card (show B ∩ H ⊆ S.filter (Bare G u) from fun v hv =>
      mem_filter.mpr ⟨mem_inter.mpr ⟨hRetained hv, (mem_inter.mp hv).2⟩,
        (mem_filter.mp (mem_inter.mp hv).1).2⟩)
  have hCut := bareContacts_partition (G := G) (I := I) (H := H) u
  change bareContacts G (I \ H) u + bareContacts G S u = bareContacts G I u at hCut
  have hTotal := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hTotal
  have hCost := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hExcess : (∑ v ∈ univ \ I, (bareContacts G I v - 2)) = 5 := by omega
  have hSum : 54 ≤ ∑ v ∈ S, bareDegree G v := by
    have hRawSplit := c.many.raw_partition_bound I
    change _ ≤ 5 * (I \ H).card + ∑ v ∈ S, bareDegree G v at hRawSplit
    omega
  refine ⟨hRetained, hS6, ?_, hExcess⟩
  intro v hv
  refine ⟨?_, seven_loss_zero hSpokes hZero hv⟩
  have hMax := hGrade v hv
  have hOther := sum_le_sum (s := S.erase v) (g := fun _ => 9)
    (fun w hw => hGrade w (mem_of_mem_erase hw))
  rw [sum_const, smul_eq_mul, card_erase_of_mem (show v ∈ S from hv), hS6] at hOther
  have hFull := sum_erase_add S (bareDegree G) hv
  omega

open Classical in
theorem Context.nine_seven_local_ten_profile (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hTop : ∀ v ∈ H, bareDegree G v ≤ 11)
    (hTen : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 5)
    (hEleven : ∀ v ∈ H, bareDegree G v = 11 → spokes G H v ≤ 4)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 9) (hs : spokes G H u = 7)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hChain : EnlargementChain (bareRow G u) I 1) :
    (bareRow G u ∩ H) ⊆ I ∧ (I ∩ H).card = 4 ∧
    ((I ∩ H).filter fun v => bareDegree G v = 11).card = 1 ∧
    ((I ∩ H).filter fun v => bareDegree G v = 10).card = 1 ∧
    (∀ v ∈ I ∩ H,
      (bareDegree G v = 11 ∧ spokes G H v = 4) ∨
      (bareDegree G v = 10 ∧ spokes G H v = 5) ∨
      (bareDegree G v = 9 ∧ spokes G H v = 7)) ∧
      (∑ v ∈ univ \ I, (bareContacts G I v - 2)) = 6 := by
  let B := bareRow G u
  let S := I ∩ H
  let P := S.filter fun v => bareDegree G v = 10
  let Q := S.filter fun v => bareDegree G v = 11
  let increase (v : Fin 67) := (if bareDegree G v = 10 then 1 else 0) +
    (if bareDegree G v = 11 then 2 else 0)
  let cost (v : Fin 67) := (if bareDegree G v = 10 then 2 else 0) +
    (if bareDegree G v = 11 then 3 else 0)
  have hB9 : B.card = 9 := hb
  have hSize := (enlargement_chain_bounds hChain).1
  change I.card = B.card + 1 at hSize
  have hI10 : I.card = 10 := by omega
  have hBHigh := (bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = bareDegree G u at hBHigh
  have hB2 : (B ∩ H).card = 2 := by omega
  obtain ⟨huI, hKeep⟩ := bare_chain_retained_spoke_count (H := H) hI hChain (by omega)
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hFull := (retained_center_contact hOld hI hChain (show 1 < B.card by omega)).2
  change B.card - 1 ≤ bareContacts G I u at hFull
  have hFloor : 63 ≤ effective G I :=
    effective_floor_at_local_ten c.many.fourFree c.many.no14 hI hLocal hI10
  have hMark := c.no_eight_marked_budget hSpokes hI (mem_sdiff.mpr ⟨hu, huI⟩)
  have hLoss : sevenSpokeLoss G H I ≤ 5 := by omega
  have hCenter := centered_raw_bound hI huI
  have hCap := independent_bare_sum_high_low_cap (I := I) c.many.lowGrade
    (fun v hv => hTop v (mem_inter.mp hv).2)
  change _ ≤ 5 * (I \ H).card + 11 * S.card at hCap
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change S.card + ((B ∩ H) \ I).card ≤ (B ∩ H).card + 2 * 1 at hWidth
  have hS4 : S.card = 4 := by omega
  have hRetained : B ∩ H ⊆ I := by
    intro v hv
    by_contra hvI
    have hh := card_pos.mpr ⟨v, mem_sdiff.mpr ⟨hv, hvI⟩⟩
    omega
  have hBounds (v : Fin 67) (hv : v ∈ S) :
      bareDegree G v ≤ 9 + increase v ∧ cost v ≤ 7 - spokes G H v := by
    have hvH := (mem_inter.mp hv).2
    have hMax := hTop v hvH
    by_cases h11 : bareDegree G v = 11
    · have hC := hEleven v hvH h11
      simp [increase, cost, h11]
      omega
    · by_cases h10 : bareDegree G v = 10
      · have hC := hTen v hvH h10
        simp [increase, cost, h10]
        omega
      · simp [increase, cost, h10, h11]
        omega
  have hIncrease : (∑ v ∈ S, increase v) = P.card + 2 * Q.card := by
    simp only [increase, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [Nat.mul_comm 2]
  have hCost : (∑ v ∈ S, cost v) = 2 * P.card + 3 * Q.card := by
    simp only [cost, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]
    rw [Nat.mul_comm 2, Nat.mul_comm 3]
  have hHigh := sum_le_sum (s := S) (fun v hv => (hBounds v hv).1)
  rw [sum_add_distrib, sum_const, smul_eq_mul, hIncrease, hS4] at hHigh
  have hSupply := sum_le_sum (s := S) (fun v hv => (hBounds v hv).2)
  rw [hCost] at hSupply
  change _ ≤ sevenSpokeLoss G H I at hSupply
  have hRaw := c.many.raw_partition_bound I
  change _ ≤ 5 * (I \ H).card + ∑ v ∈ S, bareDegree G v at hRaw
  have hQ : Q.card = 1 := by omega
  have hP : P.card = 1 := by omega
  have hIncreaseEq : (∑ v ∈ S, bareDegree G v) = ∑ v ∈ S, (9 + increase v) := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, hIncrease, hS4]
    omega
  have hCostEq : (∑ v ∈ S, cost v) = ∑ v ∈ S, (7 - spokes G H v) := by
    rw [hCost]
    change _ = sevenSpokeLoss G H I
    omega
  have hSum := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hSum
  have hSingle := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hE : (∑ v ∈ univ \ I, (bareContacts G I v - 2)) = 6 := by omega
  refine ⟨hRetained, hS4, hQ, hP, ?_, hE⟩
  intro v hv
  have hB := ((sum_eq_sum_iff_of_le (fun w hw => (hBounds w hw).1)).mp hIncreaseEq) v hv
  have hC := ((sum_eq_sum_iff_of_le (fun w hw => (hBounds w hw).2)).mp hCostEq) v hv
  have hMax := hSpokes v (mem_inter.mp hv).2
  by_cases h11 : bareDegree G v = 11
  · left
    simp [cost, h11] at hC
    omega
  · by_cases h10 : bareDegree G v = 10
    · right
      left
      simp [cost, h10] at hC
      omega
    · right
      right
      simp [increase, h11, h10] at hB
      simp [cost, h11, h10] at hC
      omega

open Classical in
theorem Context.eleven_four_bare_row_profile (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hTop : ∀ v ∈ H, bareDegree G v ≤ 11)
    (hTen : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 5)
    (hEleven : ∀ v ∈ H, bareDegree G v = 11 → spokes G H v ≤ 4)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 11) (hs : spokes G H u = 4)
    (hLocal : OrdinaryLocal G (bareRow G u)) :
    let B := bareRow G u
    let S := B ∩ H
    let W := (H \ B).erase u
    S.card = 7 ∧ W.card = 4 ∧
      (∀ v ∈ S, bareDegree G v = 9 ∧ 6 ≤ spokes G H v) ∧
      (∃ p ∈ S, spokes G H p = 7) ∧
      (∑ w ∈ W, (2 - bareContacts G S w)) ≤ 1 ∧
      (∀ w ∈ W, bareContacts G S w ≤ 2) := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have hB11 : B.card = 11 := hb
  have hB : G.IsIndepSet B := bare_row_independent u
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have huOmit : u ∈ H \ B := mem_sdiff.mpr ⟨hu, huB⟩
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change S.card + spokes G H u = bareDegree G u at hCut
  have hS7 : S.card = 7 := by omega
  have hPart := card_sdiff_add_card_inter B H
  change (B \ H).card + S.card = B.card at hPart
  have hOmit := card_sdiff_add_card_inter H B
  rw [inter_comm H B, c.twelve] at hOmit
  change (H \ B).card + S.card = 12 at hOmit
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem huOmit]
    omega
  have hFloor : 74 ≤ effective G B := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hB hLocal hB11
  have hBundle := c.many.marked_budget hB huOmit
  rw [c.twelve] at hBundle
  have hKeep := bare_row_low_contacts (G := G) (H := H) (u := u)
  change spokes G H u ≤ bareContacts G (B \ H) u at hKeep
  have hComparison : spokeDeficit G H B = sevenSpokeLoss G H B + S.card := by
    calc
      _ = ∑ v ∈ S, ((7 - spokes G H v) + 1) := sum_congr rfl fun v hv => by
        have hC := hSpokes v (mem_inter.mp hv).2
        omega
      _ = _ := by simp [S, sevenSpokeLoss, sum_add_distrib]
  have hShort : sevenSpokeLoss G H B + (∑ w ∈ W, (2 - bareContacts G S w)) ≤ 1 := by
    change effective G B + bareContacts G (B \ H) u + spokeDeficit G H B +
      (∑ w ∈ W, (2 - bareContacts G S w)) ≤ 5 * B.card + 2 * 12 + S.card at hBundle
    omega
  have hSpoke (v : Fin 67) (hv : v ∈ S) : 6 ≤ spokes G H v := by
    have hOne := single_le_sum (f := fun w => 7 - spokes G H w) (fun _ _ => Nat.zero_le _) hv
    change 7 - spokes G H v ≤ sevenSpokeLoss G H B at hOne
    omega
  have hGrade (v : Fin 67) (hv : v ∈ S) : bareDegree G v ≤ 9 := by
    have hvH := (mem_inter.mp hv).2
    have hMax := hTop v hvH
    have hC := hSpoke v hv
    by_cases hb : bareDegree G v = 11
    · have := hEleven v hvH hb
      omega
    · by_cases hb : bareDegree G v = 10
      · have := hTen v hvH hb
        omega
      · omega
  have hRaw := independent_bare_sum_high_low_cap (I := B) c.many.lowGrade hGrade
  change _ ≤ 5 * (B \ H).card + 9 * S.card at hRaw
  have hCenter : bareContacts G B u = 11 := by
    change (B.filter (Bare G u)).card = 11
    have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
    rw [filter_eq_self.mpr hOld, hB11]
  have hCharged := centered_raw_bound hB huB
  have hGradeSum : 63 ≤ ∑ v ∈ S, bareDegree G v := by
    have hRawSplit := c.many.raw_partition_bound B
    change _ ≤ 5 * (B \ H).card + ∑ v ∈ S, bareDegree G v at hRawSplit
    omega
  refine ⟨hS7, hW4, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hCap := hGrade v hv
    have hRest := sum_le_sum (s := S.erase v) (g := fun _ => 9)
      (fun w hw => hGrade w (mem_of_mem_erase hw))
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hS7] at hRest
    have hFull := sum_erase_add S (bareDegree G) hv
    exact ⟨by omega, hSpoke v hv⟩
  · by_contra! hNo
    have hOne (v : Fin 67) (hv : v ∈ S) : 1 ≤ 7 - spokes G H v := by
      have hNe := hNo v hv
      have hCap := hSpokes v (mem_inter.mp hv).2
      omega
    have hSum := sum_le_sum hOne
    rw [sum_const, smul_eq_mul, mul_one] at hSum
    change S.card ≤ sevenSpokeLoss G H B at hSum
    omega
  · change (∑ w ∈ W, (2 - bareContacts G S w)) ≤ 1
    omega
  · intro w hw
    change bareContacts G S w ≤ 2
    obtain ⟨hne, hwOut⟩ := mem_erase.mp hw
    have hBoth := effective_sum_add_two_excess_le_bare_sum hB huB (mem_sdiff.mp hwOut).2 hne.symm
    change effective G B + (bareContacts G B u - 2) + (bareContacts G B w - 2) ≤ _ at hBoth
    have hWide : bareContacts G S w ≤ bareContacts G B w :=
      card_le_card (filter_subset_filter _ inter_subset_left)
    omega

#print axioms Context.nine_seven_local_eleven_profile
#print axioms Context.nine_seven_local_ten_profile
#print axioms Context.eleven_four_bare_row_profile

end Erdos151.Order67.TwelveHighUpper
