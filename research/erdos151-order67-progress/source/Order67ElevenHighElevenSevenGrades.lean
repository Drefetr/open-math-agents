import Order67ElevenHighThirteenAfterNine

/-! Grade bounds at independence eleven after excluding eight spokes. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem seven_spoke_sum_and_deficit {S : Finset (Fin 67)}
    (hSpoke : ∀ v ∈ S, spokes G H v ≤ 7) :
    (∑ v ∈ S, spokes G H v) + (∑ v ∈ S, (7 - spokes G H v)) = 7 * S.card := by
  rw [← sum_add_distrib]
  calc
    _ = ∑ _v ∈ S, 7 := sum_congr rfl fun v hv => Nat.add_sub_of_le (hSpoke v hv)
    _ = _ := by simp [Nat.mul_comm]

open Classical in
theorem Context.seven_spoke_marked_deficit_cap (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u +
      (∑ v ∈ I ∩ H, (7 - spokes G H v)) +
      (∑ v ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) v)) ≤ 5 * I.card + 22 := by
  have hMark := c.marked_spoke_budget hI hu
  have hSum := seven_spoke_sum_and_deficit (S := I ∩ H) fun v hv =>
    hSpokes v (mem_inter.mp hv).2
  have hLow := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  omega

open Classical in
theorem Context.seven_spoke_deficit_cap (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) :
    effective G I + (∑ v ∈ I ∩ H, (7 - spokes G H v)) ≤ 5 * I.card + 22 := by
  have hMark := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  change effective G I + _ ≤ 5 * (I \ H).card +
    (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card at hMark
  have hSum := seven_spoke_sum_and_deficit (S := I ∩ H) fun v hv =>
    hSpokes v (mem_inter.mp hv).2
  have hLow := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  omega

open Classical in
theorem Context.eleven_seven_spoke_exists (c : Context G H) (hAlpha : G.indepNum = 11)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) : ∃ v ∈ H, spokes G H v = 7 := by
  by_contra! hNone
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hSize := hMax.card_eq
  have hLocal := ordinary_local_of_maximum_independent hI hSize
  have hWidth := c.maximum_four_highs (by omega) (by omega) hI hSize
  have hCap := c.effective_rank_cap (s := 6) hI
    (fun v hv => by
      have hvH := (mem_inter.mp hv).2
      have := hSpokes v hvH
      have := hNone v hvH
      omega)
  have hLow := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  rw [hSize, hAlpha] at hFloor
  simp [rankFloor] at hFloor
  omega

open Classical in
private theorem bare_neighborhood_high_contacts (u : Fin 67) :
    ((univ.filter (Bare G u)) ∩ H).card = bareContacts G H u := by
  have hEq : (univ.filter (Bare G u)) ∩ H = H.filter (Bare G u) := by
    ext v
    simp [and_comm]
  exact congrArg card hEq

open Classical in
theorem Context.eleven_grade_eleven_spokes_le_three (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {u : Fin 67} (hu : u ∈ H) (hGrade : bareDegree G u = 11) : spokes G H u ≤ 3 := by
  let B := univ.filter (Bare G u)
  have hB : B.card = 11 := hGrade
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hLocal := ordinary_local_of_maximum_independent hInd (hB.trans hAlpha.symm)
  have hFloor := c.local_rank_floor hInd hLocal (by omega) (by omega)
  simp [rankFloor, hB] at hFloor
  obtain ⟨huB, hRetain⟩ := bare_chain_retained_spoke_count (H := H) hInd
    (EnlargementChain.refl B) (by omega)
  have hCap := c.seven_spoke_marked_deficit_cap hSpokes hInd (mem_sdiff.mpr ⟨hu, huB⟩)
  omega

open Classical in
private theorem Context.ten_selected_grade_le_ten_of_six_retained (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hRank : I.card = 10) (hu : u ∈ H \ I) (hKeep : 6 ≤ bareContacts G (I \ H) u) :
    ∀ v ∈ I ∩ H, bareDegree G v ≤ 10 := by
  intro v hv
  by_contra! hTooLarge
  have hTop := bare_degree_le_independence_number G v
  have hvH := (mem_inter.mp hv).2
  have hSmall := c.eleven_grade_eleven_spokes_le_three hAlpha hSpokes hvH (by omega)
  have hCharged := single_le_sum (s := I ∩ H) (f := fun w => 7 - spokes G H w)
    (fun _ _ => Nat.zero_le _) hv
  have hCap := c.seven_spoke_marked_deficit_cap hSpokes hI hu
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  simp [rankFloor, hRank] at hFloor
  omega

open Classical in
theorem Context.eleven_grade_ten_spokes_le_five (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {u : Fin 67} (hu : u ∈ H) (hGrade : bareDegree G u = 10) : spokes G H u ≤ 5 := by
  by_contra! hMany
  let B := univ.filter (Bare G u)
  have hB : B.card = 10 := hGrade
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hSize : I.card = B.card + m := (enlargement_chain_bounds hChain).1
  rw [hB] at hSize
  have hUpper := hI.card_le_indepNum
  have hPart := bare_grade_spoke_split (G := G) (H := H) u
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [show (B ∩ H).card = bareContacts G H u from bare_neighborhood_high_contacts u] at hWidth
  have hCut := card_sdiff_add_card_inter I H
  have hm : m < bareDegree G u := by omega
  obtain ⟨huI, hRetain⟩ := bare_chain_retained_spoke_count (H := H) hI hChain hm
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hCap := c.seven_spoke_marked_deficit_cap hSpokes hI huOut
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 10 ∨ I.card = 11 := by omega
  rcases hCases with h | h
  · simp [rankFloor, h] at hFloor
    have hGradeI := c.ten_selected_grade_le_ten_of_six_retained hAlpha hSpokes hI hLocal
      h huOut (by omega)
    have hRaw := c.retained_raw_budget (C := B) (u := u) (s := 10)
      (fun _ hv => (mem_filter.mp hv).2) hI hChain (show m < B.card from hm) hGradeI
    change effective G I + (B.card - m - 2) ≤ _ at hRaw
    rw [hB] at hRaw
    omega
  · simp [rankFloor, h] at hFloor
    omega

theorem Context.eleven_grade_add_spokes_le_sixteen_of_spokes_le_seven
    (c : Context G H) (hAlpha : G.indepNum = 11)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u + spokes G H u ≤ 16 := by
  have hTop := bare_degree_le_independence_number G u
  have hCap := hSpokes u hu
  by_cases hGrade11 : bareDegree G u = 11
  · have := c.eleven_grade_eleven_spokes_le_three hAlpha hSpokes hu hGrade11
    omega
  by_cases hGrade10 : bareDegree G u = 10
  · have := c.eleven_grade_ten_spokes_le_five hAlpha hSpokes hu hGrade10
    omega
  omega

open Classical in
theorem Context.eleven_seven_spoke_grade_le_eight (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) : bareDegree G u ≤ 8 := by
  by_contra! hLarge
  have hSum := c.eleven_grade_add_spokes_le_sixteen_of_spokes_le_seven hAlpha hSpokes hu
  have hGrade : bareDegree G u = 9 := by omega
  let B := univ.filter (Bare G u)
  have hB : B.card = 9 := hGrade
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hSize : I.card = B.card + m := (enlargement_chain_bounds hChain).1
  rw [hB] at hSize
  have hUpper := hI.card_le_indepNum
  have hPart := bare_grade_spoke_split (G := G) (H := H) u
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [show (B ∩ H).card = bareContacts G H u from bare_neighborhood_high_contacts u] at hWidth
  have hCut := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hm : m < bareDegree G u := by omega
  obtain ⟨huI, hRetain⟩ := bare_chain_retained_spoke_count (H := H) hI hChain hm
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 := by omega
  rcases hCases with h | h | h
  · simp [rankFloor, h] at hFloor
    have hRaw := c.retained_raw_budget (C := B) (u := u) (s := 11)
      (fun _ hv => (mem_filter.mp hv).2) hI hChain (show m < B.card from hm)
      (fun v _ => (bare_degree_le_independence_number G v).trans hAlpha.le)
    change effective G I + (B.card - m - 2) ≤ _ at hRaw
    rw [hB] at hRaw
    omega
  · simp [rankFloor, h] at hFloor
    have hGradeI := c.ten_selected_grade_le_ten_of_six_retained hAlpha hSpokes hI hLocal
      h huOut (by omega)
    have hCap := c.seven_spoke_marked_deficit_cap hSpokes hI huOut
    have hDouble (v : Fin 67) (hv : v ∈ I ∩ H) :
        2 * bareDegree G v ≤ 18 + (7 - spokes G H v) := by
      have hUpper := hGradeI v hv
      by_cases hTen : bareDegree G v = 10
      · have := c.eleven_grade_ten_spokes_le_five hAlpha hSpokes (mem_inter.mp hv).2 hTen
        omega
      · omega
    have hSel := sum_le_sum (s := I ∩ H) hDouble
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hSel
    have hRawPart := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
    rw [sdiff_inter_self_left I H] at hRawPart
    have hLow := c.low_raw_cap (J := I \ H)
      (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
    obtain ⟨_, hFull⟩ := retained_center_contact (C := B) (u := u)
      (fun _ hv => (mem_filter.mp hv).2) hI hChain (show m < B.card from hm)
    change B.card - m ≤ bareContacts G I u at hFull
    rw [hB] at hFull
    have hExcess := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
    omega
  · simp [rankFloor, h] at hFloor
    have hCap := c.bare_chain_raw_add_spoke_budget (s := 16) hu hI hChain hm
      (fun v hv => c.eleven_grade_add_spokes_le_sixteen_of_spokes_le_seven
        hAlpha hSpokes (mem_inter.mp hv).2)
    omega

theorem Context.eleven_grade_add_spokes_le_fifteen_of_spokes_le_seven
    (c : Context G H) (hAlpha : G.indepNum = 11)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) {u : Fin 67} (hu : u ∈ H) :
    bareDegree G u + spokes G H u ≤ 15 := by
  have hTop := bare_degree_le_independence_number G u
  have hCap := hSpokes u hu
  by_cases hGrade11 : bareDegree G u = 11
  · have := c.eleven_grade_eleven_spokes_le_three hAlpha hSpokes hu hGrade11
    omega
  by_cases hGrade10 : bareDegree G u = 10
  · have := c.eleven_grade_ten_spokes_le_five hAlpha hSpokes hu hGrade10
    omega
  by_cases hSeven : spokes G H u = 7
  · have := c.eleven_seven_spoke_grade_le_eight hAlpha hSpokes hu hSeven
    omega
  omega

#print axioms Context.eleven_seven_spoke_exists
#print axioms Context.eleven_grade_add_spokes_le_fifteen_of_spokes_le_seven

private theorem bare_symm_seven {u v : Fin 67} (huv : Bare G u v) : Bare G v u :=
  ⟨huv.1.symm, fun ⟨w, hwv, hwu⟩ => huv.2 ⟨w, hwu, hwv⟩⟩

open Classical in
theorem Context.eleven_grade_eleven_spokes_eq_one (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {u : Fin 67} (hu : u ∈ H) (hGrade : bareDegree G u = 11) : spokes G H u = 1 := by
  let B := univ.filter (Bare G u)
  let S := B ∩ H
  let U := (H \ B).erase u
  have hB : B.card = 11 := hGrade
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hLocal := ordinary_local_of_maximum_independent hInd (hB.trans hAlpha.symm)
  have hFloor := c.local_rank_floor hInd hLocal (by omega) (by omega)
  simp [rankFloor, hB] at hFloor
  obtain ⟨huB, hRetain⟩ := bare_chain_retained_spoke_count (H := H) hInd
    (EnlargementChain.refl B) (by omega)
  have huOut : u ∈ H \ B := mem_sdiff.mpr ⟨hu, huB⟩
  have hCap := c.seven_spoke_marked_deficit_cap hSpokes hInd huOut
  change effective G B + bareContacts G (B \ H) u +
    (∑ v ∈ S, (7 - spokes G H v)) +
    (∑ v ∈ U, (2 - bareContacts G S v)) ≤ 5 * B.card + 22 at hCap
  have hPart := bare_grade_spoke_split (G := G) (H := H) u
  have hS : S.card = bareContacts G H u := bare_neighborhood_high_contacts u
  have hHigh : (H \ B).card + S.card = 11 := c.high_partition B
  have hU : U.card + 1 = spokes G H u := by
    have hErase : U.card = (H \ B).card - 1 := card_erase_of_mem huOut
    have hPos := card_pos.mpr ⟨u, huOut⟩
    omega
  have hZero (v : Fin 67) (hv : v ∈ S) (hv7 : spokes G H v = 7) :
      bareContacts G U v = 0 := by
    have hvH := (mem_inter.mp hv).2
    have hSum := c.eleven_grade_add_spokes_le_fifteen_of_spokes_le_seven hAlpha hSpokes hvH
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v
    have hvu := bare_symm_seven (mem_filter.mp (mem_inter.mp hv).1).2
    have hEmpty : U.filter (Bare G v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      have hwU := (mem_filter.mp hw).1
      obtain ⟨hwNe, hwOut⟩ := mem_erase.mp hwU
      have hTwo : 1 < bareContacts G H v :=
        one_lt_card.mpr ⟨w, mem_filter.mpr ⟨(mem_sdiff.mp hwOut).1, (mem_filter.mp hw).2⟩,
          u, mem_filter.mpr ⟨hu, hvu⟩, hwNe⟩
      omega
    simp [bareContacts, hEmpty]
  have hCross (k : Nat) (hk : U.card ≤ k) :
      (∑ w ∈ U, bareContacts G S w) ≤ k * (∑ v ∈ S, (7 - spokes G H v)) := by
    rw [sum_bareContacts_comm (G := G) U S, mul_sum]
    apply sum_le_sum
    intro v hv
    by_cases hv7 : spokes G H v = 7
    · simp [hZero v hv hv7, hv7]
    · have hPos : 1 ≤ 7 - spokes G H v := by
        have := hSpokes v (mem_inter.mp hv).2
        omega
      have hCard : bareContacts G U v ≤ U.card := card_filter_le _ _
      exact (hCard.trans hk).trans (by simpa using Nat.mul_le_mul_left k hPos)
  have hLedger := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S U
  by_contra hNot
  have hCases : spokes G H u = 2 ∨ spokes G H u = 3 := by omega
  rcases hCases with h | h
  · have hBound := hCross 1 (by omega)
    simp only [one_mul] at hBound
    omega
  · have hBound := hCross 2 (by omega)
    omega

open Classical in
private theorem Context.eleven_no_nine_of_width_two_under_star (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {u : Fin 67} (hu : u ∈ H) (hStar : ∀ v ∈ H, v ≠ u → Bare G u v)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ9 : J.card = 9)
    (hJWidth : (J ∩ H).card ≤ 2) : False := by
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hJ
  have hSize := (enlargement_chain_bounds hChain).1
  have hHigh := enlargement_chain_high_count (H := H) hChain
  have hUpper := hI.card_le_indepNum
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCut := card_sdiff_add_card_inter I H
  have hCap : effective G I ≤ 5 * I.card + 2 * (I ∩ H).card + 2 ∨
      effective G I ≤ 5 * I.card + 6 := by
    by_cases huI : u ∈ I
    · right
      have hSub : I ∩ H ⊆ {u} := by
        intro v hv
        obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
        by_contra hNe
        have hvu : v ≠ u := fun h => hNe (mem_singleton.mpr h)
        exact hI huI hvI hvu.symm (hStar v hvH hvu).1
      have hWidth : (I ∩ H).card ≤ 1 := by simpa using card_le_card hSub
      have hRawCap := c.raw_rank_cap (I := I)
      rw [hAlpha] at hRawCap
      have hRaw := bareDegree_sum_eq_effective_add_excess hI
      change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
      omega
    · left
      have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
      have hZero (v : Fin 67) (hv : v ∈ (H \ I).erase u) :
          min (bareContacts G (I ∩ H) v) 2 = 0 := by
        obtain ⟨hvu, hvOut⟩ := mem_erase.mp hv
        have hvH := (mem_sdiff.mp hvOut).1
        have hEmpty : (I ∩ H).filter (Bare G v) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro w hw
          obtain ⟨hwS, hvw⟩ := mem_filter.mp hw
          obtain ⟨hwI, hwH⟩ := mem_inter.mp hwS
          have hwu : w ≠ u := fun h => huI (h ▸ hwI)
          exact hvw.2 ⟨u, (hStar v hvH hvu).1, (hStar w hwH hwu).1⟩
        simp [bareContacts, hEmpty]
      have hCross : (∑ v ∈ H \ I, min (bareContacts G (I ∩ H) v) 2) ≤ 2 := by
        rw [← sum_erase_add _ _ huOut, sum_congr rfl hZero]
        simp
      have hLow := c.low_raw_cap (J := I \ H)
        (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
      have hSum : (∑ v ∈ I ∩ H, spokes G H v) ≤ 7 * (I ∩ H).card := by
        simpa [Nat.mul_comm] using sum_le_sum (s := I ∩ H)
          (fun v hv => hSpokes v (mem_inter.mp hv).2)
      have hEff := effective_sum_le_capped_high_contacts (H := H) hI
      change effective G I ≤ (∑ v ∈ I \ H, bareDegree G v) +
        (∑ v ∈ I ∩ H, spokes G H v) +
        (∑ v ∈ H \ I, min (bareContacts G (I ∩ H) v) 2) at hEff
      omega
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 := by omega
  rcases hCap with hCap | hCap <;>
    rcases hCases with h | h | h <;> simp [rankFloor, h] at hFloor <;> omega

open Classical in
theorem Context.eleven_bare_grade_le_ten_of_spokes_le_seven (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≤ 10 := by
  by_contra! hLarge
  have hTop := bare_degree_le_independence_number G u
  have hu11 : bareDegree G u = 11 := by omega
  have hu1 := c.eleven_grade_eleven_spokes_eq_one hAlpha hSpokes hu hu11
  have hPart := bare_grade_spoke_split (G := G) (H := H) u
  have hStar : ∀ v ∈ H, v ≠ u → Bare G u v := by
    have hSub : H.filter (Bare G u) ⊆ H.erase u := by
      intro v hv
      obtain ⟨hvH, huv⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨huv.1.ne.symm, hvH⟩
    have hEq : H.filter (Bare G u) = H.erase u := by
      apply eq_of_subset_of_card_le hSub
      rw [card_erase_of_mem hu, c.eleven]
      change 10 ≤ bareContacts G H u
      omega
    intro v hvH hvu
    have hv : v ∈ H.filter (Bare G u) := by
      rw [hEq]
      exact mem_erase.mpr ⟨hvu, hvH⟩
    exact (mem_filter.mp hv).2
  obtain ⟨v, hv, hv7⟩ := c.eleven_seven_spoke_exists hAlpha hSpokes
  have hvu : v ≠ u := by
    intro h
    rw [h, hu1] at hv7
    omega
  let C := (lows H).filter (Bare G v)
  let J := insert u C
  have hC : C.card = 7 := hv7
  have hCL : C ⊆ lows H := filter_subset _ _
  have huC : u ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hu
  have hJ8 : J.card = 8 := by
    change (insert u C).card = 8
    rw [card_insert_of_notMem huC, hC]
  have hJBare (x : Fin 67) (hx : x ∈ J) : Bare G v x := by
    rcases mem_insert.mp hx with rfl | hx
    · exact bare_symm_seven (hStar v hv hvu)
    · exact (mem_filter.mp hx).2
  have hJ : G.IsIndepSet J := (bareNeighbors_independent G univ v).mono
    (coe_subset.mpr (fun x hx => mem_filter.mpr ⟨mem_univ _, hJBare x hx⟩))
  have hLocal : OrdinaryLocal G J := by
    by_contra hNot
    obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNot
    have hI9 : I.card = 9 := by have := hStep.size; omega
    have hWidth : (I ∩ H).card ≤ 2 := by
      by_cases huI : u ∈ I
      · have hSub : I ∩ H ⊆ {u} := by
          intro x hx
          obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
          by_contra hNe
          have hxu : x ≠ u := fun h => hNe (mem_singleton.mpr h)
          exact hI huI hxI hxu.symm (hStar x hxH hxu).1
        have hOne : (I ∩ H).card ≤ 1 := by simpa using card_le_card hSub
        omega
      · have hSub : I ∩ H ⊆ I \ J := by
          intro x hx
          obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
          refine mem_sdiff.mpr ⟨hxI, ?_⟩
          intro hxJ
          rcases mem_insert.mp hxJ with rfl | hxC
          · exact huI hxI
          · exact (mem_sdiff.mp (hCL hxC)).2 hxH
        have hChain : EnlargementChain J I 1 := .step hStep.size hStep.lost (.refl I)
        exact (card_le_card hSub).trans (enlargement_chain_bounds hChain).2.2
    exact c.eleven_no_nine_of_width_two_under_star hAlpha hSpokes hu hStar hI hI9 hWidth
  obtain ⟨hvJ, hKeep⟩ := retained_center_contact hJBare hJ (EnlargementChain.refl J) (by omega)
  have hExcess := single_le_sum (s := univ \ J) (f := fun w => bareContacts G J w - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ v, hvJ⟩)
  have hOrd := ordinary_local_deficit_private_excess_bound (P := ∅) c.fourFree
    hJ hLocal (empty_subset _) (by simp) (fun x _ => c.degree x)
  omega

#print axioms Context.eleven_bare_grade_le_ten_of_spokes_le_seven

end Erdos151.Order67.ElevenHighThirteen
