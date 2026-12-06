import Order67TwelveHighElevenSixGradeTenFive

/-! Eliminate bare degree ten in the twelve-high, six-spoke branch at independence eleven. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective bare_grade_spoke_split retained_center_contact
  low_bare_contacts_after_enlargement center_omitted_of_positive_low_bare_contacts step_high_bound)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem bare_symm_small {u v : Fin 67} (h : Bare G u v) : Bare G v u :=
  ⟨h.1.symm, fun ⟨z, hzv, hzu⟩ => h.2 ⟨z, hzu, hzv⟩⟩

open Classical in
/-- A successor to a six-spoke bare nine has five highs and retains its old high spokes. -/
theorem Context.six_grade_nine_successor_width_five (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {v : Fin 67} (hv : v ∈ H)
    (hv9 : bareDegree G v = 9) (hv6 : spokes G H v = 6)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (hStep : OrdinaryEnlargementStep G (bareRow G v) J) :
    J.card = 10 ∧ OrdinaryLocal G J ∧ v ∉ J ∧ (J ∩ H).card = 5 ∧
      bareRow G v ∩ H ⊆ J ∧ 5 ≤ bareContacts G (J \ H) v ∧ sixDeficit G H J ≤ 1 := by
  let A := bareRow G v
  have hA9 : A.card = 9 := hv9
  have hA (x : Fin 67) (hx : x ∈ A) : Bare G v x := (mem_filter.mp hx).2
  have hWidthA := (bare_row_cut (G := G) (H := H) v).1
  change (A ∩ H).card + spokes G H v = bareDegree G v at hWidthA
  have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
  have hJ10 : J.card = 10 := by rw [hStep.size, hA9]
  obtain ⟨hvJ, hFull⟩ := retained_center_contact hA hJ hChain (by omega)
  have hKeepA : bareContacts G (A \ H) v = 6 := by
    have hPart := card_sdiff_add_card_inter A H
    change ((A \ H).filter (Bare G v)).card = 6
    rw [filter_eq_self.mpr fun _ hx => hA _ (mem_sdiff.mp hx).1]
    omega
  have hRetain := low_bare_contacts_after_enlargement (H := H) v hStep
  change bareContacts G (A \ H) v - 1 ≤ bareContacts G (J \ H) v at hRetain
  have hJLocal : OrdinaryLocal G J := by
    by_contra hNot
    obtain ⟨I, hI, hNext⟩ := exists_ordinary_enlargement_step hJ hNot
    have hI11 : I.card = 11 := by rw [hNext.size, hJ10]
    have hNow := low_bare_contacts_after_enlargement (H := H) v hNext
    have hvI := center_omitted_of_positive_low_bare_contacts hI
      (by omega : 0 < bareContacts G (I \ H) v)
    exact c.six_no_eleven_retaining_two hSpokes hI hI11 (mem_sdiff.mpr ⟨hv, hvI⟩) (by omega)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hJ hJLocal hJ10
  change 63 ≤ effective G J at hFloor
  have hRaw := c.six_raw_grade_deficit hSpokes J
  have hCenter := centered_excess hJ hvJ
  have hMark := c.six_marked_budget hSpokes hJ (mem_sdiff.mpr ⟨hv, hvJ⟩)
  have hGrowth := enlargement_chain_high_count (H := H) hChain
  have hWidth : (J ∩ H).card = 5 := by omega
  have hSub : A ∩ H ⊆ J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  exact ⟨hJ10, hJLocal, hvJ, hWidth, hSub, by omega, by omega⟩

open Classical in
private theorem Context.six_grade_nine_needs_second_ten (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {v p : Fin 67} (hv : v ∈ H)
    (hv9 : bareDegree G v = 9) (hv6 : spokes G H v = 6)
    (hp : p ∈ H) (hp10 : bareDegree G p = 10) (hvp : Bare G v p) :
    ∃ q ∈ H, q ≠ p ∧ bareDegree G q = 10 ∧ Bare G v q := by
  let A := bareRow G v
  let S := A ∩ H
  have hA9 : A.card = 9 := hv9
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ v
  have hS3 : S.card = 3 := by
    have hCut := (bare_row_cut (G := G) (H := H) v).1
    change S.card + spokes G H v = bareDegree G v at hCut
    omega
  have hpS : p ∈ S := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvp⟩, hp⟩
  have hp4 := c.six_grade_ten_spokes_le_four hSpokes hp hp10
  have hLocal : OrdinaryLocal G A := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hA hNot
    obtain ⟨_, _, _, _, hSub, _, hSmall⟩ :=
      c.six_grade_nine_successor_width_five hSpokes hv hv9 hv6 hJ hStep
    have hDef := single_le_sum (s := J ∩ H) (f := fun x => 6 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hSub hpS, hp⟩)
    change 6 - spokes G H p ≤ sixDeficit G H J at hDef
    omega
  have hvA : v ∉ A := fun h => G.irrefl (mem_filter.mp h).2.1
  have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hA hLocal hA9
  change 52 ≤ effective G A at hFloor
  have hBare : bareContacts G A v = 9 := by
    have hAll (x : Fin 67) (hx : x ∈ A) : Bare G v x := (mem_filter.mp hx).2
    change (A.filter (Bare G v)).card = 9
    rw [filter_eq_self.mpr hAll, hA9]
  have hCentered := centered_excess hA hvA
  have hLow : (∑ x ∈ A \ H, bareDegree G x) ≤ 30 := by
    have hPart := card_sdiff_add_card_inter A H
    change (A \ H).card + S.card = A.card at hPart
    have hLow6 : (A \ H).card = 6 := by omega
    simpa [hLow6] using sum_le_sum (s := A \ H)
      (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  have hCut := sum_sdiff (f := bareDegree G) (inter_subset_left : A ∩ H ⊆ A)
  rw [sdiff_inter_self_left] at hCut
  change (∑ x ∈ A \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hCut
  by_contra! hNo
  have hEach (x : Fin 67) (hx : x ∈ S.erase p) : bareDegree G x ≤ 9 := by
    obtain ⟨hxA, hxH⟩ := mem_inter.mp (mem_of_mem_erase hx)
    have hBound := c.six_grade_le_ten hSpokes hxH
    by_contra! hLarge
    exact hNo x hxH (ne_of_mem_erase hx) (by omega) ((mem_filter.mp hxA).2)
  have hRest : (S.erase p).card = 2 := by rw [card_erase_of_mem hpS, hS3]
  have hSum : (∑ x ∈ S.erase p, bareDegree G x) ≤ 18 := by
    simpa [hRest] using sum_le_sum (s := S.erase p) hEach
  have hEnd := sum_erase_add S (bareDegree G) hpS
  omega

open Classical in
theorem Context.six_grade_le_nine (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {p : Fin 67} (hp : p ∈ H) :
    bareDegree G p ≤ 9 := by
  by_contra! hLarge
  have hb := c.six_grade_le_ten hSpokes hp
  have hp10 : bareDegree G p = 10 := by omega
  have hp4 := c.six_grade_ten_spokes_le_four hSpokes hp hp10
  let B := bareRow G p
  let S := B ∩ H
  let T := H \ insert p S
  have hB10 : B.card = 10 := hp10
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ p
  have hOld (x : Fin 67) (hx : x ∈ B) : Bare G p x := (mem_filter.mp hx).2
  have hpB : p ∉ B := fun h => G.irrefl (hOld p h).1
  have hpS : p ∉ S := fun h => hpB (mem_inter.mp h).1
  have hS : S = H.filter (Bare G p) := by ext x; simp [S, B, bareRow, and_comm]
  have hCut := (bare_row_cut (G := G) (H := H) p).1
  change S.card + spokes G H p = bareDegree G p at hCut
  have hKeep : bareContacts G (B \ H) p = spokes G H p := by
    have hPart := card_sdiff_add_card_inter B H
    change (B \ H).card + S.card = B.card at hPart
    change ((B \ H).filter (Bare G p)).card = _
    rw [filter_eq_self.mpr (fun x hx => hOld x (mem_sdiff.mp hx).1)]
    omega
  have hLocal : OrdinaryLocal G B := by
    by_contra hNot
    obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hB hNot
    have hI11 : I.card = 11 := by rw [hStep.size, hB10]
    have hWidth := (c.six_maximum_support hSpokes hI hI11).1
    have hChain : EnlargementChain B I 1 := .step hStep.size hStep.lost (.refl I)
    have hHigh := enlargement_chain_retains_lows hChain (empty_subset B)
      (inter_subset_left : B ∩ H ⊆ B) (by simp)
    simp only [empty_sdiff, card_empty, Nat.sub_zero] at hHigh
    have hSub : (B ∩ H) ∩ I ⊆ I ∩ H := fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp (mem_inter.mp hx).1).2⟩
    have hBound := card_le_card hSub
    change S.card - 1 ≤ ((B ∩ H) ∩ I).card at hHigh
    have hRetain := low_bare_contacts_after_enlargement (H := H) p hStep
    change bareContacts G (B \ H) p - 1 ≤ bareContacts G (I \ H) p at hRetain
    have hTwo : 2 ≤ bareContacts G (I \ H) p := by omega
    have hpI := center_omitted_of_positive_low_bare_contacts hI
      (by omega : 0 < bareContacts G (I \ H) p)
    exact c.six_no_eleven_retaining_two hSpokes hI hI11 (mem_sdiff.mpr ⟨hp, hpI⟩) hTwo
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
  change 63 ≤ effective G B at hFloor
  have hMark := c.six_marked_budget hSpokes hB (mem_sdiff.mpr ⟨hp, hpB⟩)
  change effective G B + bareContacts G (B \ H) p + S.card + sixDeficit G H B ≤ _ at hMark
  have hDef : (∑ x ∈ S, (6 - spokes G H x)) ≤ 1 := by
    change sixDeficit G H B ≤ 1
    omega
  let F := S.filter fun v => spokes G H v ≠ 6
  have hF1 : F.card ≤ 1 := by
    have hSum : F.card ≤ ∑ x ∈ F, (6 - spokes G H x) := by
      have hEach (x : Fin 67) (hx : x ∈ F) : 1 ≤ 6 - spokes G H x := by
        have hMax := hSpokes x (mem_inter.mp (mem_filter.mp hx).1).2
        have hNot := (mem_filter.mp hx).2
        omega
      simpa using sum_le_sum hEach
    have hMono := sum_le_sum_of_subset_of_nonneg (f := fun x => 6 - spokes G H x)
      (show F ⊆ S from filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    omega
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  let X := I ∩ H
  let W := H \ X
  obtain ⟨hX5, hSX, hCrossMin, hHighSum⟩ :=
    c.six_maximum_support hSpokes hI.isIndepSet (hI.card_eq.trans c.eleven)
  change X.card = 5 at hX5
  change (∀ v ∈ X, spokes G H v = 6) at hSX
  change (∑ v ∈ X, bareDegree G v) ≥ 44 at hHighSum
  have hWX : W = H \ I := by ext v; simp [W, X]
  have hCross (x : Fin 67) (hx : x ∈ W) : 2 ≤ bareContacts G X x :=
    hCrossMin x (hWX ▸ hx)
  have hW7 : W.card = 7 := by
    rw [hWX]
    have hPart := card_sdiff_add_card_inter H I
    rw [inter_comm H I, c.twelve] at hPart
    change (H \ I).card + X.card = 12 at hPart
    omega
  have hXGrade (x : Fin 67) (hx : x ∈ X) : bareDegree G x ≤ 9 := by
    have hxH := (mem_inter.mp hx).2
    have hBound := c.six_grade_le_ten hSpokes hxH
    by_contra! hBig
    have h4 := c.six_grade_ten_spokes_le_four hSpokes hxH (by omega)
    have := hSX x hx
    omega
  have hXDegree (x : Fin 67) (hx : x ∈ X) : bareContacts G H x ≤ 3 := by
    have hSplit := bare_grade_spoke_split (G := G) (H := H) x
    have := hSX x hx
    have := hXGrade x hx
    omega
  have hCrossMax (v : Fin 67) (hv : v ∈ W) : bareContacts G X v ≤ 3 := by
    have hSum : (∑ x ∈ X, bareContacts G W x) ≤ 15 := by
      have hEach (x : Fin 67) (hx : x ∈ X) : bareContacts G W x ≤ 3 :=
        (card_le_card (filter_subset_filter _ (sdiff_subset : W ⊆ H))).trans (hXDegree x hx)
      simpa [hX5] using sum_le_sum hEach
    rw [sum_bareContacts_comm X W] at hSum
    have hEach (x : Fin 67) (hx : x ∈ W.erase v) : 2 ≤ bareContacts G X x :=
      hCross x (mem_of_mem_erase hx)
    have hW6 : (W.erase v).card = 6 := by rw [card_erase_of_mem hv, hW7]
    have hRest : 12 ≤ ∑ x ∈ W.erase v, bareContacts G X x := by
      simpa [hW6] using sum_le_sum hEach
    have hCut := sum_erase_add W (bareContacts G X) hv
    omega
  have hpX : p ∉ X := fun h => by have := hSX p h; omega
  have hpW : p ∈ W := mem_sdiff.mpr ⟨hp, hpX⟩
  let A := X ∩ S
  have hA2 : 2 ≤ A.card := by
    have hAeq : A = X.filter (Bare G p) := by
      rw [show A = X ∩ S from rfl, hS]
      ext v
      simp only [mem_inter, mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (mem_inter.mp h.1).2, h.2⟩⟩
    rw [hAeq]
    exact hCross p hpW
  obtain ⟨a, ha, ha9⟩ : ∃ a ∈ A, bareDegree G a = 9 := by
    by_contra! hNo
    have hEach (v : Fin 67) (hv : v ∈ A) : bareDegree G v ≤ 8 := by
      have := hXGrade v (mem_inter.mp hv).1
      have := hNo v hv
      omega
    have hSumA : (∑ v ∈ A, bareDegree G v) ≤ 8 * A.card := by
      simpa [Nat.mul_comm] using sum_le_sum hEach
    have hSumRest : (∑ v ∈ X \ A, bareDegree G v) ≤ 9 * (X \ A).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := X \ A)
        (fun v hv => hXGrade v (mem_sdiff.mp hv).1)
    have hDiff := card_sdiff_add_card_eq_card (inter_subset_left : A ⊆ X)
    have hTotal := sum_sdiff (f := bareDegree G) (inter_subset_left : A ⊆ X)
    change (X \ A).card + A.card = X.card at hDiff
    change (∑ v ∈ X \ A, bareDegree G v) + (∑ v ∈ A, bareDegree G v) = _ at hTotal
    omega
  have haH := (mem_inter.mp (mem_inter.mp ha).1).2
  have ha6 := hSX a (mem_inter.mp ha).1
  have hap : Bare G a p := bare_symm_small (hOld a (mem_inter.mp (mem_inter.mp ha).2).1)
  obtain ⟨q, hq, hqp, hq10, _⟩ := c.six_grade_nine_needs_second_ten hSpokes haH ha9 ha6 hp hp10 hap
  have hq4 := c.six_grade_ten_spokes_le_four hSpokes hq hq10
  have hqX : q ∉ X := fun h => by have := hSX q h; omega
  have hqW : q ∈ W := mem_sdiff.mpr ⟨hq, hqX⟩
  have hqS : q ∉ S := by
    intro h
    have hOne := single_le_sum (s := S) (f := fun x => 6 - spokes G H x)
      (fun _ _ => Nat.zero_le _) h
    omega
  have hpq : ¬ Bare G q p := fun he => hqS (by
    rw [hS]
    exact mem_filter.mpr ⟨hq, bare_symm_small he⟩)
  let U := S \ X
  let V := T \ X
  let Z := X ∩ T
  have hqV : q ∈ V := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hq, by
    intro h
    exact (mem_insert.mp h).elim hqp hqS⟩, hqX⟩
  have hTsize : T.card = spokes G H p + 1 := by
    have hSub : insert p S ⊆ H := insert_subset hp inter_subset_right
    have hPart := card_sdiff_add_card_eq_card hSub
    change T.card + (insert p S).card = H.card at hPart
    rw [card_insert_of_notMem hpS, c.twelve] at hPart
    omega
  have hFit (v : Fin 67) (hv : v ∈ U) : X.filter (Bare G v) ⊆ Z := by
    intro x hx
    obtain ⟨hxX, hvx⟩ := mem_filter.mp hx
    refine mem_inter.mpr ⟨hxX, mem_sdiff.mpr ⟨(mem_inter.mp hxX).2, ?_⟩⟩
    intro h
    rcases mem_insert.mp h with rfl | hxS
    · exact hpX hxX
    · exact hB (mem_inter.mp (mem_sdiff.mp hv).1).1 (mem_inter.mp hxS).1 hvx.1.ne hvx.1
  have hZ2 : 2 ≤ Z.card := by
    have hPart := card_sdiff_add_card_inter S X
    have hSXBound : (S ∩ X).card ≤ 5 := (card_le_card inter_subset_right).trans_eq hX5
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < U.card by
      change U.card + (S ∩ X).card = S.card at hPart
      omega)
    have hvW : v ∈ W := mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hv).1).2, (mem_sdiff.mp hv).2⟩
    exact (hCross v hvW).trans (card_le_card (hFit v hv))
  have hNeedF (v : Fin 67) (hv : v ∈ U) (hqv : Bare G q v) : v ∈ F := by
    have hvS := (mem_sdiff.mp hv).1
    have hvH := (mem_inter.mp hvS).2
    have hvW : v ∈ W := mem_sdiff.mpr ⟨hvH, (mem_sdiff.mp hv).2⟩
    apply mem_filter.mpr
    refine ⟨hvS, ?_⟩
    intro hv6
    let D := X.filter (Bare G v)
    have hSub : insert q (insert p D) ⊆ H.filter (Bare G v) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨hq, bare_symm_small hqv⟩
      · rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨hp, bare_symm_small (hOld v (mem_inter.mp hvS).1)⟩
        · exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hz).1).2, (mem_filter.mp hz).2⟩
    have hpD : p ∉ D := fun h => hpX (mem_filter.mp h).1
    have hqD : q ∉ insert p D := fun h => (mem_insert.mp h).elim hqp (fun h => hqX (mem_filter.mp h).1)
    have hFour := card_le_card hSub
    rw [card_insert_of_notMem hqD, card_insert_of_notMem hpD] at hFour
    change bareContacts G X v + 1 + 1 ≤ bareContacts G H v at hFour
    have hCrossV := hCross v hvW
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v
    have hvMax := c.six_grade_le_ten hSpokes hvH
    have hv10 : bareDegree G v = 10 := by omega
    have := c.six_grade_ten_spokes_le_four hSpokes hvH hv10
    omega
  have hOutside : H.filter (Bare G q) ⊆ (X.filter (Bare G q) ∪ F) ∪ V.erase q := by
    intro v hv
    obtain ⟨hvH, hqv⟩ := mem_filter.mp hv
    by_cases hvX : v ∈ X
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hvX, hqv⟩))
    · by_cases hvS : v ∈ S
      · exact mem_union_left _ (mem_union_right _ (hNeedF v (mem_sdiff.mpr ⟨hvS, hvX⟩) hqv))
      · have hvp : v ≠ p := fun e => hpq (e ▸ hqv)
        exact mem_union_right _ (mem_erase.mpr ⟨hqv.1.ne.symm, mem_sdiff.mpr
          ⟨mem_sdiff.mpr ⟨hvH, fun h => (mem_insert.mp h).elim hvp hvS⟩, hvX⟩⟩)
  have hQBound : bareContacts G H q ≤ bareContacts G X q + F.card + (V.erase q).card := by
    have hCard := (card_le_card hOutside).trans (card_union_le _ _)
    have hJoin := card_union_le (X.filter (Bare G q)) F
    change bareContacts G H q ≤ (X.filter (Bare G q) ∪ F).card + (V.erase q).card at hCard
    change (X.filter (Bare G q) ∪ F).card ≤ bareContacts G X q + F.card at hJoin
    omega
  have hVSize : (V.erase q).card + Z.card + 1 = T.card := by
    have hPart := card_sdiff_add_card_inter T X
    rw [inter_comm T X] at hPart
    change V.card + Z.card = T.card at hPart
    rw [card_erase_of_mem hqV]
    have hPos := card_pos.mpr ⟨q, hqV⟩
    omega
  have hQCross := hCrossMax q hqW
  have hQSplit := bare_grade_spoke_split (G := G) (H := H) q
  have hpExact : spokes G H p = 4 := by omega
  have hZCard : Z.card = 2 := by omega
  have hS6 : S.card = 6 := by omega
  have hApart : A.card + Z.card = 5 := by
    have hEq : X \ S = Z := by
      ext v
      simp only [Z, T, mem_inter, mem_sdiff, mem_insert]
      exact ⟨fun ⟨hvX, hNot⟩ => ⟨hvX, (mem_inter.mp hvX).2,
        fun h => h.elim (fun e => hpX (e ▸ hvX)) hNot⟩,
        fun ⟨hvX, _, hNot⟩ => ⟨hvX, fun h => hNot (Or.inr h)⟩⟩
    have hPart := card_sdiff_add_card_inter X S
    rw [hEq, hX5] at hPart
    change Z.card + A.card = 5 at hPart
    omega
  have hA3 : A.card = 3 := by omega
  have hU3 : U.card = 3 := by
    have hPart := card_sdiff_add_card_inter S X
    rw [inter_comm S X] at hPart
    change U.card + A.card = S.card at hPart
    omega
  have hAllZ (v : Fin 67) (hv : v ∈ U) : X.filter (Bare G v) = Z := by
    have hvW : v ∈ W := mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hv).1).2, (mem_sdiff.mp hv).2⟩
    exact eq_of_subset_of_card_le (hFit v hv) (hZCard.symm ▸ hCross v hvW)
  have hZMiss (x : Fin 67) (hx : x ∈ Z) (y : Fin 67) (hy : y ∈ V) : ¬ Bare G y x := by
    intro hyx
    have hSub : insert y U ⊆ H.filter (Bare G x) := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hy).1).1, bare_symm_small hyx⟩
      · have hEdge := (mem_filter.mp ((hAllZ v hv).symm ▸ hx)).2
        exact mem_filter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hv).1).2, bare_symm_small hEdge⟩
    have hyU : y ∉ U := fun h =>
      (mem_sdiff.mp (mem_sdiff.mp hy).1).2 (mem_insert_of_mem (mem_sdiff.mp h).1)
    have hBound := card_le_card hSub
    rw [card_insert_of_notMem hyU, hU3] at hBound
    change 4 ≤ bareContacts G H x at hBound
    have := hXDegree x (mem_inter.mp hx).1
    omega
  have hVSupport (y : Fin 67) (hy : y ∈ V) : X.filter (Bare G y) ⊆ A := by
    intro x hx
    obtain ⟨hxX, hyx⟩ := mem_filter.mp hx
    refine mem_inter.mpr ⟨hxX, ?_⟩
    by_contra hxS
    have hxT : x ∈ T := mem_sdiff.mpr ⟨(mem_inter.mp hxX).2, fun h =>
      (mem_insert.mp h).elim (fun e => hpX (e ▸ hxX)) hxS⟩
    exact hZMiss x (mem_inter.mpr ⟨hxX, hxT⟩) y hy hyx
  have hVDis (y : Fin 67) (hy : y ∈ V) : ¬ Bare G q y := by
    intro hqy
    have hDis : Disjoint (X.filter (Bare G q)) (X.filter (Bare G y)) :=
      disjoint_left.mpr fun x hxq hxy =>
        hqy.2 ⟨x, (mem_filter.mp hxq).2.1.symm, (mem_filter.mp hxy).2.1.symm⟩
    have hUnion : (X.filter (Bare G q)) ∪ (X.filter (Bare G y)) ⊆ A :=
      union_subset (hVSupport q hqV) (hVSupport y hy)
    have hBound := card_le_card hUnion
    rw [card_union_of_disjoint hDis] at hBound
    change bareContacts G X q + bareContacts G X y ≤ A.card at hBound
    have hyW : y ∈ W := mem_sdiff.mpr
      ⟨(mem_sdiff.mp (mem_sdiff.mp hy).1).1, (mem_sdiff.mp hy).2⟩
    have := hCross q hqW
    have := hCross y hyW
    omega
  have hFinal : H.filter (Bare G q) ⊆ X.filter (Bare G q) ∪ F := by
    intro v hv
    rcases mem_union.mp (hOutside hv) with hv | hvV
    · exact hv
    · exact (hVDis v (mem_of_mem_erase hvV) (mem_filter.mp hv).2).elim
  have hFinalBound := (card_le_card hFinal).trans (card_union_le _ _)
  change bareContacts G H q ≤ bareContacts G X q + F.card at hFinalBound
  omega

#print axioms Context.six_grade_le_nine

end Erdos151.Order67.TwelveHighEleven
