import Order67ThirteenHighElevenOneSmallContacts
import Order67ThirteenHighElevenOneTenSixRows

/-! The residual highs for a small-spoke grade-eleven star. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_one_eight_small_W_high_contact_bound
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hpSmall : spokes G H p ≤ 2)
    (hNoA : ∀ v ∈ H.filter (Bare G p), ¬
      (bareDegree G v = 9 ∧ spokes G H v = 7))
    (hxW : x ∈ (H \ insert p (isolates G H)) \ H.filter (Bare G p)) :
    ∃ L : Finset (Fin 67), L ⊆ H.filter (Bare G p) ∧ L.card ≥ 6 ∧
      (∀ v ∈ L, spokes G H v = 7 ∧ bareDegree G v = 8) ∧
      H.filter (Bare G x) ⊆
        (H.filter (Bare G p) \ L) ∪
          ((H \ insert p (isolates G H)) \ H.filter (Bare G p)).erase x ∧
      bareContacts G H x ≤ 4 := by
  let U := isolates G H
  let S := H.filter (Bare G p)
  let W := (H \ insert p U) \ S
  obtain ⟨hpU, hSSub, hScard, hWcard, hSInd, hAdj⟩ :=
    rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  obtain ⟨L, hLsub, hLcard, hLproperty⟩ :=
    rank_eleven_one_eight_no_A_has_six_grade_eight_leaves c hH hAlpha hOne hp hp11 hNoA
  let D := S \ L
  have hXsub : W ⊆ H := by
    intro y hy
    exact (mem_sdiff.mp (mem_sdiff.mp hy).1).1
  have hXnotp (y : Fin 67) (hy : y ∈ W) : y ≠ p := by
    have h := (mem_sdiff.mp (mem_sdiff.mp hy).1).2
    intro hEq
    subst y
    exact h (mem_insert_self p U)
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have hNoLeafContact (v : Fin 67) (hv : v ∈ L) (hvy : Bare G x v) : False := by
    have hvS : v ∈ S := hLsub hv
    have hvProps := hLproperty v hv
    obtain ⟨_, hVrow⟩ := rank_eleven_one_eight_grade_eight_leaf_row hp hvS hvProps.1 hvProps.2
    have hvx : Bare G v x := ⟨hvy.1.symm, fun ⟨z, hzv, hzx⟩ => hvy.2 ⟨z, hzx, hzv⟩⟩
    have hxrow : x ∈ bareRow G v := mem_filter.mpr ⟨mem_univ _, hvx⟩
    rw [hVrow] at hxrow
    rcases mem_insert.mp hxrow with hxp | hxC
    · exact hXnotp x hxW hxp
    · exact (mem_sdiff.mp hxC).2 ((hXsub hxW))
  have hSubset : H.filter (Bare G x) ⊆ D ∪ W.erase x := by
    intro y hy
    obtain ⟨hyH, hxy⟩ := mem_filter.mp hy
    by_cases hyS : y ∈ S
    · by_cases hyL : y ∈ L
      · exact (hNoLeafContact y hyL hxy).elim
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hyS, hyL⟩)
    · by_cases hyW : y ∈ W
      · have hne : y ≠ x := Ne.symm hxy.1.ne
        exact mem_union_right _ (mem_erase.mpr ⟨hne, hyW⟩)
      · have hyX : y ∈ H \ insert p U := by
          by_cases hyP : y = p
          · exfalso
            subst y
            have hAdjpx : G.Adj p x := hxy.1.symm
            have hxS : x ∈ S := (hAdj x (hXsub hxW)).mp hAdjpx
            exact (mem_sdiff.mp hxW).2 hxS
          by_cases hyU : y ∈ U
          · exfalso
            exact (hIso y hyU x (hXsub hxW)) hxy.1.symm
          · exact mem_sdiff.mpr ⟨hyH, fun h => (mem_insert.mp h).elim hyP hyU⟩
        have hyW' : y ∈ W := mem_sdiff.mpr ⟨hyX, hyS⟩
        exact (hyW hyW').elim
  have hDcard : D.card ≤ 5 - spokes G H p := by
    have hPart := card_sdiff_add_card_inter S L
    have hLsubset : L ⊆ S := hLsub
    have hIntersect : S ∩ L = L := inter_eq_right.mpr hLsubset
    rw [hIntersect] at hPart
    change D.card + L.card = S.card at hPart
    change S.card + spokes G H p = 11 at hScard
    omega
  have hWcard' : W.card = spokes G H p := by
    change W.card = spokes G H p at hWcard
    exact hWcard
  have hEraseCard : (W.erase x).card + 1 = spokes G H p := by
    have hWpos : 0 < W.card := card_pos.mpr ⟨x, hxW⟩
    rw [card_erase_of_mem hxW, hWcard']
    omega
  have hCard := (card_le_card hSubset).trans (card_union_le D (W.erase x))
  have hBound : bareContacts G H x ≤ 4 := by
    change (H.filter (Bare G x)).card ≤ 4
    omega
  change H.filter (Bare G x) ⊆ D ∪ W.erase x at hSubset
  refine ⟨L, hLsub, hLcard, hLproperty, ?_, hBound⟩
  simpa [U, S, W, D] using hSubset

#print axioms rank_eleven_one_eight_small_W_high_contact_bound

open Classical in
theorem rank_eleven_one_eight_small_W_grade_ten_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hpSmall : spokes G H p ≤ 2)
    (hNoA : ∀ v ∈ H.filter (Bare G p), ¬
      (bareDegree G v = 9 ∧ spokes G H v = 7)) :
    ∀ x ∈ (H \ insert p (isolates G H)) \ H.filter (Bare G p), bareDegree G x ≤ 10 := by
  intro x hxW
  obtain ⟨_, _, _, _, _, hContacts⟩ :=
    rank_eleven_one_eight_small_W_high_contact_bound c hH hAlpha hOne hp hp11 hpSmall hNoA hxW
  have hxH : x ∈ H := (mem_sdiff.mp (mem_sdiff.mp hxW).1).1
  obtain ⟨hCut, hCutEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
  rw [hCutEq] at hCut
  change bareContacts G H x + spokes G H x = bareDegree G x at hCut
  have hAlphaCap := (bare_degree_le_independence_number G x).trans_eq hAlpha
  by_contra h
  have hx11 : bareDegree G x = 11 := by omega
  have hxSp := rank_eleven_one_eight_grade_eleven_spokes_le_four
    c hH hAlpha hOne hxH hx11
  omega

#print axioms rank_eleven_one_eight_small_W_grade_ten_cap

open Classical in
theorem rank_eleven_one_eight_small_W_grade_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hpSmall : spokes G H p ≤ 2)
    (hNoA : ∀ v ∈ H.filter (Bare G p), ¬
      (bareDegree G v = 9 ∧ spokes G H v = 7)) :
    ∀ x ∈ (H \ insert p (isolates G H)) \ H.filter (Bare G p), bareDegree G x ≤ 9 := by
  intro x hxW
  have hWcap := rank_eleven_one_eight_small_W_grade_ten_cap c hH hAlpha hOne hp hp11 hpSmall hNoA x hxW
  by_contra hNot
  have hx10 : bareDegree G x = 10 := by omega
  obtain ⟨L, hLsub, hLcard, hLproperties, hHighSub, hContacts⟩ :=
    rank_eleven_one_eight_small_W_high_contact_bound c hH hAlpha hOne hp hp11 hpSmall hNoA hxW
  let U := isolates G H
  let S := H.filter (Bare G p)
  let W := (H \ insert p U) \ S
  let D := S \ L
  have hxH : x ∈ H := (mem_sdiff.mp (mem_sdiff.mp hxW).1).1
  obtain ⟨hRow, hRowEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
  rw [hRowEq] at hRow
  change bareContacts G H x + spokes G H x = bareDegree G x at hRow
  have hxSpMax := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hxH hx10
  have hxSp : spokes G H x = 6 := by omega
  have hxContacts : bareContacts G H x = 4 := by omega
  have hI := TwelveHighUpper.bare_row_independent (G := G) x
  have hIcard : (ManyHigh.bareRow G x).card = 10 :=
    (TwelveHighUpper.bare_row_card (G := G) x).trans hx10
  have hxnot : x ∉ ManyHigh.bareRow G x := by
    intro h
    exact (mem_filter.mp h).2.1.ne rfl
  have hIContacts : bareContacts G (ManyHigh.bareRow G x) x = 10 := by
    have hEq : (ManyHigh.bareRow G x).filter (Bare G x) = ManyHigh.bareRow G x := by
      ext y
      simp [ManyHigh.bareRow]
    change ((ManyHigh.bareRow G x).filter (Bare G x)).card = 10
    rw [hEq, hIcard]
  have hEffExcess : 8 ≤
      ∑ y ∈ univ \ ManyHigh.bareRow G x,
        (bareContacts G (ManyHigh.bareRow G x) y - 2) := by
    have h := single_le_sum (s := univ \ ManyHigh.bareRow G x)
      (f := fun y => bareContacts G (ManyHigh.bareRow G x) y - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ x, hxnot⟩)
    rw [hIContacts] at h
    exact h
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ y ∈ ManyHigh.bareRow G x, bareDegree G y) =
    effective G (ManyHigh.bareRow G x) +
      ∑ y ∈ univ \ ManyHigh.bareRow G x,
        (bareContacts G (ManyHigh.bareRow G x) y - 2) at hRaw
  by_cases hLocal : OrdinaryLocal G (ManyHigh.bareRow G x)
  · have hFloor : 63 ≤ effective G (ManyHigh.bareRow G x) :=
      effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hIcard
    have hRawLower : 71 ≤ ∑ y ∈ ManyHigh.bareRow G x, bareDegree G y := by omega
    let hQ := ManyHigh.bareRow G x ∩ H
    have hQcard : hQ.card = 4 := by
      have h := (ManyHigh.bare_row_cut (G := G) (H := H) x).1
      rw [hxSp, hx10] at h
      simpa [hQ] using h
    have hLowCard : (ManyHigh.bareRow G x \ H).card = 6 := by
      have h := card_sdiff_add_card_inter (ManyHigh.bareRow G x) H
      change (ManyHigh.bareRow G x \ H).card +
        (ManyHigh.bareRow G x ∩ H).card = (ManyHigh.bareRow G x).card at h
      have hQcard' : (ManyHigh.bareRow G x ∩ H).card = 4 := by simpa [hQ] using hQcard
      rw [hQcard', hIcard] at h
      omega
    have hLowRaw :
        (∑ y ∈ ManyHigh.bareRow G x \ H, bareDegree G y) ≤ 30 := by
      have h := sum_le_sum (s := ManyHigh.bareRow G x \ H)
        fun y hy => c.lowGrade y (mem_sdiff.mp hy).2
      simpa [Nat.mul_comm, hLowCard] using h
    let hR := hQ ∩ (W.erase x)
    have hRcard : hR.card ≤ 1 := by
      have h := card_le_card (show hR ⊆ W.erase x by
        dsimp [hR]
        exact inter_subset_right)
      have hWpos : 0 < W.card := card_pos.mpr ⟨x, hxW⟩
      have hWcard : W.card = spokes G H p := by
        obtain ⟨_, _, _, hCard, _, _⟩ :=
          rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
        change W.card = spokes G H p at hCard
        exact hCard
      have hErase : (W.erase x).card + 1 = spokes G H p := by
        rw [card_erase_of_mem hxW, hWcard]
        omega
      omega
    have hInter : hQ ∩ (W.erase x) = hR := by simpa [hR]
    let hZ := hQ \ hR
    have hZcard : hZ.card + hR.card = 4 := by
      have h := card_sdiff_add_card_inter hQ (W.erase x)
      rw [hInter, hQcard] at h
      have hZeq : hZ = hQ \ (W.erase x) := by
        dsimp [hZ, hR]
        rw [sdiff_inter_self_left]
      rw [hZeq]
      exact h
    have hRSub : hR ⊆ hQ := by
      dsimp [hR]
      exact inter_subset_left
    have hSumSplit := sum_sdiff (f := bareDegree G) hRSub
    have hSplitHigh :
        (∑ y ∈ hZ, bareDegree G y) + (∑ y ∈ hR, bareDegree G y) =
          ∑ y ∈ hQ, bareDegree G y := by
      exact hSumSplit
    have hRsum : (∑ y ∈ hR, bareDegree G y) ≤ 10 * hR.card := by
      have h := sum_le_sum (s := hR) (fun y hy => by
        have hyP : y ∈ W.erase x := by simpa [hR] using (mem_inter.mp hy).2
        exact rank_eleven_one_eight_small_W_grade_ten_cap c hH hAlpha hOne hp hp11 hpSmall hNoA
          y (mem_of_mem_erase hyP))
      simpa [Nat.mul_comm] using h
    have hZsubset : hZ ⊆ D := by
      intro y hy
      dsimp [hZ] at hy
      have hyQ := (mem_sdiff.mp hy).1
      have hySub := hHighSub (mem_filter.mpr ⟨(mem_inter.mp hyQ).2,
        (mem_filter.mp (mem_inter.mp hyQ).1).2⟩)
      rcases mem_union.mp hySub with hyD | hyW
      · exact hyD
      · have hyW' : y ∈ W.erase x := by simpa [W, U, S] using hyW
        have hInR : y ∈ hR := by simpa [hR] using mem_inter.mpr ⟨hyQ, hyW'⟩
        exact False.elim ((mem_sdiff.mp hy).2 hInR)
    have hZsum : (∑ y ∈ hZ, bareDegree G y) ≤ 9 * hZ.card := by
      have h := sum_le_sum (s := hZ) (fun y hy =>
        rank_eleven_one_eight_star_grade_cap c hH hAlpha hOne hp hp11
          (mem_sdiff.mp (hZsubset hy)).1)
      simpa [Nat.mul_comm] using h
    have hQsum : (∑ y ∈ hQ, bareDegree G y) ≤ 37 := by
      omega
    have hRawSplit := sum_sdiff (f := bareDegree G)
      (show ManyHigh.bareRow G x ∩ H ⊆ ManyHigh.bareRow G x from inter_subset_left)
    rw [sdiff_inter_self_left] at hRawSplit
    have hRawSplit' :
        (∑ y ∈ ManyHigh.bareRow G x \ H, bareDegree G y) +
          (∑ y ∈ hQ, bareDegree G y) =
            ∑ y ∈ ManyHigh.bareRow G x, bareDegree G y := by
      simpa [hQ] using hRawSplit
    omega
  · obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hLocal
    have hChain : EnlargementChain (ManyHigh.bareRow G x) J 1 :=
      .step hStep.size hStep.lost (.refl J)
    obtain ⟨_, _, _, _, hThree, _⟩ :=
      rank_eleven_one_eight_ten_six_successor_rows c hH hAlpha hOne hxH hx10 hxSp hJ hChain
    have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
    have hAllTen : ∀ y ∈ H, bareDegree G y = 10 → y ∈ W := by
      intro y hyH hy10
      by_cases hyS : y ∈ S
      · have hCap := rank_eleven_one_eight_star_grade_cap c hH hAlpha hOne hp hp11 hyS
        omega
      · by_cases hyU : y ∈ U
        · have h8 := rank_eleven_isolated_high_grade_eight hIso hyU
          omega
        · by_cases hyP : y = p
          · subst y
            omega
          · have hyX : y ∈ H \ insert p U := mem_sdiff.mpr ⟨hyH, fun h =>
              (mem_insert.mp h).elim hyP hyU⟩
            exact mem_sdiff.mpr ⟨hyX, hyS⟩
    have hPsubset :
        (J ∩ H).filter (fun y => bareDegree G y = 10 ∧ spokes G H y = 6) ⊆ W := by
      intro y hy
      obtain ⟨hyJH, hyType⟩ := mem_filter.mp hy
      exact hAllTen y (mem_inter.mp hyJH).2 hyType.1
    have hCardThree := hThree
    have hWcard : W.card = spokes G H p := by
      obtain ⟨_, _, _, hCard, _, _⟩ :=
        rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
      change W.card = spokes G H p at hCard
      exact hCard
    have hImpossible := card_le_card hPsubset
    omega

#print axioms rank_eleven_one_eight_small_W_grade_cap
end Erdos151.Order67
