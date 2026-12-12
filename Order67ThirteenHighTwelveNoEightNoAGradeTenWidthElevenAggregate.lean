import Order67ThirteenHighTwelveNoEightNoAGradeTenWidthTwelveCanonical

/-! Actual enlargement-chain closure for the width-eleven four-spoke profile. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_successor_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 11)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 4)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4) : False := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let K := X.filter (fun x => spokes G H x < 7)
  let R := X.filter (Bare G p)
  have hProfile := rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_crossing_profile
    ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hc4
  rcases hProfile with ⟨hRcard, hKcard, hZcard, hRsubset, hqNo⟩
  have hKZdisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxZ
    have hk := (mem_filter.mp hxK).2
    have hz' := (mem_filter.mp hxZ).2.2
    omega
  have hKcard' : K.card = 2 := by simpa [K, X] using hKcard
  have hZcard' : Z.card = 4 := by simpa [Z, X] using hZcard
  have hRcard' : R.card = 6 := by simpa [R, X] using hRcard
  have hUnionCard : (K ∪ Z).card = 6 := by
    rw [card_union_of_disjoint hKZdisj, hKcard', hZcard']
  have hRsub : R ⊆ K ∪ Z := by
    intro x hx
    have hxX := (mem_filter.mp hx).1
    exact hRsubset x hxX (mem_filter.mp hx).2
  have hReq : R = K ∪ Z := Finset.eq_of_subset_of_card_le hRsub (by rw [hUnionCard, hRcard'])
  obtain ⟨v, hvZ⟩ : ∃ v, v ∈ Z := by
    have : 0 < Z.card := by rw [hZcard']; omega
    exact Finset.card_pos.mp this
  have hvX : v ∈ X := (mem_filter.mp hvZ).1
  have hvI : v ∈ I := (mem_inter.mp hvX).1
  have hpv : Bare G p v := by
    have hvR : v ∈ R := by rw [hReq]; exact Finset.mem_union.mpr (Or.inr hvZ)
    exact (mem_filter.mp hvR).2
  have hvType := (mem_filter.mp hvZ).2
  obtain ⟨J, m, hJInd, hLocal, hChain, hJCard, hm4, hJHigh, hmPos, hRetained, hvNotJ⟩ :=
    rank_twelve_no_eight_noA_width_nine_V_leaf_local_successor_profile
      ctx hAlpha hvType.1 hvType.2 hpH hpv
  let B := ManyHigh.bareRow G v
  have hpv' : Bare G v p := ⟨hpv.1.symm, by
    rintro ⟨w, hwv, hwp⟩
    exact hpv.2 ⟨w, hwp, hwv⟩⟩
  have hpB : p ∈ B := mem_filter.mpr ⟨mem_univ _, hpv'⟩
  have hBHighCard : (B ∩ H).card = 1 := by
    have hCut := (bare_row_cut (G := G) (H := H) v).1
    change (B ∩ H).card + spokes G H v = bareDegree G v at hCut
    omega
  have hpBHigh : p ∈ B ∩ H := mem_inter.mpr ⟨hpB, hpH⟩
  have hBHighEq : B ∩ H = {p} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      by_contra hxp
      have hne : x ≠ p := by simpa using hxp
      have hPair : ({p, x} : Finset (Fin 67)) ⊆ B ∩ H := by
        intro y hy
        rcases Finset.mem_insert.mp hy with hyP | hyX
        · simpa [hyP] using hpBHigh
        · have : y = x := Finset.mem_singleton.mp hyX
          subst y
          exact hx
      have hCardPair : ({p, x} : Finset (Fin 67)).card = 2 := by simp [Ne.symm hne]
      have hle := Finset.card_le_card hPair
      rw [hBHighCard] at hle
      omega
    · rw [hBHighCard]
      simp
  have hBLowCard : (B \ H).card = 7 := by
    have h := card_sdiff_add_card_inter B H
    change (B \ H).card + (B ∩ H).card = B.card at h
    rw [hBHighCard, TwelveHighUpper.bare_row_card (G := G) v, hvType.1]
      at h
    omega
  have hDropRetained (hpNotJ : p ∉ J) : 8 - m ≤ bareContacts G (J \ H) v := by
    let L := B \ H
    let T := L ∩ J
    have hHighLost : ((B ∩ H) \ J).card = 1 := by
      rw [hBHighEq]
      have hs : ({p} : Finset (Fin 67)) \ J = {p} := by
        ext x
        constructor
        · intro hx
          exact (mem_sdiff.mp hx).1
        · intro hx
          have hxp : x = p := Finset.mem_singleton.mp hx
          subst x
          exact mem_sdiff.mpr ⟨Finset.mem_singleton_self p, hpNotJ⟩
      rw [hs]
      simp
    have hDisj : Disjoint (B ∩ H) L := by
      apply Finset.disjoint_left.mpr
      intro x hxH hxL
      exact (mem_sdiff.mp hxL).2 (mem_inter.mp hxH).2
    have hKeep := enlargement_chain_retains_lows hChain
      (show B ∩ H ⊆ B from inter_subset_left)
      (show L ⊆ B from sdiff_subset)
      hDisj
    have hTCard : 7 - (m - 1) ≤ T.card := by
      have hLCard : L.card = 7 := by simpa [L] using hBLowCard
      rw [hHighLost] at hKeep
      simpa [T, hLCard] using hKeep
    have hTsub : T ⊆ (J \ H).filter (Bare G v) := by
      intro x hx
      have hxPair := mem_inter.mp hx
      have hxL := mem_sdiff.mp hxPair.1
      have hxBare := (mem_filter.mp hxL.1).2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxPair.2, hxL.2⟩, hxBare⟩
    have hContacts : T.card ≤ bareContacts G (J \ H) v := by
      have h := card_le_card hTsub
      exact h
    have hmBound := enlargement_chain_bounds hChain
    omega
  have hmCases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hmCases with hm | hm | hm | hm
  · subst m
    have hJ9 : J.card = 9 := by simpa using hJCard
    have hJHigh9 : (J ∩ H).card ≤ 3 := by simpa using hJHigh
    have hRetained9 : 6 ≤ bareContacts G (J \ H) v := by simpa using hRetained
    exact rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_nine_impossible
      ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hc4 hvZ hpv hJInd hLocal hJ9
      hJHigh9 hvNotJ hRetained9
  · subst m
    have hJ10 : J.card = 10 := by simpa using hJCard
    have hJHigh10 : (J ∩ H).card ≤ 5 := by simpa using hJHigh
    by_cases hpJ : p ∈ J
    · have hRetained10 : 5 ≤ bareContacts G (J \ H) v := by simpa using hRetained
      exact rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_ten_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hc4 hvZ hpv hJInd hLocal hJ10
        hJHigh10 hpJ hvNotJ hRetained10
    · have hRetained10 : 5 ≤ bareContacts G (J \ H) v := by have h := hDropRetained hpJ; omega
      exact rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_ten_dropped_p_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hc4 hJInd hLocal hJ10
        hJHigh10 hpJ hvNotJ hRetained10
  · subst m
    have hJ11 : J.card = 11 := by simpa using hJCard
    have hJHigh11 : (J ∩ H).card ≤ 7 := by simpa using hJHigh
    by_cases hpJ : p ∈ J
    · have hRetained11 : 4 ≤ bareContacts G (J \ H) v := by simpa using hRetained
      exact rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_eleven_retained_p_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hc4 hvZ hpv hJInd hLocal hJ11
        hJHigh11 hpJ hvNotJ hRetained11
    · have hRetained11 : 5 ≤ bareContacts G (J \ H) v := hDropRetained hpJ
      exact rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_eleven_dropped_p_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hc4 hJInd hLocal hJ11
        hJHigh11 hpJ hvNotJ hRetained11
  · subst m
    have hJ12 : J.card = 12 := by simpa using hJCard
    have hJHigh12 : (J ∩ H).card ≤ 9 := by simpa using hJHigh
    by_cases hpJ : p ∈ J
    · have hRetained12 : 3 ≤ bareContacts G (J \ H) v := by simpa using hRetained
      exact rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_twelve_retained_p_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hc4 hvZ hpv hJInd hLocal hJ12
        hJHigh12 hpJ hvNotJ hRetained12
    · have hRetained12 : 4 ≤ bareContacts G (J \ H) v := hDropRetained hpJ
      exact rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_local_twelve_dropped_p_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hWidth hz hpH hp10 hc4 hJInd hLocal hJ12
        hJHigh12 hpJ hvNotJ hRetained12

end Erdos151.Order67

#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_z_four_width_eleven_four_spoke_V_successor_impossible
