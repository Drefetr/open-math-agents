import Order67ThirteenHighElevenNoEightAllGradeNineElevenA
import Order67BarePacking

/-! Five common low neighbours rule out a local ten-successor of either six-spoke
exception. The same excess estimate also rules out a width-six maximum successor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_eleven_a_exception_local_ten_impossible_of_common_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hpH : p ∈ H) (hqH : q ∈ H) (hpq : p ≠ q)
    (hp6 : spokes G H p = 6) (hq6 : spokes G H q = 6)
    (hCommon : 5 ≤ (((lows H).filter (Bare G p)) ∩ ((lows H).filter (Bare G q))).card)
    {J : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ10 : J.card = 10)
    (hWidth : (J ∩ H).card = 5)
    (hStep : OrdinaryEnlargementStep G (bareRow G p) J) : False := by
  let A := bareRow G p
  let L := lows H
  let C := (L.filter (Bare G p)) ∩ (L.filter (Bare G q))
  have hpRowCard : A.card = 9 := (TwelveHighUpper.bare_row_card p).trans (hGrade p hpH)
  have hpHighCard : (A ∩ H).card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) p).1
    change (A ∩ H).card + spokes G H p = bareDegree G p at h
    rw [hp6,hGrade p hpH] at h
    omega
  have hpLowCard : (A \ H).card = 6 := by
    have h := card_sdiff_add_card_inter A H
    change (A \ H).card + (A ∩ H).card = A.card at h
    omega
  have hLowSubset : C ⊆ A \ H := by
    intro z hz
    have hzL := (mem_inter.mp hz).1
    have hzP := (mem_filter.mp hzL).2
    have hzNotH : z ∉ H := (mem_sdiff.mp (mem_filter.mp hzL).1).2
    have hzA : z ∈ A := mem_filter.mpr ⟨mem_univ _,hzP⟩
    exact mem_sdiff.mpr ⟨hzA,hzNotH⟩
  have hCommonCard : 5 ≤ C.card := by simpa [C] using hCommon
  have hLoss : (A \ J).card ≤ 1 := hStep.lost
  have hCkeep : 4 ≤ (C ∩ J).card := by
    have hCsplit := card_inter_add_card_sdiff C J
    have hCsub : C \ J ⊆ (A \ H) \ J := sdiff_subset_sdiff_left J hLowSubset
    have hALost : ((A \ H) \ J).card ≤ 1 :=
      (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : A \ H ⊆ A))).trans hLoss
    have hCLost : (C \ J).card ≤ 1 := (card_le_card hCsub).trans hALost
    omega
  have hCcontactsP : 4 ≤ bareContacts G J p := by
    have hSub : C ∩ J ⊆ J.filter (Bare G p) := by
      intro z hz
      have hzC := (mem_inter.mp hz).1
      have hzP := (mem_filter.mp (mem_inter.mp hzC).1).2
      exact mem_filter.mpr ⟨(mem_inter.mp hz).2,hzP⟩
    have hc := card_le_card hSub
    change (C ∩ J).card ≤ bareContacts G J p at hc
    omega
  have hCcontactsQ : 4 ≤ bareContacts G J q := by
    have hSub : C ∩ J ⊆ J.filter (Bare G q) := by
      intro z hz
      have hzC := (mem_inter.mp hz).1
      have hzQ := (mem_filter.mp (mem_inter.mp hzC).2).2
      exact mem_filter.mpr ⟨(mem_inter.mp hz).2,hzQ⟩
    have hc := card_le_card hSub
    change (C ∩ J).card ≤ bareContacts G J q at hc
    omega
  have hpLowPos : 0 < bareContacts G (J \ H) p := by
    have hSub : (C ∩ J) ⊆ (J \ H).filter (Bare G p) := by
      intro z hz
      have hzC := (mem_inter.mp hz).1
      have hzL : z ∈ L := (mem_filter.mp (mem_inter.mp hzC).1).1
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hz).2,(mem_sdiff.mp hzL).2⟩,
        (mem_filter.mp (mem_inter.mp hzC).1).2⟩
    have hc := card_le_card hSub
    change (C ∩ J).card ≤ bareContacts G (J \ H) p at hc
    omega
  have hqLowPos : 0 < bareContacts G (J \ H) q := by
    have hSub : (C ∩ J) ⊆ (J \ H).filter (Bare G q) := by
      intro z hz
      have hzC := (mem_inter.mp hz).1
      have hzL : z ∈ L := (mem_filter.mp (mem_inter.mp hzC).1).1
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hz).2,(mem_sdiff.mp hzL).2⟩,
        (mem_filter.mp (mem_inter.mp hzC).2).2⟩
    have hc := card_le_card hSub
    change (C ∩ J).card ≤ bareContacts G (J \ H) q at hc
    omega
  have hpJ : p ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ hpLowPos
  have hqJ : q ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ hqLowPos
  have hpContacts : 8 ≤ bareContacts G J p := by
    have hSub : A ∩ J ⊆ J.filter (Bare G p) := by
      intro z hz
      exact mem_filter.mpr ⟨(mem_inter.mp hz).2,(mem_filter.mp (mem_inter.mp hz).1).2⟩
    have hPart := card_inter_add_card_sdiff A J
    have hc := card_le_card hSub
    change (A ∩ J).card ≤ bareContacts G J p at hc
    rw [hpRowCard] at hPart
    omega
  have hFloor : 63 ≤ effective G J :=
    effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal hJ10
  change 63 ≤ ∑ z ∈ univ \ J, min (bareContacts G J z) 2 at hFloor
  have hBoth := effective_sum_add_two_excess_le_bare_sum hJ hpJ hqJ hpq
  have hRawCap : (∑ z ∈ J, bareDegree G z) ≤ 70 := by
    have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := J) (r := 9)
      (fun z hz => (hGrade z (mem_inter.mp hz).2).le)
    have hPart := card_sdiff_add_card_inter J H
    have hLowCap := card_le_card (sdiff_subset : J \ H ⊆ J)
    change (J \ H).card + (J ∩ H).card = J.card at hPart
    rw [hJ10,hWidth] at hPart
    have hLowCard : (J \ H).card = 5 := by omega
    rw [hLowCard,hWidth] at hCap
    norm_num at hCap ⊢
    exact hCap
  change (∑ z ∈ univ \ J, min (bareContacts G J z) 2) +
      (bareContacts G J p - 2) + (bareContacts G J q - 2) ≤ _ at hBoth
  have hpExcess : 6 ≤ bareContacts G J p - 2 := by omega
  have hqExcess : 2 ≤ bareContacts G J q - 2 := by omega
  have : 71 ≤ ∑ z ∈ J, bareDegree G z := by omega
  omega

open Classical in
theorem rank_eleven_eleven_a_exception_maximum_six_width_impossible_of_common_five
    {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hpH : p ∈ H) (hqH : q ∈ H) (hpq : p ≠ q)
    (hp6 : spokes G H p = 6) (hq6 : spokes G H q = 6)
    (hCommon : 5 ≤ (((lows H).filter (Bare G p)) ∩ ((lows H).filter (Bare G q))).card)
    (hK : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hK11 : K.card = 11)
    (hWidth : (K ∩ H).card = 6)
    (hLost : (bareRow G p \ K).card ≤ 2)
    (hpContacts : 7 ≤ bareContacts G K p) : False := by
  let A := bareRow G p
  let L := lows H
  let C := (L.filter (Bare G p)) ∩ (L.filter (Bare G q))
  have hLowSubset : C ⊆ A \ H := by
    intro z hz
    have hzL := (mem_inter.mp hz).1
    have hzP := (mem_filter.mp hzL).2
    have hzNotH : z ∉ H := (mem_sdiff.mp (mem_filter.mp hzL).1).2
    have hzA : z ∈ A := mem_filter.mpr ⟨mem_univ _,hzP⟩
    exact mem_sdiff.mpr ⟨hzA,hzNotH⟩
  have hCommonCard : 5 ≤ C.card := by simpa [C] using hCommon
  have hCkeep : 3 ≤ (C ∩ K).card := by
    have hCsplit := card_inter_add_card_sdiff C K
    have hCsub : C \ K ⊆ (A \ H) \ K := sdiff_subset_sdiff_left K hLowSubset
    have hALost : ((A \ H) \ K).card ≤ 2 :=
      (card_le_card (sdiff_subset_sdiff_left K (sdiff_subset : A \ H ⊆ A))).trans hLost
    have hCLost : (C \ K).card ≤ 2 := (card_le_card hCsub).trans hALost
    omega
  have hpLowPos : 0 < bareContacts G (K \ H) p := by
    have hSub : C ∩ K ⊆ (K \ H).filter (Bare G p) := by
      intro z hz
      have hzC := (mem_inter.mp hz).1
      have hzL : z ∈ L := (mem_filter.mp (mem_inter.mp hzC).1).1
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hz).2,(mem_sdiff.mp hzL).2⟩,
        (mem_filter.mp (mem_inter.mp hzC).1).2⟩
    have hc := card_le_card hSub
    change (C ∩ K).card ≤ bareContacts G (K \ H) p at hc
    omega
  have hqLowPos : 0 < bareContacts G (K \ H) q := by
    have hSub : C ∩ K ⊆ (K \ H).filter (Bare G q) := by
      intro z hz
      have hzC := (mem_inter.mp hz).1
      have hzL : z ∈ L := (mem_filter.mp (mem_inter.mp hzC).1).1
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hz).2,(mem_sdiff.mp hzL).2⟩,
        (mem_filter.mp (mem_inter.mp hzC).2).2⟩
    have hc := card_le_card hSub
    change (C ∩ K).card ≤ bareContacts G (K \ H) q at hc
    omega
  have hqContacts : 3 ≤ bareContacts G K q := by
    have hSub : C ∩ K ⊆ K.filter (Bare G q) := by
      intro z hz
      have hzC := (mem_inter.mp hz).1
      exact mem_filter.mpr ⟨(mem_inter.mp hz).2,(mem_filter.mp (mem_inter.mp hzC).2).2⟩
    have hc := card_le_card hSub
    change (C ∩ K).card ≤ bareContacts G K q at hc
    omega
  have hpK : p ∉ K := TwelveHighUpper.omitted_of_positive_low_contacts hK hpLowPos
  have hqK : q ∉ K := TwelveHighUpper.omitted_of_positive_low_contacts hK hqLowPos
  have hFloor : 74 ≤ effective G K :=
    effective_floor_at_local_eleven c.fourFree c.no14 hK hLocal hK11
  change 74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2 at hFloor
  have hRawCap : (∑ z ∈ K, bareDegree G z) ≤ 79 := by
    have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := K) (r := 9)
      (fun z hz => (hGrade z (mem_inter.mp hz).2).le)
    have hPart := card_sdiff_add_card_inter K H
    change (K \ H).card + (K ∩ H).card = K.card at hPart
    rw [hK11,hWidth] at hPart
    have hLowCard : (K \ H).card = 5 := by omega
    rw [hLowCard,hWidth] at hCap
    norm_num at hCap ⊢
    exact hCap
  have hBoth := effective_sum_add_two_excess_le_bare_sum hK hpK hqK hpq
  change (∑ z ∈ univ \ K, min (bareContacts G K z) 2) +
      (bareContacts G K p - 2) + (bareContacts G K q - 2) ≤ _ at hBoth
  have hpExcess : 5 ≤ bareContacts G K p - 2 := by omega
  have hqExcess : 1 ≤ bareContacts G K q - 2 := by omega
  have : 80 ≤ ∑ z ∈ K, bareDegree G z := by omega
  omega

open Classical in
theorem rank_eleven_eleven_a_exception_forces_seven_width_maximum_of_common_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hpH : p ∈ H) (hqH : q ∈ H) (hpq : p ≠ q)
    (hp6 : spokes G H p = 6) (hq6 : spokes G H q = 6)
    (hCommon : 5 ≤ (((lows H).filter (Bare G p)) ∩ ((lows H).filter (Bare G q))).card) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ K.card = 11 ∧
      OrdinaryLocal G K ∧ (K ∩ H).card = 7 ∧
      6 ≤ bareContacts G K p ∧
      3 ≤ bareContacts G K q := by
  obtain ⟨J,hJ,hStep,hOutcome⟩ :=
    rank_eleven_all_grade_nine_exception_row_local_or_maximum_profile
      c hH hAlpha hGrade hpH (hGrade p hpH) hp6
  have hJ10 : J.card = 10 := by
    rw [hStep.size,TwelveHighUpper.bare_row_card,(hGrade p hpH)]
  rcases hOutcome with ⟨hLocal,hWidth,_⟩ | ⟨hJNonlocal,K,hK,hSecond,hK11,hKwidth,hKupper,hLowExact,hSaturation⟩
  · exact False.elim (rank_eleven_eleven_a_exception_local_ten_impossible_of_common_five
      c hH hAlpha hGrade hpH hqH hpq hp6 hq6 hCommon hJ hLocal hJ10 hWidth hStep)
  · have hIKLost : (bareRow G p \ K).card ≤ 2 := by
      have hSub : bareRow G p \ K ⊆ (bareRow G p \ J) ∪ (J \ K) := by
        intro z hz
        by_cases hzJ : z ∈ J
        · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hzJ,(mem_sdiff.mp hz).2⟩))
        · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,hzJ⟩))
      have hCard := card_le_card hSub
      have hUnion := card_union_le (bareRow G p \ J) (J \ K)
      have hLost1 := hStep.lost
      have hLost2 := hSecond.lost
      omega
    have hKLocal : OrdinaryLocal G K :=
      ordinary_local_of_maximum_independent hK (hK11.trans hAlpha.symm)
    by_cases hSix : (K ∩ H).card = 6
    · have hContactsP : bareContacts G K p = 7 := (hSaturation hSix).2.1
      exact False.elim (rank_eleven_eleven_a_exception_maximum_six_width_impossible_of_common_five
        c hH hAlpha hGrade hpH hqH hpq hp6 hq6 hCommon hK hKLocal hK11 hSix hIKLost
        (by omega))
    · have hWidth : (K ∩ H).card = 7 := by omega
      have hpContacts : 6 ≤ bareContacts G K p := by
        have hKeep : 9 ≤ bareContacts G K p + 2 := by
          have hRow : (bareRow G p).card = 9 := (TwelveHighUpper.bare_row_card p).trans (hGrade p hpH)
          have hPart := card_inter_add_card_sdiff (bareRow G p) K
          have hSub : bareRow G p ∩ K ⊆ K.filter (Bare G p) := by
            intro z hz
            exact mem_filter.mpr ⟨(mem_inter.mp hz).2,(mem_filter.mp (mem_inter.mp hz).1).2⟩
          have hCard := card_le_card hSub
          change (bareRow G p ∩ K).card ≤ bareContacts G K p at hCard
          rw [hRow] at hPart
          omega
        omega
      have hContactsQ : 3 ≤ bareContacts G K q := by
        let C := (lows H).filter (Bare G p) ∩ (lows H).filter (Bare G q)
        have hCcard : 5 ≤ C.card := by simpa [C] using hCommon
        have hCLost : (C \ K).card ≤ 2 := by
          have hSub : C \ K ⊆ (bareRow G p \ H) \ K := by
            apply sdiff_subset_sdiff_left
            intro z hz
            have hzL := (mem_inter.mp hz).1
            have hzP := (mem_filter.mp hzL).2
            have hzNotH := (mem_sdiff.mp (mem_filter.mp hzL).1).2
            exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hzP⟩,hzNotH⟩
          have hLowSub : bareRow G p \ H ⊆ bareRow G p := sdiff_subset
          calc
            (C \ K).card ≤ ((bareRow G p \ H) \ K).card := card_le_card hSub
            _ ≤ (bareRow G p \ K).card := card_le_card (sdiff_subset_sdiff_left K hLowSub)
            _ ≤ 2 := hIKLost
        have hSplit := card_inter_add_card_sdiff C K
        have hSub : C ∩ K ⊆ K.filter (Bare G q) := by
          intro z hz
          have hzC := (mem_inter.mp hz).1
          exact mem_filter.mpr ⟨(mem_inter.mp hz).2,(mem_filter.mp (mem_inter.mp hzC).2).2⟩
        have hc := card_le_card hSub
        change (C ∩ K).card ≤ bareContacts G K q at hc
        omega
      exact ⟨K,hK,hK11,hKLocal,hWidth,hpContacts,hContactsQ⟩

end Erdos151.Order67
