import Order67ThirteenHighTwelveNoEightCrossingPRow
import Order67ThirteenHighTwelveNoEightCrossingFive
import Order67ThirteenHighTwelveNoEightCrossingLeaf
import Order67ThirteenHighTwelveNoEightNineAGradeTenCrossingSupport
import Order67ThirteenHighTwelveNoEightNineAUniqueGradeTen
import Order67ThirteenHighTwelveNoEightAGradeTenSevenToNine

/-! Cross the actual high supports of the P–A terminals to exclude coexistence. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveCrossing

open Classical in
theorem rank_twelve_no_eight_a_grade_ten_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) : False := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  have hAH : A ⊆ H := filter_subset _ _
  have hType (a : Fin 67) (ha : a ∈ A) : bareDegree G a = 9 ∧ spokes G H a = 7 :=
    (mem_filter.mp ha).2
  have hADeg (a : Fin 67) (ha : a ∈ A) : bareContacts G H a = 2 := by
    obtain ⟨ha9, ha7⟩ := hType a ha
    have hc := rank_twelve_high_contacts_add_spokes G H a
    omega
  have hPNotA (q : Fin 67) (hq10 : bareDegree G q = 10) : q ∉ A :=
    fun h => by have := (hType q h).1; omega
  have hPDeg (q : Fin 67) (hqH : q ∈ H) (hq10 : bareDegree G q = 10) :
      bareContacts G H q = 5 := by
    have hs := (rank_twelve_no_eight_a_grade_ten_at_least_seven ctx hH hAlpha hSp
      hqH hq10 hvH hv9 hv7).2
    have hc := rank_twelve_high_contacts_add_spokes G H q
    omega
  obtain ⟨hA7, hA9⟩ := rank_twelve_no_eight_a_grade_ten_seven_to_nine
    ctx hH hAlpha hSp hpH hp10 hvH hv9 hv7
  change 7 ≤ A.card at hA7
  change A.card ≤ 9 at hA9
  obtain ⟨u, huH, hu10, a, haH, ha9, ha7, hau⟩ :=
    rank_twelve_no_eight_a_grade_ten_exists_p_a_edge ctx hH hAlpha hSp hpH hp10 hvH hv9 hv7
  obtain ⟨X, S, hXH, hX6, hXInd, hXLower, hSA, hCases⟩ :=
    rank_twelve_no_eight_p_a_crossing_support ctx hH hAlpha hSp huH hu10 haH ha9 ha7 hau
  have hPure (y : Fin 67) (hyOut : y ∈ H \ X) (hyA : y ∉ A)
      (hyNotTen : bareDegree G y ≠ 10) (hyMeet : ∃ b ∈ S, Bare G y b) :
      ∃ T : Finset (Fin 67), T ⊆ H ∧ T.card = 6 ∧ G.IsIndepSet T ∧ y ∈ T ∧
        (∀ z ∈ T, bareDegree G z = 9) ∧
        (∀ z ∈ H \ T, bareContacts G T z ≤ 2) ∧ 3 ≤ bareContacts G H y := by
    obtain ⟨b, hbS, hyb⟩ := hyMeet
    have hbA := hSA hbS
    obtain ⟨hb9, hb7⟩ := hType b hbA
    have hyH := (mem_sdiff.mp hyOut).1
    have hyCap := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hyH
    have hyX2 := hXLower y hyOut
    have hyLe := card_le_card (filter_subset_filter (Bare G y) hXH)
    change bareContacts G X y ≤ bareContacts G H y at hyLe
    have hyCut := rank_twelve_high_contacts_add_spokes G H y
    have hy6 : spokes G H y ≤ 6 := by
      by_contra! h
      have h7 := hSp y hyH
      exact hyA (mem_filter.mpr ⟨hyH, by omega⟩)
    obtain ⟨J, hJ, _, _, hWidth, hyJ, hGrades, hCaps, hyDeg⟩ :=
      rank_twelve_no_eight_pure_support_at_nonA_neighbor ctx hH hAlpha hSp
        (hAH hbA) hb9 hb7 hyH hyNotTen hy6 (flipBare hyb)
    exact ⟨J ∩ H, inter_subset_right, hWidth, hJ.mono (coe_subset.mpr inter_subset_left),
      mem_inter.mpr ⟨hyJ, hyH⟩, hGrades, hCaps, hyDeg⟩
  rcases hCases with ⟨hS5, rfl⟩ | ⟨hS4, x, hxH, hux, hx8, hx7, rfl⟩
  · obtain ⟨q, hqOut, hq3, _⟩ :=
      five_support_columns hH (hSA.trans hAH) huH (fun h => hPNotA u hu10 (hSA h))
        hS5 (hPDeg u huH hu10) (fun a ha => hADeg a (hSA ha)) hXInd hXLower
    obtain ⟨hqH, hqX⟩ := mem_sdiff.mp hqOut
    have hqu : q ≠ u := fun h => hqX (h ▸ mem_insert_self _ _)
    have hqA : q ∉ A := by
      intro hqA
      have hLe := card_le_card (filter_subset_filter (Bare G q) hXH)
      change bareContacts G (insert u S) q ≤ bareContacts G H q at hLe
      have := hADeg q hqA
      omega
    have hqMeet : ∃ b ∈ S, Bare G q b := by
      by_contra! h
      have hs : (insert u S).filter (Bare G q) ⊆ {u} := by
        intro b hb
        obtain ⟨hbX, hqb⟩ := mem_filter.mp hb
        rcases mem_insert.mp hbX with rfl | hbS
        · exact mem_singleton_self _
        · exact (h b hbS hqb).elim
      have hc := card_le_card hs
      change bareContacts G (insert u S) q ≤ ({u} : Finset _).card at hc
      simp [hq3] at hc
    have hq10 : bareDegree G q = 10 := by
      by_contra hn
      obtain ⟨T, hTH, hT6, hTInd, hqT, _, hTCap, _⟩ := hPure q hqOut hqA hn hqMeet
      exact rank_twelve_no_eight_crossing_support_no_omitted_high_excess
        hXH hTH hX6 hT6 hXInd hTInd hXLower hTCap ⟨q, mem_sdiff.mpr ⟨hqT, hqX⟩, by omega⟩
    by_cases hAeq : A.card = 9
    · exact hqu (rank_twelve_no_eight_nine_a_unique_grade_ten ctx hH hAlpha hSp hAeq hqH hq10 huH hu10)
    obtain ⟨b, hbS, hqb⟩ := hqMeet
    have hbA := hSA hbS
    obtain ⟨hb9, hb7⟩ := hType b hbA
    obtain ⟨T, V, _, _, hTInd, hTLower, hVA, hTCases⟩ :=
      rank_twelve_no_eight_p_a_crossing_support ctx hH hAlpha hSp hqH hq10 (hAH hbA) hb9 hb7
        (flipBare hqb)
    rcases hTCases with ⟨hV5, rfl⟩ | ⟨_, w, hwH, _, hw8, hw7, _⟩
    · apply five_supports_impossible hH hAH (by omega) hSA hVA hS5 hV5 huH hqH
        (hPNotA u hu10) hqA hqu.symm (hPDeg u huH hu10) (hPDeg q hqH hq10)
        hADeg hXInd hTInd hXLower hTLower hq3
      intro r hr hrMeet
      obtain ⟨hrH, hrOut⟩ := mem_sdiff.mp hr
      have hrX : r ∈ H \ insert u S := mem_sdiff.mpr ⟨hrH, fun h => hrOut (mem_union_left _ h)⟩
      have hrA : r ∉ A := fun h => hrOut (mem_union_right _ h)
      by_cases hr10 : bareDegree G r = 10
      · have := hPDeg r hrH hr10
        omega
      · obtain ⟨_, _, _, _, _, _, _, hrDeg⟩ := hPure r hrX hrA hr10 hrMeet
        exact hrDeg
    · have hwX : w ∉ insert u S := by
        intro hw
        rcases mem_insert.mp hw with rfl | hwS
        · omega
        · have := (hType w (hSA hwS)).1
          omega
      have hLow := hXLower w (mem_sdiff.mpr ⟨hwH, hwX⟩)
      have hLe := card_le_card (filter_subset_filter (Bare G w) hXH)
      change bareContacts G (insert u S) w ≤ bareContacts G H w at hLe
      have hCut := rank_twelve_high_contacts_add_spokes G H w
      omega
  · have hxA : x ∉ A := fun h => by have := (hType x h).1; omega
    have hx1 : bareContacts G H x = 1 := by
      have hc := rank_twelve_high_contacts_add_spokes G H x
      omega
    apply leaf_support_impossible hH hAH hA7 hA9 huH hxH (hPNotA u hu10) hxA hux
      hSA hS4 (hPDeg u huH hu10) hx1 hADeg hXInd hXLower
    intro y hy hyMeet
    obtain ⟨hyH, hyOut⟩ := mem_sdiff.mp hy
    have hyX : y ∈ H \ insert u (insert x S) :=
      mem_sdiff.mpr ⟨hyH, fun h => hyOut (mem_union_left _ h)⟩
    have hyA : y ∉ A := fun h => hyOut (mem_union_right _ h)
    by_cases hy10 : bareDegree G y = 10
    · exact hPDeg y hyH hy10
    · obtain ⟨T, hTH, hT6, hTInd, _, hTGrade, hTCap, _⟩ := hPure y hyX hyA hy10 hyMeet
      have hxT : x ∉ T := fun h => by have := hTGrade x h; omega
      have hxX : x ∈ insert u (insert x S) := mem_insert_of_mem (mem_insert_self _ _)
      have hxLe := card_le_card (filter_subset_filter (Bare G x) hTH)
      change bareContacts G T x ≤ bareContacts G H x at hxLe
      exact (rank_twelve_no_eight_crossing_support_no_omitted_high_deficit
        hXH hTH hX6 hT6 hXInd hTInd hXLower hTCap ⟨x, mem_sdiff.mpr ⟨hxX, hxT⟩, by omega⟩).elim

#print axioms rank_twelve_no_eight_a_grade_ten_impossible
end Erdos151.Order67
