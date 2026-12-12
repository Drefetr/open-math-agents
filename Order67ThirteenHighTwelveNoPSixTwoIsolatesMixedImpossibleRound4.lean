import Order67ThirteenHighTwelveNoPSixTwoIsolatesFourActiveThreeInactiveRound4
import Order67ThirteenHighTwelveNoPSixTwoIsolatesInactiveCrossesRound4
import Order67ThirteenHighTwelveNoPSixTwoHighNeighborsSelectBothRound4
import Order67ThirteenHighTwelveNoPSixInactiveTenSixNeighborsSevenRound4

/-! Two exceptional marks contradict two saturated mixed terminals. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_six_two_isolates_mixed_impossible_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hTwo : (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card = 2)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hvNot8 : spokes G H v ≠ 8)
    (huv : Bare G u v) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let A := X.filter (fun x => 0 < bareContacts G U x)
  let Z := X.filter (fun x => bareContacts G U x = 0)
  have hCount := rank_twelve_no_p_six_two_isolates_four_active_three_inactive_round4 ctx hH hAlpha hP h6 hTwo huH hu8 hvH hvNot8 huv
  change A.card = 4 ∧ Z.card = 3 at hCount
  have huU : u ∈ U := mem_filter.mpr ⟨huH,hu8⟩
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hvH,fun hh => hvNot8 (mem_filter.mp hh).2⟩
  have hvPos : 0 < bareContacts G U v := card_pos.mpr ⟨u,mem_filter.mpr ⟨huU,flipBare huv⟩⟩
  have hvA : v ∈ A := mem_filter.mpr ⟨hvX,hvPos⟩
  obtain ⟨J,hJ,hLoc,hJ12,hChain,hvJ,hWidth,hR,hK,hD⟩ :=
    rank_twelve_no_p_six_bare_mixed_terminal_round4 ctx hH hAlpha hP h6 huH hu8 hvH huv
  have hK5 := rank_twelve_no_p_six_two_isolates_mixed_terminal_five_round4 ctx hH hAlpha hP h6 hTwo
    huH hu8 hvH huv hJ hLoc hJ12 hvJ hWidth hR hK hD
  let Q := (J ∩ H) \ (J ∩ U)
  have hTS : J ∩ U ⊆ J ∩ H := inter_subset_inter_left (filter_subset _ _)
  have hQ2 : Q.card = 2 := by
    change ((J ∩ H) \ (J ∩ U)).card = 2
    rw [card_sdiff_of_subset hTS,hWidth,hK5]
  have hvQ : v ∈ Q := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvJ,hvH⟩,fun hh => (mem_sdiff.mp hvX).2 (mem_inter.mp hh).2⟩
  have hQ1 : (Q.erase v).card = 1 := by rw [card_erase_of_mem hvQ,hQ2]
  obtain ⟨q,hq⟩ := card_pos.mp (by omega : 0 < (Q.erase v).card)
  have hqv : q ≠ v := (mem_erase.mp hq).1
  have hqQ := (mem_erase.mp hq).2
  have hqJ := (mem_inter.mp (mem_sdiff.mp hqQ).1).1
  have hqH := (mem_inter.mp (mem_sdiff.mp hqQ).1).2
  have hqNotU : q ∉ U := fun hh => (mem_sdiff.mp hqQ).2 (mem_inter.mpr ⟨hqJ,hh⟩)
  have hPair : Q = {v,q} := by
    have hs : ({v,q} : Finset (Fin 67)) ⊆ Q := by
      intro x hx; simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hvQ
      · exact hqQ
    apply (eq_of_subset_of_card_le hs ?_).symm
    simp [hQ2,hqv.symm]
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hUC := card_sdiff_add_card_inter U J
  rw [inter_comm] at hUC
  change (U \ J).card + (J ∩ U).card = U.card at hUC
  change (J ∩ U).card = 5 at hK5
  have hUOne : (U \ J).card ≤ 1 := by change U.card = 6 at h6; omega
  have hqZero : bareContacts G U q = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨htU,hqt⟩ := mem_filter.mp ht
    have htJ : t ∉ J := fun hh => hJ hqJ hh hqt.1.ne hqt.1
    have he : t = u := card_le_one.mp hUOne t (mem_sdiff.mpr ⟨htU,htJ⟩) u (mem_sdiff.mpr ⟨huU,huJ⟩)
    subst t
    have huCap := rank_twelve_no_p_eight_spoke_high_contact_cap ctx hH hAlpha hP huH hu8
    have hvF : v ∈ H.filter (Bare G u) := mem_filter.mpr ⟨hvH,huv⟩
    have hqF : q ∈ H.filter (Bare G u) := mem_filter.mpr ⟨hqH,flipBare hqt⟩
    exact hqv (card_le_one.mp huCap q hqF v hvF)
  have hqZ : q ∈ Z := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hqH,hqNotU⟩,hqZero⟩
  have hZ2 : 0 < (Z.erase q).card := by rw [card_erase_of_mem hqZ]; omega
  obtain ⟨z,hz⟩ := card_pos.mp hZ2
  have hzq : z ≠ q := (mem_erase.mp hz).1
  have hzZ := (mem_erase.mp hz).2
  have hzX := (mem_filter.mp hzZ).1
  have hzZero := (mem_filter.mp hzZ).2
  have hzH := (mem_sdiff.mp hzX).1
  have hzNotU := (mem_sdiff.mp hzX).2
  have hzv : z ≠ v := by intro hh; subst z; omega
  have hzJ : z ∉ J := by
    intro hh
    have hzQ : z ∈ Q := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hh,hzH⟩,fun h => hzNotU (mem_inter.mp h).2⟩
    rw [hPair] at hzQ
    rcases mem_insert.mp hzQ with h | h
    · exact hzv h
    · exact hzq (mem_singleton.mp h)
  have hzu : z ≠ u := fun hh => hzNotU (hh.symm ▸ huU)
  have hzO : z ∈ (H \ J).erase u := mem_erase.mpr ⟨hzu,mem_sdiff.mpr ⟨hzH,hzJ⟩⟩
  have hCross := rank_twelve_no_p_six_two_isolates_inactive_crosses_both_round4
    ctx hH hAlpha hP h6 hTwo huH hu8 hvH huv hJ hLoc hJ12 hvJ hWidth hR hK5 hD
    hqv.symm hPair hzO hzNotU hzZero
  have hGrades := rank_twelve_no_p_six_two_isolates_five_terminal_grades_round4 ctx hH hAlpha hP h6
    huH hu8 hvH huv hJ hLoc hJ12 hvJ hWidth hR hK5 hD hTwo
  have hqGrade := hGrades q hqQ
  have hqz : Bare G q z := flipBare hCross.2
  have hzRow : z ∈ bareRow G q ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hqz⟩,hzH⟩
  have hz7 := rank_twelve_no_p_six_inactive_ten_six_neighbors_seven_round4 ctx hH hAlpha hP h6 hqH hqGrade.1 hqGrade.2 hqZero z hzRow
  have hzExact := rank_twelve_no_p_six_seven_spoke_two_neighbors_exact_round4 ctx hH hAlpha hP h6 hzH hz7 hvH hqH hqv.symm hCross.1 hCross.2
  have hApos : 0 < (A.erase v).card := by rw [card_erase_of_mem hvA]; omega
  obtain ⟨r,hr⟩ := card_pos.mp hApos
  have hrv : r ≠ v := (mem_erase.mp hr).1
  have hrA := (mem_erase.mp hr).2
  have hrX := (mem_filter.mp hrA).1
  have hrPos := (mem_filter.mp hrA).2
  have hrH := (mem_sdiff.mp hrX).1
  have hrNotU := (mem_sdiff.mp hrX).2
  have hrNot8 : spokes G H r ≠ 8 := fun hh => hrNotU (mem_filter.mpr ⟨hrH,hh⟩)
  have hrq : r ≠ q := by intro hh; subst r; omega
  obtain ⟨t,ht⟩ := card_pos.mp hrPos
  obtain ⟨htU,hrt⟩ := mem_filter.mp ht
  obtain ⟨htH,ht8⟩ := mem_filter.mp htU
  obtain ⟨K,hK,hKLoc,hK12,hKChain,hrK,hKWidth,hKR,hKK,hKD⟩ :=
    rank_twelve_no_p_six_bare_mixed_terminal_round4 ctx hH hAlpha hP h6 htH ht8 hrH (flipBare hrt)
  have hK5 := rank_twelve_no_p_six_two_isolates_mixed_terminal_five_round4 ctx hH hAlpha hP h6 hTwo
    htH ht8 hrH (flipBare hrt) hK hKLoc hK12 hrK hKWidth hKR hKK hKD
  have hKGrades := rank_twelve_no_p_six_two_isolates_five_terminal_grades_round4 ctx hH hAlpha hP h6
    htH ht8 hrH (flipBare hrt) hK hKLoc hK12 hrK hKWidth hKR hK5 hKD hTwo
  have hzK : z ∉ K := by
    intro hh
    have hzQ : z ∈ (K ∩ H) \ (K ∩ U) := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hh,hzH⟩,fun ht => hzNotU (mem_inter.mp ht).2⟩
    have hz6 := (hKGrades z hzQ).2
    omega
  have hzt : z ≠ t := fun hh => hzNotU (hh.symm ▸ htU)
  have hzO2 : z ∈ (H \ K).erase t := mem_erase.mpr ⟨hzt,mem_sdiff.mpr ⟨hzH,hzK⟩⟩
  have hSat2 := rank_twelve_no_p_six_two_isolates_terminal_crossings_round4 ctx hH hAlpha hP h6 hTwo
    htH ht8 hrH (flipBare hrt) hK hKLoc hK12 hrK hKWidth hKR hK5 hKD
  have hCross2 := hSat2.2.2 z hzO2 hzNotU
  obtain ⟨hvK,hqK⟩ := rank_twelve_no_p_six_two_high_neighbors_crossing_selects_both_round4 hqv.symm hzExact hCross2
  let Q2 := (K ∩ H) \ (K ∩ U)
  have hQ2card : Q2.card = 2 := by
    change ((K ∩ H) \ (K ∩ U)).card = 2
    rw [card_sdiff_of_subset (inter_subset_inter_left (show U ⊆ H from filter_subset _ _)),hKWidth,hK5]
  have hrQ2 : r ∈ Q2 := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hrK,hrH⟩,fun hh => hrNotU (mem_inter.mp hh).2⟩
  have hvQ2 : v ∈ Q2 := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvK,hvH⟩,fun hh => (mem_sdiff.mp hvX).2 (mem_inter.mp hh).2⟩
  have hqQ2 : q ∈ Q2 := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hqK,hqH⟩,fun hh => hqNotU (mem_inter.mp hh).2⟩
  have hSub : ({r,v,q} : Finset (Fin 67)) ⊆ Q2 := by
    intro x hx; simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hrQ2
    · exact hvQ2
    · exact hqQ2
  have hh := card_le_card hSub
  have hThree : ({r,v,q} : Finset (Fin 67)).card = 3 := by simp [hrv,hrq,hqv.symm]
  omega

#print axioms rank_twelve_no_p_six_two_isolates_mixed_impossible_round4
end Erdos151.Order67
