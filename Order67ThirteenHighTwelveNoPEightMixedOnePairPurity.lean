import Order67ThirteenHighTwelveNoPEightMixedOnePairRetention
import Order67ThirteenHighTwelveNoPTenMixedNineSevenPureRound4

/-! All highs are pure of grade nine in the remaining one-pair profile. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_p_eight_one_pair_all_pure {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI0 : (noPEightIsolates G H).card = 0) (hM2 : (noPEightPairMembers G H).card = 2) :
    ∀ x ∈ H, bareDegree G x = 9 ∧ PureAt G x := by
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let L := noPMixedLeaves G H
  let D := X.filter fun p => (L p).card = 2
  let S := X.filter fun p => (L p).card = 1
  obtain ⟨z,hz,hZ,hS2,hD2,hzB,hzC⟩ := rank_twelve_no_p_eight_one_pair_centers ctx hH hAlpha hP h8 hI0 hM2
  change X.filter (fun p => (L p).card = 0) = {z} at hZ
  change S.card = 2 at hS2
  change D.card = 2 at hD2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < D.card by omega)
  have hAttach := rank_twelve_no_p_eight_one_pair_attachment ctx hH hAlpha hP h8 hM2 z hz hZ
    ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have hzZ : z ∈ X.filter (fun q => (L q).card = 0) := hZ.symm ▸ mem_singleton_self z
  have hz0 := (mem_filter.mp hzZ).2
  have hType (p : Fin 67) (hp : p ∈ X) : bareDegree G p = 9 ∧ spokes G H p = 7 := by
    by_cases h0 : (L p).card = 0
    · have h : p = z := mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨hp,h0⟩)
      exact h.symm ▸ ⟨hzB,hzC⟩
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (L p).card by omega)
    obtain ⟨K⟩ := rank_twelve_no_p_eight_probe_at_leaf ctx hH hAlpha hP h8 hp hu
    obtain ⟨huH,hu8⟩ := mem_filter.mp (mem_filter.mp hu).1
    obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
    have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
    have hup : Bare G u p := flipBare (mem_filter.mp hu).2
    have hb : (L p).card ≤ 2 := rank_twelve_no_p_eight_center_bound ctx hH hAlpha hP h8 hp
    rcases (show (L p).card = 1 ∨ (L p).card = 2 by omega) with h1 | h2
    · obtain ⟨t,ht,htp⟩ := exists_mem_ne (show 1 < S.card by omega) p
      obtain ⟨htX,ht1⟩ := mem_filter.mp ht
      exact K.one_pair_single_grade ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hz hz0 (hAttach p hp h1)
        htX htp ht1 (hAttach t htX ht1)
    · obtain ⟨_,hB,hC,_⟩ := K.one_pair_double_constraints ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hM2 h2
      exact ⟨hB,hC⟩
  have hNine (p : Fin 67) (hp : p ∈ H) : bareDegree G p = 9 := by
    by_cases h : p ∈ U
    · exact (rank_twelve_no_p_eight_regular_of_no_isolate ctx hH hAlpha hP hI0 hp (mem_filter.mp h).2).1
    · exact (hType p (mem_sdiff.mpr ⟨hp,h⟩)).1
  intro p hp
  by_cases h : p ∈ U
  · exact ⟨hNine p hp,(rank_twelve_no_p_eight_regular_of_no_isolate ctx hH hAlpha hP hI0 hp (mem_filter.mp h).2).2.1⟩
  · exact ⟨hNine p hp,rank_twelve_no_p_ten_mixed_nine_seven_pure_round4 ctx hAlpha (fun q hq => (hNine q hq).le)
      (hNine p hp) (hType p (mem_sdiff.mpr ⟨hp,h⟩)).2⟩

#print axioms rank_twelve_no_p_eight_one_pair_all_pure
end Erdos151.Order67
