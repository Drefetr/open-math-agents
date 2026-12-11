import Order67ThirteenHighElevenTwoElevenCrossing
import Order67ThirteenHighElevenTwoElevenLocalTen
import Order67ThirteenHighElevenTwoElevenW
import Order67ThirteenHighElevenTwoNearEleven

/-! Degree eleven with two or three spokes is impossible at two isolates. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_two_eights_grade_eleven_one_spoke
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (hp : p ∈ H) (hp11 : bareDegree G p = 11) :
    spokes G H p = 1 := by
  have hpBound := rank_eleven_two_eights_grade_eleven_spokes c hH hAlpha hTwo hp hp11
  by_contra hpNe
  have hp2 : 2 ≤ spokes G H p := by omega
  obtain ⟨s,hs,w,hw,hs9,hs7,_,hsRow⟩ := rank_eleven_two_eights_grade_eleven_crossing c hH hAlpha hTwo hp hp11 hp2
  let A := bareRow G s
  let L := A \ H
  have hsH := (mem_filter.mp hs).1
  have hps := (mem_filter.mp hs).2
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent s
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card s).trans hs9
  have hpA : p ∈ A ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
    ⟨hps.1.symm,fun ⟨z,hzs,hzp⟩ => hps.2 ⟨z,hzp,hzs⟩⟩⟩,hp⟩
  have hA2 : (A ∩ H).card = 2 := by
    have hh := (bare_row_cut (G := G) (H := H) s).1
    change (A ∩ H).card + spokes G H s = bareDegree G s at hh
    omega
  have hL7 : L.card = 7 := by
    have hh := card_sdiff_add_card_inter A H
    change L.card + (A ∩ H).card = A.card at hh
    omega
  obtain ⟨J,m,hJ,hLoc,hChain⟩ := exists_ordinary_local_after_enlargements hA
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  change J.card = A.card + m at hSize
  change (A \ J).card ≤ m at hLost
  have hMax := hJ.card_le_indepNum.trans_eq hAlpha
  have ht := enlargement_chain_high_count (H := H) hChain
  change (J ∩ H).card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * m at ht
  have hLow : 7 ≤ bareContacts G (J \ H) s + m := by
    have hLostL := (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : L ⊆ A))).trans hLost
    change (L \ J).card ≤ m at hLostL
    have hPart := card_sdiff_add_card_inter L J
    have hSub : L ∩ J ⊆ (J \ H).filter (Bare G s) := by
      intro x hx
      obtain ⟨⟨hxA,hxH⟩,hxJ⟩ := (mem_inter.mp hx).imp_left mem_sdiff.mp
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hh := card_le_card hSub
    change (L ∩ J).card ≤ bareContacts G (J \ H) s at hh
    omega
  have hAll : 9 ≤ bareContacts G J s + m := by
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G s) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
    have hh := card_le_card hSub
    change (A ∩ J).card ≤ bareContacts G J s at hh
    omega
  have hsJ : s ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) s)
  have hHi := sum_le_sum (s := J ∩ H) (g := fun _ => 11)
    (fun x _ => (bare_degree_le_independence_number G x).trans_eq hAlpha)
  have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hHi hLo
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSum
  have hCards := card_sdiff_add_card_inter J H
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ s,hsJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hCases : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 := by omega
  rcases hCases with h9 | h10 | h11
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc h9
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc h10
    have hm : m = 1 := by omega
    have ht4 : (J ∩ H).card = 4 := by omega
    have hSub := (enlargement_chain_of_full_high_gain (H := H) hChain (by
      change (J ∩ H).card = (A ∩ H).card + 2 * m
      rw [ht4,hA2,hm])).1
    have hpJ := hSub hpA
    obtain ⟨hp3,hWJ,hTypes⟩ := rank_eleven_two_eights_grade_eleven_local_ten_rows c hH hAlpha
      hTwo hp hp11 hsH hs7 hJ hLoc h10 ht4.le hpJ (by omega) (by omega)
    let W := (H \ insert p (isolates G H)) \ H.filter (Bare G p)
    have hwW : w ∈ W := hw
    obtain ⟨hw10,hw6⟩ := hTypes w hwW
    exact rank_eleven_two_eights_grade_eleven_residual_no_ten_six c hH hAlpha hTwo hp hp11 hp3
      (fun x hx y hy hne => hJ (hWJ hx) (hWJ hy) hne) hwW hw10 hw6
  · have hm : m = 2 := by omega
    have ht6ge := rank_eleven_two_eights_retained_eleven_at_least_six_highs
      c hH hAlpha hTwo hsH hs7 hJ h11 (by omega) (by omega)
    have ht6 : (J ∩ H).card = 6 := by omega
    have hSub := (enlargement_chain_of_full_high_gain (H := H) hChain (by
      change (J ∩ H).card = (A ∩ H).card + 2 * m
      rw [ht6,hA2,hm])).1
    have hCo := (rank_eleven_two_eights_grade_eleven_coexistence c hH hAlpha hTwo hp hp11 hJ (hSub hpA)).2
    have hK := card_le_card (inter_subset_right : J ∩ isolates G H ⊆ isolates G H)
    rw [hTwo] at hK
    omega

#print axioms rank_eleven_two_eights_grade_eleven_one_spoke
end Erdos151.Order67
