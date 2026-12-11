import Order67ThirteenHighElevenTwoGradeCaps
import Order67ThirteenHighElevenIsolatedRawDeficit

/-! A (9,7) high with two isolates has a tight six-high eleven-set successor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_two_eights_a_successor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (huH : u ∈ H) (hu9 : bareDegree G u = 9)
    (hu7 : spokes G H u = 7) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 11 ∧
      (J ∩ H).card = 6 ∧ (J ∩ isolates G H).card = 2 ∧
      sevenDeficit G H J = 4 ∧ bareContacts G (J \ H) u = 5 ∧
      ((J ∩ H).filter fun x => bareDegree G x = 10).card = 2 ∧
      H.filter (Bare G u) ⊆ J ∧ (∑ x ∈ J, bareDegree G x) = 79 := by
  let U := isolates G H
  let A := bareRow G u
  let L := A \ H
  have huU : u ∉ U := fun h => by have := (mem_filter.mp h).2; omega
  have hIso := rank_eleven_two_eights_high_isolation c hH hAlpha hTwo
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have hA2 : (A ∩ H).card = 2 := by
    have hh := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at hh
    omega
  have hL7 : L.card = 7 := by
    have hh := card_sdiff_add_card_inter A H
    change L.card + (A ∩ H).card = A.card at hh
    omega
  obtain ⟨J,m,hJ,hLoc,hChain⟩ := exists_ordinary_local_after_enlargements hA
  obtain ⟨hn,hLost,_⟩ := enlargement_chain_bounds hChain
  change J.card = A.card + m at hn
  change (A \ J).card ≤ m at hLost
  have hMax := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change (J ∩ H).card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * m at hWidth
  have hLow : 7 ≤ bareContacts G (J \ H) u + m := by
    have hLostL := (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : L ⊆ A))).trans hLost
    change (L \ J).card ≤ m at hLostL
    have hPart := card_sdiff_add_card_inter L J
    have hSub : L ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨⟨hxA,hxH⟩,hxJ⟩ := (mem_inter.mp hx).imp_left mem_sdiff.mp
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hh := card_le_card hSub
    change (L ∩ J).card ≤ bareContacts G (J \ H) u at hh
    omega
  have hAll : 9 ≤ bareContacts G J u + m := by
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
    have hh := card_le_card hSub
    change (A ∩ J).card ≤ bareContacts G J u at hh
    omega
  have huJ : u ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  obtain ⟨hGrade,hSp⟩ := rank_eleven_two_eights_grade_caps c hH hAlpha hTwo
  obtain ⟨hRawCap,hDefCap,hCounts⟩ := rank_eleven_isolated_raw_ten_discount (J := J) c hIso hGrade hSp
  let δ := sevenDeficit G H J
  let P := (J ∩ H).filter fun x => bareDegree G x = 10
  let k := (J ∩ U).card
  let B := ∑ x ∈ J, bareDegree G x
  change B + k ≤ 5 * J.card + 4 * (J ∩ H).card + P.card at hRawCap
  change 2 * P.card ≤ δ at hDefCap
  change P.card + k ≤ (J ∩ H).card at hCounts
  have hK := card_le_card (inter_subset_right : J ∩ U ⊆ U)
  rw [show U.card = 2 from hTwo] at hK
  change k ≤ 2 at hK
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change B = effective G J + _ at hRaw
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨huH,huJ⟩)
  change effective G J + bareContacts G (J \ H) u + δ + 2 * U.card ≤
    5 * J.card + 26 + 3 * k + (if u ∈ U then 2 else 0) at hMark
  rw [show U.card = 2 from hTwo,if_neg huU] at hMark
  have hCases : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 := by omega
  rcases hCases with h9 | h10 | h11
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc h9
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc h10
    by_cases h : k = 0 <;> omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc h11
    have ht6 : (J ∩ H).card = 6 := by omega
    have hk2 : k = 2 := by omega
    have hδ4 : δ = 4 := by omega
    have hp2 : P.card = 2 := by omega
    have hr5 : bareContacts G (J \ H) u = 5 := by omega
    have hB79 : B = 79 := by omega
    have hm : m = 2 := by omega
    have hOld := (enlargement_chain_of_full_high_gain (H := H) hChain (by
      change (J ∩ H).card = (A ∩ H).card + 2 * m
      rw [ht6,hA2,hm])).1
    refine ⟨J,hJ,h11,ht6,hk2,hδ4,hr5,hp2,?_,hB79⟩
    intro x hx
    obtain ⟨hxH,hux⟩ := mem_filter.mp hx
    exact hOld (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hux⟩,hxH⟩)

#print axioms rank_eleven_two_eights_a_successor
end Erdos151.Order67
