import Order67ThirteenHighElevenThreeRawEight

/-! Ten-sets with six retained spokes and at most four highs are not local. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_three_eights_near_ten_not_local
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hThree : (isolates G H).card = 3) (hu : u ∈ isolates G H)
    (hJ : G.IsIndepSet J) (hn : J.card = 10)
    (ht : (J ∩ H).card ≤ 4) (hr : 6 ≤ bareContacts G (J \ H) u) :
    ¬ OrdinaryLocal G J := by
  intro hLoc
  let U := isolates G H
  let S := J ∩ H
  let P := S.filter fun x => bareDegree G x = 10
  let k := (J ∩ U).card
  let δ := sevenDeficit G H J
  let B := ∑ x ∈ J, bareDegree G x
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hIso := rank_eleven_three_eights_high_isolation c hH hAlpha hThree
  have hEff : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hn
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ
    (mem_sdiff.mpr ⟨isolates_subset hu,huJ⟩)
  change effective G J + bareContacts G (J \ H) u + δ + 2 * U.card ≤
    5 * J.card + 26 + 3 * k + (if u ∈ U then 2 else 0) at hMark
  rw [show U.card = 3 from hThree,if_pos hu] at hMark
  have hRet := card_le_card (filter_subset_filter (Bare G u) (sdiff_subset : J \ H ⊆ J))
  change bareContacts G (J \ H) u ≤ bareContacts G J u at hRet
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change B = effective G J + _ at hRaw
  have hTen (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 10 := by
    have hNot := rank_eleven_three_eights_no_bare_degree_eleven c hH hAlpha hThree hx
    have hCap := (bare_degree_le_independence_number G x).trans_eq hAlpha
    omega
  obtain ⟨hBound,_,hPK⟩ := rank_eleven_isolated_raw_ten_discount (J := J) c hIso hTen
    (fun x hx h => rank_eleven_three_eights_grade_ten_spokes_le_five c hH hAlpha hThree hx h)
  change B + k ≤ 5 * J.card + 4 * S.card + P.card at hBound
  change P.card + k ≤ S.card at hPK
  have hSharp := rank_eleven_three_eights_raw_eight_deficit (I := J) c hH hAlpha hThree
  change B + P.card ≤ 5 * J.card + 3 * S.card + δ at hSharp
  change S.card ≤ 4 at ht
  have hSmall : k = 0 ∨ k = 1 := by omega
  rcases hSmall with h | h <;> omega

#print axioms rank_eleven_three_eights_near_ten_not_local
end Erdos151.Order67
