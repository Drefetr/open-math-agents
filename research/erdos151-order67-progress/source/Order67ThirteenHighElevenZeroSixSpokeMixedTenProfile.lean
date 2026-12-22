import Order67ThirteenHighElevenZeroSixSpokeMixedTenBudget
import Order67ThirteenHighElevenZeroSixSpokeFiveHighTypes
import Order67ThirteenHighElevenZeroSixSpokeRetentionCost

/-! Five selected highs in a four-retained mixed terminal have only two types. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_six_spoke_no_nine_six_mixed_ten_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hNo : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≤ 5)
    (hu : u ∈ H) (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hWidth : (J ∩ H).card ≤ 5)
    (hLow : 4 ≤ bareContacts G (J \ H) u) (hRet : 6 ≤ bareContacts G J u)
    (hHi2 : (J ∩ H).card = 5 → 2 ≤ bareContacts G (J ∩ H) u) :
    (J ∩ H).card = 5 ∧ bareContacts G (J \ H) u = 4 ∧
      ∀ x ∈ J ∩ H, (bareDegree G x = 8 ∧ spokes G H x = 6) ∨
        (bareDegree G x = 9 ∧ spokes G H x = 5) := by
  let U := J ∩ H
  have huJ : u ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ
    (by omega : 0 < bareContacts G (J \ H) u)
  have hLoc := rank_eleven_six_spoke_ten_local_of_four_retained_lows c hH hAlpha hSp
    (fun x hx => (hGrade x hx).trans (Nat.le_add_right _ _)) hu hJ hJ10 hLow
  have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hJ10
  have hB := c.raw_partition_bound J
  change _ ≤ 5 * (J \ H).card + ∑ x ∈ U, bareDegree G x at hB
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + U.card = J.card at hPart
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hUpper := sum_le_sum (s := U) (g := fun _ => 9) (fun x hx => hGrade x (mem_inter.mp hx).2)
  rw [sum_const,smul_eq_mul] at hUpper
  change U.card ≤ 5 at hWidth
  have hU5 : U.card = 5 := by omega
  have hD := rank_eleven_six_spoke_no_nine_six_five_high_ten_deficit c hH hAlpha hSp hGrade hNo
    (mem_sdiff.mpr ⟨hu,huJ⟩) hJ hJ10 hU5 hLoc (hHi2 hU5)
  have hScore : 40 + 2 ≤ ∑ x ∈ U, bareDegree G x := by omega
  have hD2 : (∑ x ∈ U, (6 - spokes G H x)) ≤ 2 := by
    change (∑ x ∈ U, (6 - spokes G H x)) + bareContacts G (J \ H) u ≤ 6 at hD
    omega
  obtain ⟨hY2,_,hEq,hY5⟩ := five_high_types_of_tight_bare_sum inter_subset_right hU5
    hSp hGrade hNo hScore hD2
  let Y := U.filter (fun x => bareDegree G x = 9)
  let X := U.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 6)
  have hDY := sum_le_sum (s := Y) (f := fun _ => 1) (g := fun x => 6 - spokes G H x)
    (fun x hx => by rw [hY5 x hx])
  change Y.card = 2 at hY2
  rw [sum_const,smul_eq_mul,mul_one,hY2] at hDY
  have hSum := sum_le_sum_of_subset_of_nonneg (filter_subset (fun x => bareDegree G x = 9) U)
    (f := fun x => 6 - spokes G H x) (fun _ _ _ => Nat.zero_le _)
  change (∑ x ∈ Y, (6 - spokes G H x)) ≤ ∑ x ∈ U, (6 - spokes G H x) at hSum
  change (∑ x ∈ U, (6 - spokes G H x)) + bareContacts G (J \ H) u ≤ 6 at hD
  refine ⟨hU5,by omega,?_⟩
  intro x hx
  change x ∈ U at hx
  change U = Y ∪ X at hEq
  rcases mem_union.mp (hEq ▸ hx) with hy | hx
  · exact Or.inr ⟨(mem_filter.mp hy).2,hY5 x hy⟩
  · exact Or.inl (mem_filter.mp hx).2

#print axioms rank_eleven_six_spoke_no_nine_six_mixed_ten_profile
end Erdos151.Order67
