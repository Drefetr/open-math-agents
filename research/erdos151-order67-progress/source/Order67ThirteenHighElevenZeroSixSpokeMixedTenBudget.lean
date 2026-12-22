import Order67ThirteenHighElevenZeroSixSpokeNearFiveObstruction

/-! The fixed maximum eleven forces at least two missing contacts for a five-high ten. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)

open Classical in
theorem rank_eleven_six_spoke_no_nine_six_five_high_ten_deficit
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hNo : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≤ 5)
    (hv : v ∈ H \ J) (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hJ5 : (J ∩ H).card = 5) (hLoc : OrdinaryLocal G J)
    (hv2 : 2 ≤ bareContacts G (J ∩ H) v) :
    (∑ x ∈ J ∩ H, (6 - spokes G H x)) + bareContacts G (J \ H) v ≤ 6 := by
  let U := J ∩ H
  let A := H \ J
  let d := ∑ x ∈ U, (6 - spokes G H x)
  have hJf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hJ10
  have hCap := c.marked_budget hJ hv
  have hd := rank_eleven_six_spoke_deficit (I := J) hSp
  change spokeDeficit G H J = 2 * U.card + d at hd
  change U.card = 5 at hJ5
  change effective G J + bareContacts G (J \ H) v + spokeDeficit G H J + markedShortage G H J v ≤
    5 * J.card + 2 * H.card + U.card at hCap
  have hShort := sum_erase_add A (fun x => 2 - bareContacts G U x) hv
  have h0 : 2 - bareContacts G U v = 0 := Nat.sub_eq_zero_of_le hv2
  rw [h0,add_zero] at hShort
  have hAU : H \ U = A := by ext x; simp [U,A]
  change markedShortage G H J v = ∑ x ∈ A, (2 - bareContacts G U x) at hShort
  obtain ⟨I,hI⟩ := G.exists_isNIndepSet_indepNum
  have hI11 := hI.2.trans hAlpha
  let S := I ∩ H
  let Y := S.filter (fun x => bareDegree G x = 9)
  let E := ∑ x ∈ univ \ I, (bareContacts G I x - 2)
  have hU : G.IsIndepSet U := hJ.mono (coe_subset.mpr inter_subset_left)
  have hE := independent_high_supports_shortage_excess_bound hI.1 hU inter_subset_right
  rw [hAU,←hShort] at hE
  change 2 * S.card ≤ 2 * U.card + E + markedShortage G H J v at hE
  have hRaw := bareDegree_sum_eq_effective_add_excess hI.1
  change (∑ x ∈ I, bareDegree G x) = effective G I + E at hRaw
  have hf : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI.1
    (ordinary_local_of_maximum_independent hI.1 (hI11.trans hAlpha.symm)) hI11
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hb := c.raw_partition_bound I
  change _ ≤ 5 * (I \ H).card + ∑ x ∈ S, bareDegree G x at hb
  have hHi (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 8 + (if x ∈ Y then 1 else 0) := by
    have hg := hGrade x (mem_inter.mp hx).2
    by_cases h9 : bareDegree G x = 9
    · simp [Y,hx,h9]
    simp [Y,h9]
    omega
  have hHiSum := sum_le_sum hHi
  have he : S.filter (fun x => x ∈ Y) = Y := by ext x; simp [Y]
  rw [sum_add_distrib,←sum_filter,he,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hHiSum
  have hProfile := (rank_eleven_six_spoke_no_nine_six_maximum_profile c hH hAlpha hSp hGrade hNo hI.1 hI11).2
  change d + bareContacts G (J \ H) v ≤ 6
  rcases hProfile with ⟨h6,hY1,_⟩ | ⟨h7,hY0,_⟩
  · change S.card = 6 at h6
    change Y.card = 1 at hY1
    omega
  · change S.card = 7 at h7
    change Y.card = 0 at hY0
    omega

#print axioms rank_eleven_six_spoke_no_nine_six_five_high_ten_deficit
end Erdos151.Order67
