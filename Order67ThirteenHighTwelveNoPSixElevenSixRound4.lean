import Order67ThirteenHighTwelveNoPLargeGradeCaps
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
noncomputable section
open Classical in
theorem rank_twelve_no_p_six_excludes_eleven_six_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hCount : (H.filter fun y => spokes G H y = 8).card = 6)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu6 : spokes G H u = 6) : False := by
  let U := H.filter fun y => spokes G H y = 8
  obtain ⟨J,m,hJ,hLocal,_,hSize,hWidth,hLow,hTot⟩ :=
    rank_twelve_bare_row_local_successor_profile (H := H) u
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hm : m ≤ 1 := by omega
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hk := card_le_card (show J ∩ U ⊆ J ∩ H from
    inter_subset_inter_left (show U ⊆ H from filter_subset _ _))
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huJ⟩)
  have hCap {floor : ℕ} (hf : floor ≤ effective G J) :
      (∑ x ∈ J, bareDegree G x) + floor + U.card + bareContacts G (J \ H) u ≤
      10 * J.card + 26 + 5 * (J ∩ H).card + (J ∩ U).card :=
    rank_twelve_no_p_non_eight_local_raw_bound ctx hH hAlpha hP hJ huH (by omega) huJ hf
  change U.card = 6 at hCount
  have hkU := card_le_card (inter_subset_right : J ∩ U ⊆ U)
  rcases (show m = 0 ∨ m = 1 by omega) with h0 | h1
  · have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal (by omega : J.card = 11)
    have h := hCap hFloor
    omega
  · have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal (by omega : J.card = 12)
    have h := hCap hFloor
    let S := J ∩ H
    let T := J ∩ U
    let E := S \ T
    have hTS : T ⊆ S := inter_subset_inter_left (show U ⊆ H from filter_subset _ _)
    have hT7 : S.card = 7 := by change (J ∩ H).card = 7; omega
    have hK6 : T.card = 6 := by change (J ∩ U).card = 6; omega
    have hE1 : E.card = 1 := by
      change (S \ T).card = 1
      rw [card_sdiff_of_subset hTS,hT7,hK6]
    have hT (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 9 := by
      obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp hx).2
      have hb := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
      omega
    have hE (x : Fin 67) (hx : x ∈ E) : bareDegree G x ≤ 12 := by
      exact (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hS1 := sum_le_sum (s := T) hT
    have hS2 := sum_le_sum (s := E) hE
    rw [sum_const,smul_eq_mul,hK6] at hS1
    rw [sum_const,smul_eq_mul,hE1] at hS2
    have hPart := sum_sdiff (f := bareDegree G) hTS
    change (∑ x ∈ E, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = ∑ x ∈ S, bareDegree G x at hPart
    have hB := ctx.raw_partition_bound J
    change (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + ∑ x ∈ S, bareDegree G x at hB
    have hCut := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hCut
    omega

#print axioms rank_twelve_no_p_six_excludes_eleven_six_round4
end
end Erdos151.Order67
