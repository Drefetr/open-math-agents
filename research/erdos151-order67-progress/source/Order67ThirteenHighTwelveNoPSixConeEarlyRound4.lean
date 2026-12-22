import Order67ThirteenHighTwelveNoPSixGradeEarlyRound4
import Order67ThirteenHighTwelveNoPLargeSpokes

/-! The nine- and ten-vertex terminals of a seven-mark cone exceed their raw capacity. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_no_p_six_cone_no_local_ten_round4
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hI10 : I.card = 10) (hW : (I ∩ H).card ≤ 3) (hR : 7 ≤ bareContacts G (I \ H) u) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let T := I ∩ U
  let E := S \ T
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hTS : T ⊆ S := inter_subset_inter_left (show U ⊆ H from filter_subset _ _)
  have hk := card_le_card hTS
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten ctx.fourFree ctx.no14 hI hLocal hI10
  have hMark := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hI huH huI hFloor
  change 63 + U.card + bareContacts G (I \ H) u + δ + _ + _ ≤ 5 * I.card + 26 +
    (if spokes G H u = 8 then 1 else 0) + 2 * T.card at hMark
  rw [if_pos hu8,hI10,show U.card = 6 from h6] at hMark
  have hδ : δ ≤ 1 + 2 * T.card := by omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huI⟩)
  have hCross := bareContacts_partition (G := G) (I := I) (H := H) u
  have hNeed : 68 ≤ ∑ x ∈ I, bareDegree G x := by omega
  have hEach (x : Fin 67) (hx : x ∈ S) : 7 - spokes G H x ≤ δ :=
    single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hx
  have hTgrade (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 9 := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp hx).2
    have h := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
    omega
  have hTsum := sum_le_sum hTgrade
  rw [sum_const,smul_eq_mul] at hTsum
  have hEcard := card_sdiff_add_card_inter S T
  rw [inter_eq_right.mpr hTS] at hEcard
  change E.card + T.card = S.card at hEcard
  have hSum := sum_sdiff (f := bareDegree G) hTS
  change (∑ x ∈ E, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = ∑ x ∈ S, bareDegree G x at hSum
  have hB := ctx.raw_partition_bound I
  change (∑ x ∈ I, bareDegree G x) ≤ 5 * (I \ H).card + ∑ x ∈ S, bareDegree G x at hB
  have hSize := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hSize
  change S.card ≤ 3 at hW
  have hB12 (x : Fin 67) (_hx : x ∈ S) : bareDegree G x ≤ 12 :=
    (bare_degree_le_independence_number G x).trans_eq hAlpha
  have hSum12 := sum_le_sum hB12
  rw [sum_const,smul_eq_mul] at hSum12
  have hS3 : S.card = 3 := by omega
  rcases (show T.card = 0 ∨ T.card = 1 ∨ 2 ≤ T.card by omega) with h0 | h1 | h2
  · have hEgrade (x : Fin 67) (hx : x ∈ E) : bareDegree G x ≤ 10 := by
      have hxS := (mem_sdiff.mp hx).1
      have h := hEach x hxS
      exact rank_twelve_no_p_six_grade_le_ten_of_spokes_ge_six_round4 ctx hH hAlpha hP h6
        (mem_inter.mp hxS).2 (by omega)
    have hE := sum_le_sum hEgrade
    rw [sum_const,smul_eq_mul] at hE
    omega
  · have hEgrade (x : Fin 67) (hx : x ∈ E) : 3 * bareDegree G x ≤ 30 + 2 * (7 - spokes G H x) := by
      have hxS := (mem_sdiff.mp hx).1
      have hxH := (mem_inter.mp hxS).2
      have hxNot8 : spokes G H x ≠ 8 := by
        intro hh
        exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_inter.mp hxS).1,mem_filter.mpr ⟨hxH,hh⟩⟩)
      have hc := ctx.spokesCap x hxH
      exact rank_twelve_no_p_six_grade_triple_bound_round4 ctx hH hAlpha hP h6 hxH (by omega)
    have hE := sum_le_sum hEgrade
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at hE
    have hDef := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
      (show E ⊆ S from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
    change _ ≤ δ at hDef
    omega
  · have hE := sum_le_sum (s := E) (g := fun _ => 12) (fun x hx => hB12 x (mem_sdiff.mp hx).1)
    rw [sum_const,smul_eq_mul] at hE
    omega

#print axioms rank_twelve_no_p_six_cone_no_local_ten_round4
end Erdos151.Order67
