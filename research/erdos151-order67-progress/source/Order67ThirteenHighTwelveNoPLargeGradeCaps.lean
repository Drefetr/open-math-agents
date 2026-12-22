import Order67ThirteenHighTwelveBareRowSuccessor

/-! With many eight-spoke highs, exterior grade-eleven and grade-ten types are restricted. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_no_p_non_eight_local_raw_bound
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67} {floor : ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hI : G.IsIndepSet I)
    (huH : u ∈ H) (hu8 : spokes G H u ≠ 8) (huI : u ∉ I) (hFloor : floor ≤ effective G I) :
    let U := H.filter fun y => spokes G H y = 8
    (∑ x ∈ I, bareDegree G x) + floor + U.card + bareContacts G (I \ H) u ≤
      10 * I.card + 26 + 5 * (I ∩ H).card + (I ∩ U).card := by
  intro U
  have hMark := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hI huH huI hFloor
  change floor + U.card + bareContacts G (I \ H) u + (∑ x ∈ I ∩ H, (7-spokes G H x)) + _ + _ ≤
    5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (I ∩ U).card at hMark
  rw [if_neg hu8] at hMark
  have hD := spoke_deficit_eight_count (I := I) ctx.spokesCap
  change spokeDeficit G H I + (I ∩ U).card = (I ∩ H).card + ∑ x ∈ I ∩ H, (7-spokes G H x) at hD
  have hB := rank_twelve_no_eight_ten_raw_cap (I := I) ctx hH hAlpha hP
  omega

open Classical in
theorem rank_twelve_no_p_all_selected_eight_raw_bound
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (I ∩ H.filter (fun y => spokes G H y = 8)).card = (I ∩ H).card) :
    (∑ x ∈ I, bareDegree G x) ≤ 5 * I.card + 4 * (I ∩ H).card := by
  let U := H.filter (fun y => spokes G H y = 8)
  have hEq : I ∩ U = I ∩ H := eq_of_subset_of_card_le
    (inter_subset_inter_left (show U ⊆ H from filter_subset _ _)) hCount.ge
  have hCap (x : Fin 67) (hx : x ∈ I ∩ H) : bareDegree G x ≤ 9 := by
    have hc := (mem_filter.mp (mem_inter.mp (hEq.symm ▸ hx)).2).2
    have h := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP (mem_inter.mp hx).2
    omega
  have hB := independent_bare_sum_high_low_cap ctx.lowGrade (I := I) (r := 9) hCap
  have hSize := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem rank_twelve_no_p_large_excludes_eleven_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hCount : 7 ≤ (H.filter fun y => spokes G H y = 8).card)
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
  change 7 ≤ U.card at hCount
  rcases (show m = 0 ∨ m = 1 by omega) with h0 | h1
  · have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal (by omega : J.card = 11)
    have h := hCap hFloor
    omega
  · have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal (by omega : J.card = 12)
    have h := hCap hFloor
    have hT : (J ∩ H).card = 7 := by omega
    have hk7 : (J ∩ U).card = 7 := by omega
    have hAll : (J ∩ U).card = (J ∩ H).card := hk7.trans hT.symm
    have hB := rank_twelve_no_p_all_selected_eight_raw_bound ctx hH hAlpha hP hAll
    omega

#print axioms rank_twelve_no_p_large_excludes_eleven_six

open Classical in
theorem rank_twelve_no_p_large_excludes_ten_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hCount : 8 ≤ (H.filter fun y => spokes G H y = 8).card)
    (huH : u ∈ H) (hu10 : bareDegree G u = 10) (hu7 : spokes G H u = 7) : False := by
  let U := H.filter fun y => spokes G H y = 8
  obtain ⟨J,m,hJ,hLocal,_,hSize,hWidth,hLow,hTot⟩ :=
    rank_twelve_bare_row_local_successor_profile (H := H) u
  let S := J ∩ H
  let T := J ∩ U
  let E := S \ T
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hTS : T ⊆ S := inter_subset_inter_left (show U ⊆ H from filter_subset _ _)
  have hk := card_le_card hTS
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hm : m ≤ 2 := by omega
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huJ⟩)
  have hCap {floor : ℕ} (hf : floor ≤ effective G J) :
      (∑ x ∈ J, bareDegree G x) + floor + U.card + bareContacts G (J \ H) u ≤
      10 * J.card + 26 + 5 * S.card + T.card :=
    rank_twelve_no_p_non_eight_local_raw_bound ctx hH hAlpha hP hJ huH (by omega) huJ hf
  change 8 ≤ U.card at hCount
  change S.card ≤ bareDegree G u - spokes G H u + 2 * m at hWidth
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with h0 | h1 | h2
  · have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLocal (by omega : J.card = 10)
    have h := hCap hFloor
    omega
  · have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal (by omega : J.card = 11)
    have h := hCap hFloor
    omega
  · have hJ12 : J.card = 12 := by omega
    have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal hJ12
    have h := hCap hFloor
    have hT7 : S.card = 7 := by omega
    have hk67 : T.card = 6 ∨ T.card = 7 := by omega
    rcases hk67 with hK6 | hK7
    · have hMark := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hJ huH huJ hFloor
      change 84 + U.card + bareContacts G (J \ H) u + δ + _ + _ ≤
        5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * T.card at hMark
      rw [if_neg (show spokes G H u ≠ 8 by omega),hJ12,hK6] at hMark
      have hδ : δ ≤ 1 := by omega
      have hT (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 9 := by
        obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp hx).2
        have hb := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
        omega
      have hE (x : Fin 67) (hx : x ∈ E) : bareDegree G x ≤ 10 := by
        obtain ⟨hxS,hxT⟩ := mem_sdiff.mp hx
        have hxH := (mem_inter.mp hxS).2
        have hx8 := ctx.spokesCap x hxH
        have hxNot8 : spokes G H x ≠ 8 :=
          fun hs => hxT (mem_inter.mpr ⟨(mem_inter.mp hxS).1,mem_filter.mpr ⟨hxH,hs⟩⟩)
        have hDX := single_le_sum (s := S) (f := fun y => 7 - spokes G H y) (fun _ _ => Nat.zero_le _) hxS
        change 7 - spokes G H x ≤ δ at hDX
        have hb := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
        by_contra hB
        have h11 : bareDegree G x = 11 := by omega
        rcases (show spokes G H x = 6 ∨ spokes G H x = 7 by omega) with h6 | h7
        · exact rank_twelve_no_p_large_excludes_eleven_six ctx hH hAlpha hP (by change 7 ≤ U.card; omega) hxH h11 h6
        · exact rank_twelve_seven_eleven_impossible ctx hH hAlpha hxH h11 h7
      have hE1 : E.card = 1 := by
        change (S \ T).card = 1
        rw [card_sdiff_of_subset hTS,hT7,hK6]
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
    · have hAll : (J ∩ U).card = (J ∩ H).card := hK7.trans hT7.symm
      have hB := rank_twelve_no_p_all_selected_eight_raw_bound ctx hH hAlpha hP hAll
      change (∑ x ∈ J, bareDegree G x) ≤ 5 * J.card + 4 * S.card at hB
      omega

#print axioms rank_twelve_no_p_large_excludes_ten_seven
end Erdos151.Order67
