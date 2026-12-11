import Order67ThirteenHighTwelveNoPSixConeEarlyRound4

/-! An eleven-terminal leaves too little capacity for the seventh marked spoke. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_p_six_cone_eleven_shape_round4
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hI11 : I.card = 11) (hW : (I ∩ H).card ≤ 5) (hR : 6 ≤ bareContacts G (I \ H) u) :
    let U := H.filter fun y => spokes G H y = 8
    ((I ∩ U).card = 2 ∨ (I ∩ U).card = 3) ∧
    (∑ x ∈ I, bareDegree G x) = 78 ∧ bareContacts G I u = 6 := by
  intro U
  let S := I ∩ H
  let T := I ∩ U
  let E := S \ T
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hTS : T ⊆ S := inter_subset_inter_left (show U ⊆ H from filter_subset _ _)
  have hk := card_le_card hTS
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hI hLocal hI11
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huI⟩)
  have hCross := bareContacts_partition (G := G) (I := I) (H := H) u
  have hNeed : 78 ≤ ∑ x ∈ I, bareDegree G x := by omega
  have hCap := rank_twelve_no_p_large_eight_spoke_local_raw_bound ctx hH hAlpha hP hI huH hu8 huI hFloor
  change (∑ x ∈ I, bareDegree G x) + 74 + U.card + bareContacts G (I \ H) u ≤
    10 * I.card + 27 + 5 * S.card + T.card at hCap
  rw [show U.card = 6 from h6,hI11] at hCap
  change S.card ≤ 5 at hW
  have hS5 : S.card = 5 := by omega
  have hT2 : 2 ≤ T.card := by omega
  have hMark := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hI huH huI hFloor
  change 74 + U.card + bareContacts G (I \ H) u + δ + _ + _ ≤ 5 * I.card + 26 +
    (if spokes G H u = 8 then 1 else 0) + 2 * T.card at hMark
  rw [if_pos hu8,hI11,show U.card = 6 from h6] at hMark
  have hD : δ + 4 ≤ 2 * T.card := by omega
  have hTgrade (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 9 := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp hx).2
    have h := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
    omega
  have hTsum := sum_le_sum hTgrade
  rw [sum_const,smul_eq_mul] at hTsum
  have hEcard := card_sdiff_add_card_inter S T
  rw [inter_eq_right.mpr hTS,hS5] at hEcard
  change E.card + T.card = 5 at hEcard
  have hSum := sum_sdiff (f := bareDegree G) hTS
  change (∑ x ∈ E, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = ∑ x ∈ S, bareDegree G x at hSum
  have hB := ctx.raw_partition_bound I
  change (∑ x ∈ I, bareDegree G x) ≤ 5 * (I \ H).card + ∑ x ∈ S, bareDegree G x at hB
  have hSize := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hSize
  rcases (show T.card = 2 ∨ T.card = 3 ∨ T.card = 4 ∨ T.card = 5 by omega) with h2 | h3 | h4 | h5
  · have hEgrade (x : Fin 67) (hx : x ∈ E) : bareDegree G x ≤ 10 := by
      have hxS := (mem_sdiff.mp hx).1
      have h := single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hxS
      change _ ≤ δ at h
      exact rank_twelve_no_p_six_grade_le_ten_of_spokes_ge_six_round4 ctx hH hAlpha hP h6 (mem_inter.mp hxS).2 (by omega)
    have h := sum_le_sum hEgrade
    rw [sum_const,smul_eq_mul] at h
    have hRawEq : (∑ x ∈ I, bareDegree G x) = 78 := by omega
    have hContact : bareContacts G I u = 6 := by omega
    exact ⟨Or.inl h2,hRawEq,hContact⟩
  · have hEgrade (x : Fin 67) (hx : x ∈ E) : 3 * bareDegree G x ≤ 30 + 2 * (7 - spokes G H x) := by
      have hxS := (mem_sdiff.mp hx).1
      have hxH := (mem_inter.mp hxS).2
      have hxNot8 : spokes G H x ≠ 8 := by
        intro hh
        exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_inter.mp hxS).1,mem_filter.mpr ⟨hxH,hh⟩⟩)
      have hc := ctx.spokesCap x hxH
      exact rank_twelve_no_p_six_grade_triple_bound_round4 ctx hH hAlpha hP h6 hxH (by omega)
    have hh := sum_le_sum hEgrade
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at hh
    have hDef := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
      (show E ⊆ S from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
    change _ ≤ δ at hDef
    have hRawEq : (∑ x ∈ I, bareDegree G x) = 78 := by omega
    have hContact : bareContacts G I u = 6 := by omega
    exact ⟨Or.inr h3,hRawEq,hContact⟩
  · exfalso
    have hE12 (x : Fin 67) (_hx : x ∈ E) : bareDegree G x ≤ 12 :=
      (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hUb := sum_le_sum hE12
    rw [sum_const,smul_eq_mul] at hUb
    obtain ⟨p,hp,hp12⟩ : ∃ p ∈ E, bareDegree G p = 12 := by
      by_contra! hn
      have h11 (p : Fin 67) (hp : p ∈ E) : bareDegree G p ≤ 11 := by have h := hE12 p hp; have h' := hn p hp; omega
      have h := sum_le_sum h11
      rw [sum_const,smul_eq_mul] at h
      omega
    obtain ⟨hpI,hpH⟩ := mem_inter.mp (mem_sdiff.mp hp).1
    have hp4 := rank_twelve_no_p_degree_twelve_spokes_le_four ctx hH hAlpha hP hpH hp12
    have hRow : H.filter (Bare G p) = H \ I := by
      have hSub : H.filter (Bare G p) ⊆ H \ I := by
        intro x hx
        obtain ⟨hxH,hpx⟩ := mem_filter.mp hx
        exact mem_sdiff.mpr ⟨hxH,fun h => hI hpI h hpx.1.ne hpx.1⟩
      apply eq_of_subset_of_card_le hSub
      have hSize' := card_sdiff_add_card_inter H I
      rw [inter_comm] at hSize'
      change (H \ I).card + S.card = H.card at hSize'
      obtain ⟨hCut,hRow⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
      rw [hRow,hp12] at hCut
      change (H \ I).card ≤ bareContacts G H p
      omega
    have huRow : u ∈ H.filter (Bare G p) := hRow.symm ▸ mem_sdiff.mpr ⟨huH,huI⟩
    have hpu := (mem_filter.mp huRow).2
    have hHit : 0 < bareContacts G S u := card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_inter.mpr ⟨hpI,hpH⟩,flipBare hpu⟩⟩
    change bareContacts G (I \ H) u + bareContacts G S u = bareContacts G I u at hCross
    omega
  · exfalso
    have hE0 : E = ∅ := card_eq_zero.mp (by omega)
    rw [hE0,sum_empty,zero_add] at hSum
    omega

#print axioms rank_twelve_no_p_six_cone_eleven_shape_round4
end Erdos151.Order67
