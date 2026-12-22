import Order67ThirteenHighTwelveNoPLargeSpokes

/-! The first three possible terminals of a large eight-spoke cone are impossible. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_no_p_large_cone_no_small_terminal
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hLarge : 8 ≤ (H.filter fun y => spokes G H y = 8).card)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hOrder : I.card = 9 ∧ (I ∩ H).card ≤ 1 ∧ 8 ≤ bareContacts G (I \ H) u ∨
      I.card = 10 ∧ (I ∩ H).card ≤ 3 ∧ 7 ≤ bareContacts G (I \ H) u ∨
      I.card = 11 ∧ (I ∩ H).card ≤ 5 ∧ 6 ≤ bareContacts G (I \ H) u) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let T := I ∩ U
  let E := S \ T
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hUH : U ⊆ H := filter_subset _ _
  have hTS : T ⊆ S := inter_subset_inter_left hUH
  have hk := card_le_card hTS
  have huI := omitted_of_positive_low_contacts hI (by rcases hOrder with h | h | h <;> omega :
    0 < bareContacts G (I \ H) u)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huI⟩)
  have hCross := bareContacts_partition (G := G) (I := I) (H := H) u
  have hCap {floor : ℕ} (hFloor : floor ≤ effective G I) :
      (∑ x ∈ I, bareDegree G x) + floor + U.card + bareContacts G (I \ H) u ≤
        10 * I.card + 27 + 5 * S.card + T.card :=
    rank_twelve_no_p_large_eight_spoke_local_raw_bound ctx hH hAlpha hP hI huH hu8 huI hFloor
  change 8 ≤ U.card at hLarge
  rcases hOrder with ⟨h9,hS,hR⟩ | ⟨h10,hS,hR⟩ | ⟨h11,hS,hR⟩
  · have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine ctx.fourFree ctx.no14 hI hLocal h9
    have h := hCap hFloor
    change S.card ≤ 1 at hS
    omega
  · have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten ctx.fourFree ctx.no14 hI hLocal h10
    have h := hCap hFloor
    change S.card ≤ 3 at hS
    omega
  · have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hI hLocal h11
    have h := hCap hFloor
    change S.card ≤ 5 at hS
    have hS5 : S.card = 5 := by omega
    have hT4 : 4 ≤ T.card := by omega
    have hMark := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hI huH huI hFloor
    change 74 + U.card + bareContacts G (I \ H) u + δ + _ + _ ≤
      5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * T.card at hMark
    rw [if_pos hu8,h11] at hMark
    have hGrade (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 9 := by
      obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp hx).2
      have h := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
      omega
    have hBare (x : Fin 67) (hx : x ∈ E) : bareDegree G x ≤ 11 := by
      have hEpos : 0 < E.card := card_pos.mpr ⟨x,hx⟩
      have hCut := card_sdiff_add_card_inter S T
      rw [inter_eq_right.mpr hTS,hS5] at hCut
      change E.card + T.card = 5 at hCut
      have hδ : δ ≤ 2 := by omega
      have hxS := (mem_sdiff.mp hx).1
      have hxH := (mem_inter.mp hxS).2
      have hBound := (bare_degree_le_independence_number G x).trans hAlpha.le
      by_contra h
      have h12 : bareDegree G x = 12 := by omega
      have hC4 := rank_twelve_no_p_degree_twelve_spokes_le_four ctx hH hAlpha hP hxH h12
      have hDX := single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hxS
      change 7 - spokes G H x ≤ δ at hDX
      omega
    have hTsum := sum_le_sum (s := T) hGrade
    have hEsum := sum_le_sum (s := E) hBare
    rw [sum_const,smul_eq_mul] at hTsum hEsum
    have hEcard := card_sdiff_add_card_inter S T
    rw [inter_eq_right.mpr hTS,hS5] at hEcard
    change E.card + T.card = 5 at hEcard
    have hPartition := sum_sdiff (f := bareDegree G) hTS
    change (∑ x ∈ E, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = ∑ x ∈ S, bareDegree G x at hPartition
    have hB := ctx.raw_partition_bound I
    change (∑ x ∈ I, bareDegree G x) ≤ 5 * (I \ H).card + ∑ x ∈ S, bareDegree G x at hB
    have hSize := card_sdiff_add_card_inter I H
    change (I \ H).card + S.card = I.card at hSize
    omega

#print axioms rank_twelve_no_p_large_cone_no_small_terminal
end Erdos151.Order67
