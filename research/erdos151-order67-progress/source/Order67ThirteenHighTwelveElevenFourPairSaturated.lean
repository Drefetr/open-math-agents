import Order67ThirteenHighTwelveElevenFourPairCommonFive

/-! Two (11,4) hubs force tight rows and exactly five common highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
theorem rank_twelve_eleven_four_pair_row_saturated
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hvH : v ∈ H) (hvu : v ≠ u) (hv11 : bareDegree G v = 11) (hv4 : spokes G H v = 4) :
    let U := bareRow G u ∩ H
    let V := bareRow G v ∩ H
    (U ∩ V).card = 5 ∧ (∑ x ∈ U, (7 - spokes G H x)) = 3 ∧
      ∀ x ∈ U, (bareDegree G x = 9 ∧ spokes G H x = 7) ∨
        (bareDegree G x = 10 ∧ spokes G H x = 6) := by
  let B := bareRow G u
  let U := B ∩ H
  let V := bareRow G v ∩ H
  let C := U ∩ V
  have hCommon : 5 ≤ C.card := rank_twelve_eleven_four_pair_common_at_least_five
    c hH hAlpha hSpokes huH hu11 hu4 hvH hvu hv11 hv4
  have huv := (rank_twelve_eleven_four_pair_hub_geometry c hH hAlpha hSpokes
    huH hu11 hu4 hvH hvu hv11 hv4).1
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB11 : B.card = 11 := (bare_row_card u).trans hu11
  have hU7 : U.card = 7 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change U.card + spokes G H u = bareDegree G u at hc
    omega
  have hBudget := rank_twelve_eleven_four_local_row_budget c hH hAlpha hSpokes huH hu11 hu4
  have hDelta := hBudget.1
  change (∑ x ∈ U, (7 - spokes G H x)) ≤ 3 at hDelta
  have hEach : ∀ x ∈ U, bareDegree G x ≤ 9 + (7 - spokes G H x) := by
    intro x hx
    exact rank_twelve_no_eight_grade_deficit_bound c hH hAlpha hSpokes (mem_inter.mp hx).2
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, hU7] at hHigh
  have hCards := card_sdiff_add_card_inter B H
  change (B \ H).card + U.card = B.card at hCards
  have hLow := sum_le_sum (s := B \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ B \ H, bareDegree G x) + (∑ x ∈ U, bareDegree G x) = _ at hPart
  have huB : u ∉ B := fun hx => (mem_filter.mp hx).2.1.ne rfl
  have hvB : v ∉ B := fun hx => huv (mem_filter.mp hx).2
  have hAll : bareContacts G B u = 11 := by
    change (B.filter (Bare G u)).card = 11
    have he : B.filter (Bare G u) = B := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hB11]
  have hVcontact : C.card ≤ bareContacts G B v := by
    have hh : C ⊆ B.filter (Bare G v) := by
      intro x hx
      have hxU := (mem_inter.mp hx).1
      have hxV := (mem_inter.mp hx).2
      exact mem_filter.mpr ⟨ (mem_inter.mp hxU).1, (mem_filter.mp (mem_inter.mp hxV).1).2 ⟩
    exact card_le_card hh
  have hEx := sum_le_sum_of_subset_of_nonneg (s := ({u,v} : Finset (Fin 67))) (t := univ \ B)
    (f := fun x => bareContacts G B x - 2)
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_sdiff.mpr ⟨ mem_univ _, by assumption ⟩) (by intros; omega)
  simp [hvu.symm] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ x ∈ B, bareDegree G x) = effective G B + _ at hRaw
  have hLocal := rank_twelve_eleven_four_bare_row_local c hH hAlpha hSpokes huH hu11 (by omega)
  have hFloor : 74 ≤ effective G B := effective_floor_at_local_eleven c.fourFree c.no14 hB hLocal hB11
  have hCeq : C.card = 5 := by omega
  have hDeltaEq : (∑ x ∈ U, (7 - spokes G H x)) = 3 := by omega
  have hSumEq : (∑ x ∈ U, bareDegree G x) = ∑ x ∈ U, (9 + (7 - spokes G H x)) := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, hU7]
    omega
  have hPoint := (sum_eq_sum_iff_of_le hEach).mp hSumEq
  have hTypes : ∀ x ∈ U, (bareDegree G x = 9 ∧ spokes G H x = 7) ∨
      (bareDegree G x = 10 ∧ spokes G H x = 6) := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hux := (mem_filter.mp (mem_inter.mp hx).1).2
    have hCap := rank_twelve_eleven_four_neighbor_grade_le_ten c hH hAlpha hSpokes huH hu11 hu4 hxH hux
    have hs := hSpokes x hxH
    have hp := hPoint x hx
    omega
  change C.card = 5 ∧ (∑ x ∈ U, (7 - spokes G H x)) = 3 ∧ _
  exact ⟨ hCeq, hDeltaEq, hTypes ⟩

#print axioms rank_twelve_eleven_four_pair_row_saturated
end Erdos151.Order67
