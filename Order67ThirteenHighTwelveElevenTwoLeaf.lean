import Order67ThirteenHighTwelveElevenTwoPure

/-! Existence of an (8,7) leaf at an (11,2) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)
open Classical in
/-- An (11,2) hub has a high bare neighbor of profile (8,7). -/
theorem rank_twelve_eleven_two_has_eight_seven_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2) :
    ∃ v ∈ H, Bare G u v ∧ bareDegree G v = 8 ∧ spokes G H v = 7 := by
  let B := bareRow G u
  let S := B ∩ H
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB11 : B.card = 11 := (bare_row_card u).trans hu11
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS9 : S.card = 9 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hCut
    omega
  have hSsub : S ⊆ H := inter_subset_right
  have hExists : ∃ v ∈ S, spokes G H v = 7 := by
    by_contra! hNone
    have hEach : ∀ v ∈ S, 1 ≤ 7 - spokes G H v := by
      intro v hv
      have hs := hSpokes v (hSsub hv)
      have hn := hNone v hv
      omega
    by_cases hLocal : OrdinaryLocal G B
    · have hFloor : 74 ≤ effective G B := effective_floor_at_local_eleven c.fourFree c.no14 hB hLocal hB11
      have hBudget := c.marked_budget hB (mem_sdiff.mpr ⟨huH, huB⟩)
      change effective G B + bareContacts G (B \ H) u + ManyHigh.spokeDeficit G H B +
        ManyHigh.markedShortage G H B u ≤ 5 * B.card + 2 * H.card + (B ∩ H).card at hBudget
      have hDef : ManyHigh.spokeDeficit G H B = S.card + ∑ v ∈ S, (7 - spokes G H v) := by
        unfold ManyHigh.spokeDeficit
        change (∑ v ∈ S, (8 - spokes G H v)) = _
        calc
          _ = ∑ v ∈ S, (1 + (7 - spokes G H v)) := by
            apply sum_congr rfl
            intro v hv
            have hs := hSpokes v (hSsub hv)
            omega
          _ = _ := by rw [sum_add_distrib]; simp
      have hSum := sum_le_sum hEach
      rw [sum_const, smul_eq_mul, mul_one, hS9] at hSum
      rw [hB11, hH, hS9, hDef, hS9] at hBudget
      omega
    · obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hB hLocal
      have hJ12 : J.card = 12 := by rw [hStep.size, hB11]
      have hRet : 8 ≤ (S ∩ J).card := by
        have hLost : (S \ J).card ≤ 1 :=
          (card_le_card (show S \ J ⊆ B \ J from fun _ hz => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hz).1).1, (mem_sdiff.mp hz).2⟩)).trans hStep.lost
        have hPart := card_sdiff_add_card_inter S J
        omega
      have hSub : S ∩ J ⊆ J ∩ H := by
        intro v hv
        exact mem_inter.mpr ⟨(mem_inter.mp hv).2, hSsub (mem_inter.mp hv).1⟩
      have hDelta := rank_twelve_maximum_selected_deficit_le_two c hH hAlpha hSpokes hJ hJ12
      have hEachRet : ∀ v ∈ S ∩ J, 1 ≤ 7 - spokes G H v := fun v hv => hEach v (mem_inter.mp hv).1
      have hSum := sum_le_sum hEachRet
      rw [sum_const, smul_eq_mul, mul_one] at hSum
      have hSubSum := sum_le_sum_of_subset_of_nonneg (s := S ∩ J) (t := J ∩ H)
        (f := fun v => 7 - spokes G H v) hSub (fun _ _ _ => Nat.zero_le _)
      omega
  obtain ⟨v, hvS, hv7⟩ := hExists
  have hvH := hSsub hvS
  have huv : Bare G u v := (mem_filter.mp (mem_inter.mp hvS).1).2
  have hvCap := rank_twelve_eleven_two_neighbor_grade_le_nine c hH hAlpha hSpokes huH hu11 hu2 hvH huv
  have hvNe9 : bareDegree G v ≠ 9 := fun hv9 =>
    rank_twelve_eleven_two_no_nine_seven_neighbor c hH hAlpha hSpokes huH hu11 hu2 hvH huv hv9 hv7
  have hvHigh : 1 ≤ bareContacts G H v := by
    have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hvz, huz⟩ => huv.2 ⟨z, huz, hvz⟩⟩
    exact card_pos.mpr ⟨u, mem_filter.mpr ⟨huH, hvu⟩⟩
  have hCut := (bare_row_cut (G := G) (H := H) v).1
  have hCut2 := (bare_row_cut (G := G) (H := H) v).2
  change (bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
  change (bareRow G v ∩ H).card = bareContacts G H v at hCut2
  exact ⟨v, hvH, huv, by omega, hv7⟩


#print axioms rank_twelve_eleven_two_has_eight_seven_neighbor
end Erdos151.Order67
