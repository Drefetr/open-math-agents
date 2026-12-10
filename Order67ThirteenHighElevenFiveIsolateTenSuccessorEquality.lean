import Order67ThirteenHighElevenFiveIsolateTenSuccessorProfile

/-! The exact successor profile saturates the marked budget. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open Classical

/-- In the equality successor of a (10,4) isolate terminal, every selected
non-isolated high has exactly seven low spokes. -/
theorem rank_eleven_five_eights_ten_anchor_successor_ordinary_highs_seven_spoked
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p = 4)
    (hJ : G.IsIndepSet J) (hJ11 : J.card = 11)
    (hChain : EnlargementChain (ManyHigh.bareRow G p) J 1) :
    ∀ x ∈ J ∩ H, spokes G H x = 8 ∨ spokes G H x = 7 := by
  let U := H.filter fun y => spokes G H y = 8
  let S := J ∩ H
  let Y := (H \ J).erase p
  let O := U \ J
  obtain ⟨hContact, hSelected, hLost, hNew⟩ :=
    rank_eleven_five_eights_ten_anchor_successor_exact_profile
      c hH hAlpha hMany hpH hp10 hp4 hJ hJ11 hChain
  have hpNotU : p ∉ U := by
    intro hpU
    have hp8 := (mem_filter.mp hpU).2
    omega
  have hpJ : p ∉ J := by
    intro hpJ
    have hPos : 0 < bareContacts G (J \ H) p := by omega
    have hNon : ((J \ H).filter (Bare G p)).Nonempty := by
      apply card_pos.mp
      simpa [bareContacts] using hPos
    obtain ⟨x, hx⟩ := hNon
    exact (hJ hpJ (mem_sdiff.mp (mem_filter.mp hx).1).1 (mem_filter.mp hx).2.1.ne)
      (mem_filter.mp hx).2.1
  have hLocal := ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G J :=
    effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  have hOcard : O.card = 3 := by
    have h := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at h
    rw [hMany, hSelected] at h
    simpa [O] using h
  have hOsubset : O ⊆ Y := by
    intro q hq
    have hqU := (mem_sdiff.mp hq).1
    have hqJ := (mem_sdiff.mp hq).2
    have hqH := (mem_filter.mp hqU).1
    have hqNe : q ≠ p := by
      intro heq
      subst q
      exact hpNotU hqU
    exact mem_erase.mpr ⟨hqNe, mem_sdiff.mpr ⟨hqH, hqJ⟩⟩
  have hContactZero (q : Fin 67) (hq : q ∈ O) : bareContacts G S q = 0 := by
    change (S.filter (Bare G q)).card = 0
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hqU := (mem_sdiff.mp hq).1
    have hqH := (mem_filter.mp hqU).1
    have hq8 := (mem_filter.mp hqU).2
    have hxS := (mem_filter.mp hx).1
    have hxH := (mem_inter.mp hxS).2
    exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      hqH hq8 hxH (mem_filter.mp hx).2.1).elim
  have hShort : 3 ≤ (∑ y ∈ Y,
      (2 - bareContacts G S y - (if y ∈ U then 1 else 0))) := by
    have hOterm (q : Fin 67) (hq : q ∈ O) :
        2 - bareContacts G S q - (if q ∈ U then 1 else 0) = 1 := by
      have hqU := (mem_sdiff.mp hq).1
      rw [hContactZero q hq]
      simp [hqU]
    have hSumO : (∑ q ∈ O,
        (2 - bareContacts G S q - (if q ∈ U then 1 else 0))) = O.card := by
      calc
        _ = ∑ q ∈ O, (1 : ℕ) := by
          apply sum_congr rfl
          intro q hq
          exact hOterm q hq
        _ = O.card := by simp
    have hSum := sum_le_sum_of_subset_of_nonneg hOsubset
      (f := fun y => 2 - bareContacts G S y - (if y ∈ U then 1 else 0))
      (fun _ _ _ => Nat.zero_le _)
    rw [hSumO, hOcard] at hSum
    exact hSum
  have hBudget := rank_eleven_marked_budget_with_shortages c hH hAlpha hJ hpH hpJ hFloor
  have hBudget' : 74 + U.card + bareContacts G (J \ H) p +
      (∑ x ∈ S, (7 - spokes G H x)) + bareRemainingExcess G H J p +
      (∑ y ∈ Y, (2 - bareContacts G S y - (if y ∈ U then 1 else 0))) ≤
      5 * J.card + 26 + (if spokes G H p = 8 then 1 else 0) + 2 * (J ∩ U).card := by
    simpa [U, S, Y] using hBudget
  have hDelta : (∑ x ∈ S, (7 - spokes G H x)) = 0 := by
    rw [hMany, hContact, hSelected, hJ11] at hBudget'
    simp only [if_neg (by omega : spokes G H p ≠ 8)] at hBudget'
    have hRem : 0 ≤ bareRemainingExcess G H J p := Nat.zero_le _
    omega
  intro x hx
  by_cases hxU : x ∈ U
  · exact Or.inl (mem_filter.mp hxU).2
  · right
    have hDeltaX : 7 - spokes G H x = 0 := by
      have hNonneg (y : Fin 67) (hy : y ∈ S) : 0 ≤ 7 - spokes G H y := Nat.zero_le _
      exact (sum_eq_zero_iff_of_nonneg (fun y hy => hNonneg y hy)).mp hDelta x hx
    have hxHighSpoke : spokes G H x ≤ 8 := c.spokesCap x (mem_inter.mp hx).2
    have hxNotEight : spokes G H x ≠ 8 := by
      intro hx8
      exact hxU (mem_filter.mpr ⟨(mem_inter.mp hx).2, hx8⟩)
    have hxLeSeven : spokes G H x ≤ 7 := by omega
    omega

#print axioms rank_eleven_five_eights_ten_anchor_successor_ordinary_highs_seven_spoked

end Erdos151.Order67
