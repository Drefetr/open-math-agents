import Order67PEmptyFiveMixedNoA
import Order67PEmptyFiveMixedSelectedProfile

/-! The exceptional count is at most one in the mixed five-hub case. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bareRow bare_row_cut)
open Classical

theorem noP_five_mixed_exceptional_count_le_one
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5)
    (hMixed : ∃ u ∈ H.filter (fun y => spokes G H y = 8),
      ∃ p ∈ H \ (H.filter (fun y => spokes G H y = 8)), Bare G u p) :
    ((H.filter fun y => spokes G H y = 8).filter
      fun y => bareDegree G y = 8).card ≤ 1 := by
  by_contra! hTwo
  obtain ⟨u, huU, p, hpX, hEdge⟩ := hMixed
  have huH := (mem_filter.mp huU).1
  have hu8 := (mem_filter.mp huU).2
  have hpH := (mem_sdiff.mp hpX).1
  have hpNot8 : spokes G H p ≠ 8 := by
    intro hp8
    exact (mem_sdiff.mp hpX).2 (mem_filter.mpr ⟨hpH, hp8⟩)
  obtain ⟨J, hJ, hLocal, hpJ, huNotJ, hJ12, hWidth, hRet, hK4,
      hBudget, hProfile⟩ :=
    noP_five_mixed_terminal_selected_X_sum hG hNo14 hH hLow hSpokes hAlpha hP hCount
      huH hu8 hpH hpNot8 hEdge
  let U := H.filter fun y => spokes G H y = 8
  let K := J ∩ U
  let E0 := U.filter fun y => bareDegree G y = 8
  let E := K.filter fun y => bareContacts G H y = 0
  let Y := (J ∩ H) \ K
  have hUcard : U.card = 5 := by simpa [U] using hCount
  have hKcard : K.card = 4 := by simpa [K, U] using hK4
  have hUmiss : (U \ J).card = 1 := by
    have hPart := card_sdiff_add_card_inter U J
    have hInter : U ∩ J = K := by
      ext x
      simp [K, and_comm]
    rw [hInter, hUcard, hKcard] at hPart
    omega
  obtain ⟨q, hqEq⟩ := card_eq_one.mp hUmiss
  have hqMiss : q ∈ U \ J := by rw [hqEq]; simp
  have hqU := (mem_sdiff.mp hqMiss).1
  have hqNotJ := (mem_sdiff.mp hqMiss).2
  have huMiss : u ∈ U \ J := mem_sdiff.mpr ⟨huU, huNotJ⟩
  have hqu : q = u := by
    have huSingleton : u ∈ ({q} : Finset (Fin 67)) := by rw [← hqEq]; exact huMiss
    exact (Finset.mem_singleton.mp huSingleton).symm
  have hBareContactU : 0 < bareContacts G H u := by
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hpH, hEdge⟩⟩
  have huGrade : 9 ≤ bareDegree G u := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    have hCut2 := (bare_row_cut (G := G) (H := H) u).2
    change (bareRow G u ∩ H).card + spokes G H u = bareDegree G u at hCut
    change (bareRow G u ∩ H).card = bareContacts G H u at hCut2
    rw [hCut2] at hCut
    omega
  have hqGrade9 : bareDegree G q ≠ 8 := by rw [hqu]; omega
  -- All globally exceptional U are selected: the unique omitted U is the
  -- active leaf u, whose bare grade is at least nine.
  have hE0Subset : E0 ⊆ J := by
    intro x hx
    by_contra hxJ
    have hxMiss : x ∈ U \ J := mem_sdiff.mpr ⟨(mem_filter.mp hx).1, hxJ⟩
    have hxSingleton : x ∈ ({q} : Finset (Fin 67)) := by rw [← hqEq]; exact hxMiss
    have hxEq := Finset.mem_singleton.mp hxSingleton
    subst x
    exact hqGrade9 (mem_filter.mp hx).2
  have hSelectedE : E.card = E0.card := by
    have hEq : E = E0 := by
      ext x
      simp only [E, E0, K, mem_filter, mem_inter]
      constructor
      · rintro ⟨⟨hxJ, hxU⟩, hzero⟩
        refine ⟨hxU, ?_⟩
        have hCut := (bare_row_cut (G := G) (H := H) x).1
        have hCut2 := (bare_row_cut (G := G) (H := H) x).2
        change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
        change (bareRow G x ∩ H).card = bareContacts G H x at hCut2
        have hxU8 := (mem_filter.mp hxU).2
        rw [hCut2, hzero, hxU8] at hCut
        omega
      · rintro ⟨hxU, hx8⟩
        refine ⟨⟨hE0Subset (mem_filter.mpr ⟨hxU, hx8⟩), hxU⟩, ?_⟩
        · have hCut := (bare_row_cut (G := G) (H := H) x).1
          have hCut2 := (bare_row_cut (G := G) (H := H) x).2
          change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
          change (bareRow G x ∩ H).card = bareContacts G H x at hCut2
          rw [hCut2, hx8, (mem_filter.mp hxU).2] at hCut
          omega
    simpa [E, E0] using congrArg Finset.card hEq
  have hEsel2 : E.card ≥ 2 := by
    have hGlob : 1 < E0.card := by simpa [E0, U] using hTwo
    rw [hSelectedE]
    omega
  have hLowerY : 27 + E.card ≤ ∑ x ∈ Y, bareDegree G x := by
    simpa [U, K, E, Y] using hProfile.1
  have hYcard : Y.card = 3 := by
    have hPart := card_sdiff_add_card_inter (J ∩ H) K
    have hSub : K ⊆ J ∩ H := by
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_filter.mp (mem_inter.mp hx).2).1⟩
    rw [inter_eq_right.mpr hSub, hWidth, hKcard] at hPart
    dsimp [Y]
    omega
  have hGrade (x : Fin 67) (hx : x ∈ Y) : bareDegree G x ≤ 10 := by
    have hxH := (mem_inter.mp (mem_sdiff.mp hx).1).2
    exact noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
  have hDegreeTen : ((Y.filter fun x => bareDegree G x = 10).card) ≥ 2 := by
    by_contra! hAtMost
    let A := Y.filter fun x => bareDegree G x = 10
    have hComp := card_sdiff_add_card_inter Y A
    have hASub : A ⊆ Y := filter_subset _ _
    have hInt : Y ∩ A = A := inter_eq_right.mpr hASub
    rw [hInt] at hComp
    have hCompSum : (∑ x ∈ Y \ A, bareDegree G x) ≤ 9 * (Y \ A).card := by
      have hh := sum_le_sum (s := Y \ A) (fun x hx => by
        have hxY := (mem_sdiff.mp hx).1
        have hxA : x ∉ A := (mem_sdiff.mp hx).2
        have hx9 : bareDegree G x ≤ 9 := by
          by_contra! h
          have hBound := hGrade x hxY
          have : x ∈ A := mem_filter.mpr ⟨hxY, by omega⟩
          exact hxA this
        exact hx9)
      rw [sum_const, smul_eq_mul] at hh
      calc
        _ ≤ (Y \ A).card * 9 := hh
        _ = 9 * (Y \ A).card := Nat.mul_comm _ _
    have hASum : (∑ x ∈ A, bareDegree G x) = 10 * A.card := by
      calc
        (∑ x ∈ A, bareDegree G x) = ∑ x ∈ A, (10 : ℕ) :=
          sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
        _ = 10 * A.card := by simp [Nat.mul_comm]
    have hSplit := sum_sdiff (f := bareDegree G) hASub
    have hsum := hSplit
    have hUpp : (∑ x ∈ Y, bareDegree G x) ≤ 27 + A.card := by
      rw [hASum] at hsum
      have hCardPart : (Y \ A).card + A.card = 3 := by simpa [hYcard] using hComp
      omega
    have hAtMostE : A.card ≤ 1 := by simpa [A] using hAtMost
    have hNeed : 27 + E.card ≤ 27 + A.card := hLowerY.trans hUpp
    omega
  have hDelta : (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 1 := by
    have h := hBudget
    omega
  have hFewLowSpokes :
      ((Y.filter fun x => spokes G H x < 7).card) ≤ 1 := by
    let C := Y.filter fun x => spokes G H x < 7
    have hCsub : C ⊆ J ∩ H := by
      intro x hx
      exact (mem_sdiff.mp (mem_filter.mp hx).1).1
    have hCcard : C.card ≤ ∑ x ∈ J ∩ H, (7 - spokes G H x) := by
      calc
        C.card = ∑ x ∈ C, (1 : ℕ) := by simp
        _ ≤ ∑ x ∈ C, (7 - spokes G H x) :=
          sum_le_sum (fun x hx => by have := (mem_filter.mp hx).2; omega)
        _ ≤ ∑ x ∈ J ∩ H, (7 - spokes G H x) :=
          sum_le_sum_of_subset_of_nonneg hCsub (fun _ _ _ => Nat.zero_le _)
    have hC := hCcard.trans hDelta
    simpa [C] using hC
  have hSpokeSeven :
      ((Y.filter fun x => spokes G H x = 7).card) ≥ 2 := by
    let B := Y.filter fun x => spokes G H x = 7
    let C := Y.filter fun x => spokes G H x < 7
    have hBc : B ∪ C = Y := by
      ext x
      by_cases hx : x ∈ Y
      · have hxH := (mem_inter.mp (mem_sdiff.mp hx).1).2
        have hLe8 := hSpokes x hxH
        have hNe8 : spokes G H x ≠ 8 := by
          intro he
          exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1,
            mem_filter.mpr ⟨hxH, he⟩⟩)
        simp [B, C, hx]
        omega
      · simp [B, C, hx]
    have hDisj : Disjoint B C := by
      rw [Finset.disjoint_left]
      intro x hxB hxC
      exact (mem_filter.mp hxC).2.ne ((mem_filter.mp hxB).2)
    have hCard := card_union_of_disjoint hDisj
    rw [hBc, hYcard] at hCard
    have hC : C.card ≤ 1 := by simpa [C] using hFewLowSpokes
    change 3 = B.card + C.card at hCard
    change B.card ≥ 2
    omega
  let A := Y.filter fun x => bareDegree G x = 10
  let B := Y.filter fun x => spokes G H x = 7
  have hIntersection : (A ∩ B).Nonempty := by
    by_contra hEmpty
    have hDisj : Disjoint A B := disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp hEmpty)
    have hCard := card_union_add_card_inter A B
    have hUnion : A ∪ B ⊆ Y := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact (mem_filter.mp hx).1
      · exact (mem_filter.mp hx).1
    have hLe := card_le_card hUnion
    have hInterEmpty := disjoint_iff_inter_eq_empty.mp hDisj
    simp [hInterEmpty] at hCard
    rw [hYcard] at hLe
    have hAc : A.card ≥ 2 := by change A.card ≥ 2; exact hDegreeTen
    have hBc : B.card ≥ 2 := by change B.card ≥ 2; exact hSpokeSeven
    omega
  obtain ⟨a, haAB⟩ := hIntersection
  have haY := (mem_filter.mp (mem_inter.mp haAB).1).1
  have haInH := (mem_inter.mp (mem_sdiff.mp haY).1).2
  have ha10 := (mem_filter.mp (mem_inter.mp haAB).1).2
  have ha7 := (mem_filter.mp (mem_inter.mp haAB).2).2
  have hMixed' : ∃ u ∈ H.filter (fun y => spokes G H y = 8),
      ∃ p ∈ H \ (H.filter (fun y => spokes G H y = 8)), Bare G u p :=
    ⟨u, huU, p, hpX, hEdge⟩
  exact noP_five_mixed_no_ten_seven_of_two_exceptional
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hMixed' (by omega)
    haInH ha7 ha10

#print axioms noP_five_mixed_exceptional_count_le_one
end Erdos151.Order67.ThirteenHighThirteen
