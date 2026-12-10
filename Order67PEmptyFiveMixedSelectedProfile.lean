import Order67PEmptyFiveMixedMatching
import Order67PEmptyFiveGradeCap

/-! Exceptional eight-spoke hubs and degree sum at a five-hub mixed terminal. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)
open Classical

/-- At the local twelve terminal of a bare mixed edge, if e selected U hubs
have no bare high contact, the three selected X hubs have total bare degree
at least 27+e. In particular there are at most three exceptional selected U. -/
theorem noP_five_mixed_terminal_selected_X_sum
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5)
    {u p : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hp : p ∈ H) (hpNot8 : spokes G H p ≠ 8) (hEdge : Bare G u p) :
    ∃ J : Finset (Fin 67),
      G.IsIndepSet J ∧ OrdinaryLocal G J ∧ p ∈ J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      (J ∩ (H.filter fun y => spokes G H y = 8)).card = 4 ∧
      (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u,
          (2 - bareContacts G (J ∩ H) y -
            (if y ∈ H.filter fun y => spokes G H y = 8 then 1 else 0))) ≤ 1 ∧
      let U := H.filter fun y => spokes G H y = 8
      let K := J ∩ U
      let E := K.filter fun y => bareContacts G H y = 0
      27 + E.card ≤ ∑ x ∈ (J ∩ H) \ K, bareDegree G x ∧ E.card ≤ 3 := by
  obtain ⟨J, hJ, hLocal, hpJ, huNotJ, hJ12, hWidth, hRet, hK4, hBudget⟩ :=
    noP_five_bare_mixed_edge_twelve_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hu hu8 hp hpNot8 hEdge
  let U := H.filter fun y => spokes G H y = 8
  let S := J ∩ H
  let K := J ∩ U
  let E := K.filter fun y => bareContacts G H y = 0
  let Y := S \ K
  refine ⟨J, hJ, hLocal, hpJ, huNotJ, hJ12, hWidth, hRet, hK4, hBudget, ?_⟩
  have hUsub : U ⊆ H := filter_subset _ _
  have hKsub : K ⊆ S := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1, hUsub (mem_inter.mp hx).2⟩
  have hYcard : Y.card = 3 := by
    have hPart := card_sdiff_add_card_inter S K
    have hInter : S ∩ K = K := inter_eq_right.mpr hKsub
    rw [hInter, hWidth, hK4] at hPart
    dsimp [Y]
    omega
  have hLocalFloor : 84 ≤ effective G J :=
    effective_floor_at_local_twelve hG hNo14 hJ hLocal hJ12
  have hSixContacts : 6 ≤ bareContacts G J u := by
    let R := (J \ H).filter (Bare G u)
    have hRcard : R.card = 5 := by simpa [R, bareContacts] using hRet
    have hpBare : p ∈ J.filter (Bare G u) := mem_filter.mpr ⟨hpJ, hEdge⟩
    have hpNotR : p ∉ R := by
      intro hpR
      exact (mem_sdiff.mp (mem_filter.mp hpR).1).2 hp
    have hSub : insert p R ⊆ J.filter (Bare G u) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hxR
      · exact hpBare
      · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hxR).1).1,
          (mem_filter.mp hxR).2⟩
    have hCard : (insert p R).card = 6 := by
      rw [card_insert_of_notMem hpNotR, hRcard]
    have hLe := card_le_card hSub
    change (insert p R).card ≤ bareContacts G J u at hLe
    omega
  have hCenterRaw := effective_add_center_excess_le_raw
    (H := (∅ : Finset (Fin 67))) hJ huNotJ
  simp only [sdiff_empty] at hCenterRaw
  change effective G J + (bareContacts G J u - 2) ≤
    ∑ x ∈ J, bareDegree G x at hCenterRaw
  have hB88 : 88 ≤ ∑ x ∈ J, bareDegree G x := by omega
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 25 := by
    have hPart := card_sdiff_add_card_inter J H
    change (J \ H).card + (J ∩ H).card = J.card at hPart
    rw [hWidth, hJ12] at hPart
    have hsum := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at hsum
    omega
  have hSelectedUSum :
      (∑ x ∈ K, bareDegree G x) + E.card = 36 := by
    have hEach (x : Fin 67) (hx : x ∈ K) :
        bareDegree G x + (if x ∈ E then 1 else 0) = 9 := by
      have hxH := (mem_filter.mp (mem_inter.mp hx).2).1
      have hx8 := (mem_filter.mp (mem_inter.mp hx).2).2
      have hOne := noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes
        hAlpha hP hxH hx8
      have hCut := (bare_row_cut (G := G) (H := H) x).1
      have hCut2 := (bare_row_cut (G := G) (H := H) x).2
      change (ManyHigh.bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
      change (ManyHigh.bareRow G x ∩ H).card = bareContacts G H x at hCut2
      have hDegree : bareDegree G x = 8 + bareContacts G H x := by omega
      by_cases hxE : x ∈ E
      · have hZero := (mem_filter.mp hxE).2
        simp [hxE, hZero, hDegree]
      · have hPos : 0 < bareContacts G H x := by
          by_contra! h
          have : x ∈ E := mem_filter.mpr ⟨hx, by omega⟩
          exact hxE this
        have hExact : bareContacts G H x = 1 := by omega
        simp [hxE, hExact, hDegree]
    have hSumEq :
        (∑ x ∈ K, bareDegree G x) +
          (∑ x ∈ K, (if x ∈ E then 1 else 0)) = 9 * K.card := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ x ∈ K, (9 : ℕ) := sum_congr rfl (fun x hx => hEach x hx)
        _ = 9 * K.card := by simp [Nat.mul_comm]
    have hESum : (∑ x ∈ K, (if x ∈ E then 1 else 0)) = E.card := by
      calc
        _ = ∑ x ∈ K.filter (fun x => x ∈ E), (1 : ℕ) := by rw [sum_filter]
        _ = E.card := by
          have hEq : K.filter (fun x => x ∈ E) = E := by
            ext x
            simp [E, K]
          rw [hEq]
          simp
    rw [hESum, hK4] at hSumEq
    omega
  have hHighSplit :
      (∑ x ∈ Y, bareDegree G x) + (∑ x ∈ K, bareDegree G x) =
        ∑ x ∈ S, bareDegree G x := by
    have hSplit := sum_sdiff (f := bareDegree G) hKsub
    simpa [Y] using hSplit
  have hWholeSplit :
      (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
        ∑ x ∈ J, bareDegree G x := by
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
    rw [sdiff_inter_self_left] at hSplit
    simpa [S] using hSplit
  have hLowerY : 27 + E.card ≤ ∑ x ∈ Y, bareDegree G x := by omega
  have hYupper : (∑ x ∈ Y, bareDegree G x) ≤ 30 := by
    have hGrade (x : Fin 67) (hx : x ∈ Y) : bareDegree G x ≤ 10 := by
      have hxS := (mem_sdiff.mp hx).1
      have hxH := (mem_inter.mp hxS).2
      exact noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
    have hsum := sum_le_sum (s := Y) hGrade
    rw [sum_const, smul_eq_mul, hYcard] at hsum
    exact hsum
  have hEbound : E.card ≤ 3 := by omega
  exact ⟨hLowerY, hEbound⟩

#print axioms noP_five_mixed_terminal_selected_X_sum

end Erdos151.Order67.ThirteenHighThirteen
