import Order67PEmptyConeTerminal
import Order67PEmptyNineArithmetic
import Order67PEmptyMarkedUBudget
import Order67PEmptyRawGradeBudget

/-! Qualifying local terminals for eight-spoke hubs at counts nine and ten. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)

open Classical in
theorem noP_eight_spoke_qualifying_terminal_with_width
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 11)
    (hNear : ∀ v ∈ H, 6 ≤ spokes G H v → bareDegree G v ≤ 10)
    (hCount : 9 ≤ (H.filter (fun y => spokes G H y = 8)).card)
    {u v : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hvH : v ∈ H) (hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧
      (J.card = 12 ∨ J.card = 13) ∧ (J ∩ H).card + 17 ≤ 2 * J.card ∧
      17 ≤ J.card + bareContacts G (J \ H) u ∧
      11 ≤ (J ∩ U).card + bareContacts G (J \ H) u := by
  let U := H.filter fun y => spokes G H y = 8
  obtain ⟨J, hJ, hLocal, hvJ, huJ, hn10, hn13, ht, hr⟩ :=
    noP_eight_spoke_cone_terminal_of_misses hG hNo14 hH hLow hSpokes hAlpha hP huH hu8 hvH hMiss
  have hRaw := noP_double_raw_grade_budget (I := J) hG hNo14 hH hLow hSpokes hAlpha hP hGrade hNear
  let k := (J ∩ U).card
  let r := bareContacts G (J \ H) u
  let δ := ∑ x ∈ J ∩ H, (7 - spokes G H x)
  let B := ∑ x ∈ J, bareDegree G x
  change 2 * B + 2 * k ≤ 10 * J.card + 10 * (J ∩ H).card + δ at hRaw
  change 17 ≤ J.card + r at hr
  have hU : 9 ≤ U.card := hCount
  have hMark (f : ℕ) (hf : f ≤ effective G J) :
      f + U.card + r + δ ≤ 5 * J.card + 27 + 2 * k := by
    have h := noP_marked_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP
      hJ huH hu8 huJ hf
    change f + U.card + r + δ + bareRemainingExcess G H J u ≤ 5 * J.card + 27 + 2 * k at h
    omega
  have hCentre := effective_add_center_excess_le_raw (H := H) hJ huJ
  change effective G J + (r - 2) ≤ B at hCentre
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    have hM := hMark 63 hFloor
    omega
  · have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have hM := hMark 74 hFloor
    omega
  · have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hM := hMark 84 hFloor
    exact ⟨J, hJ, hLocal, hvJ, Or.inl h, ht, hr, by change 11 ≤ k + r; omega⟩
  · have hFloor : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ h
    have hM := hMark 95 hFloor
    exact ⟨J, hJ, hLocal, hvJ, Or.inr h, ht, hr, by change 11 ≤ k + r; omega⟩

#print axioms noP_eight_spoke_qualifying_terminal_with_width

open Classical in
theorem noP_eight_spoke_qualifying_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 11)
    (hNear : ∀ v ∈ H, 6 ≤ spokes G H v → bareDegree G v ≤ 10)
    (hCount : 9 ≤ (H.filter (fun y => spokes G H y = 8)).card)
    {u v : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hvH : v ∈ H) (huv : G.Adj u v) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧
      (J.card = 12 ∨ J.card = 13) ∧
      11 ≤ (J ∩ U).card + bareContacts G (J \ H) u := by
  obtain ⟨J,hJ,hLocal,hvJ,hSize,_,_,hRetain⟩ :=
    noP_eight_spoke_qualifying_terminal_with_width hG hNo14 hH hLow hSpokes hAlpha hP
      hGrade hNear hCount huH hu8 hvH
      (fun x hx hvx => (mem_filter.mp hx).2.2 ⟨v,huv.symm,hvx⟩)
  exact ⟨J,hJ,hLocal,hvJ,hSize,hRetain⟩

open Classical in
theorem noP_exclude_nine_selected_hubs_of_grade_caps_and_low_purity
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 11)
    (hNear : ∀ v ∈ H, 6 ≤ spokes G H v → bareDegree G v ≤ 10)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hAll : ∀ x ∈ I ∩ H, spokes G H x = 8)
    (hWidth : (I ∩ H).card = 9)
    (hTotal : (H.filter (fun y => spokes G H y = 8)).card = 9)
    (hPure : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∉ H, G.Adj x y → Bare G x y) :
    False := by
  apply noP_nine_selected_hubs_of_qualifying_terminals
    hG hNo14 hH hLow hSpokes hAlpha hP hI hI13 hAll hWidth hTotal hPure
  intro u v hu hv huv
  obtain ⟨J, hJ, _, hvJ, _, hSum⟩ :=
    noP_eight_spoke_qualifying_terminal hG hNo14 hH hLow hSpokes hAlpha hP
      hGrade hNear (by rw [hTotal]) (mem_inter.mp hu).2 (hAll u hu) hv huv.1
  have hEq : (lows H).filter (Bare G u) ∩ J = (J \ H).filter (Bare G u) := by
    ext x
    simp only [lows, mem_inter, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  refine ⟨J, hJ, hvJ, ?_⟩
  rw [hEq]
  exact hSum

#print axioms noP_exclude_nine_selected_hubs_of_grade_caps_and_low_purity

end Erdos151.Order67.ThirteenHighThirteen