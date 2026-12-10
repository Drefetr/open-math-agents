import Order67PEmptySixMissedWidth
import Order67PEmptyRawGradeBudget

/-! Equality in the marked budget at an order-eleven six-hub terminal. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem noP_six_missed_terminal_eleven_saturated
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (huJ : u ∉ J)
    (hn : J.card = 11) (ht : (J ∩ H).card = 5) (hr : bareContacts G (J \ H) u = 6) :
    let U := H.filter fun y => spokes G H y = 8
    let k := (J ∩ U).card
    let δ := ∑ x ∈ J ∩ H, (7 - spokes G H x)
    (k = 2 ∨ k = 3) →
    (∑ x ∈ J, bareDegree G x) = 78 ∧ δ + 4 = 2 * k ∧
    (∀ y ≠ u, bareContacts G J y ≤ 2) ∧
    (∀ y ∈ (H \ J).erase u, if y ∈ U then 1 ≤ bareContacts G (J ∩ H) y
      else bareContacts G (J ∩ H) y = 2) := by
  intro U k δ hk
  let Y := (H \ J).erase u
  let d (y : Fin 67) := 2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0)
  let B := ∑ x ∈ J, bareDegree G x
  have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal hn
  have hMark := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP
    hJ hu huJ hf
  simp only [hu8,if_true] at hMark
  change 74 + U.card + bareContacts G (J \ H) u + δ + bareRemainingExcess G H J u +
    (∑ y ∈ Y, d y) ≤ 5 * J.card + 26 + 1 + 2 * k at hMark
  rw [show U.card = 6 from hCount,hr,hn] at hMark
  have hd2 : δ ≤ 2 := by omega
  have hGrades (x : Fin 67) (hx : x ∈ J ∩ H) : bareDegree G x ≤ 11 := by
    have hxH := (mem_inter.mp hx).2
    have hLe := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hNe := noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hxH
    by_contra! hBig
    have h12 : bareDegree G x = 12 := by omega
    have h4 := noP_six_eighter_grade_twelve_spokes_le_four hG hNo14 hH hLow hSpokes hAlpha
      hP hCount hxH h12
    have hDef : 7 - spokes G H x ≤ δ :=
      single_le_sum (s := J ∩ H) (f := fun y => 7 - spokes G H y) (fun _ _ => Nat.zero_le _) hx
    omega
  have hNear (x : Fin 67) (hx : x ∈ J ∩ H) (hx6 : 6 ≤ spokes G H x) : bareDegree G x ≤ 10 := by
    have hxH := (mem_inter.mp hx).2
    have h17 := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hxH
    by_contra! hBig
    have he : spokes G H x = 6 := by omega
    have hn11 := noP_six_eighter_no_eleven_six hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH he
    omega
  have hRaw := noP_double_raw_grade_budget_of_selected_caps (I := J) hG hNo14 hH hLow
    hSpokes hAlpha hP hGrades hNear
  change 2 * B + 2 * k ≤ 10 * J.card + 10 * (J ∩ H).card + δ at hRaw
  have huLower : 6 ≤ bareContacts G J u := hr.symm ▸ card_le_card (filter_subset_filter _ sdiff_subset)
  let ex := fun y : Fin 67 => bareContacts G J y - 2
  have hIdentity := bareDegree_sum_eq_effective_add_excess hJ
  change B = effective G J + ∑ y ∈ univ \ J, ex y at hIdentity
  have huOut : u ∈ (univ : Finset (Fin 67)) \ J := mem_sdiff.mpr ⟨mem_univ _,huJ⟩
  have hErase := sum_erase_add (univ \ J) ex huOut
  have hEx : 4 ≤ ex u := by dsimp [ex]; omega
  have hB78 : B = 78 := by omega
  have hDef : δ + 4 = 2 * k := by omega
  have hCap (y : Fin 67) (hyu : y ≠ u) : bareContacts G J y ≤ 2 := by
    by_cases hyJ : y ∈ J
    · have he : J.filter (Bare G y) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        hJ hyJ (mem_filter.mp hx).1 (mem_filter.mp hx).2.1.ne (mem_filter.mp hx).2.1
      change (J.filter (Bare G y)).card ≤ 2
      simp [he]
    · have hyOut := mem_erase.mpr ⟨hyu,mem_sdiff.mpr ⟨mem_univ _,hyJ⟩⟩
      have hLe := single_le_sum (s := (univ \ J).erase u) (f := ex)
        (fun _ _ => Nat.zero_le _) hyOut
      change bareContacts G J y - 2 ≤ _ at hLe
      omega
  refine ⟨hB78,hDef,hCap,?_⟩
  intro y hy
  have hLe := single_le_sum (s := Y) (f := d) (fun _ _ => Nat.zero_le _) hy
  have hd : d y = 0 := by omega
  have hMono : bareContacts G (J ∩ H) y ≤ bareContacts G J y :=
    card_le_card (filter_subset_filter _ inter_subset_left)
  have hTwo := hCap y (mem_erase.mp hy).1
  by_cases hyU : y ∈ U
  · rw [if_pos hyU]
    simp only [d,if_pos hyU] at hd
    omega
  · rw [if_neg hyU]
    simp only [d,if_neg hyU,Nat.sub_zero] at hd
    omega

#print axioms noP_six_missed_terminal_eleven_saturated
end Erdos151.Order67.ThirteenHighThirteen
