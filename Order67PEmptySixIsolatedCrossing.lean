import Order67PEmptyIsolatedCrossingCore
import Order67PEmptySixIsolatedGradeNine
import Order67PEmptySixIsolatedCrossingArithmetic

/-! Refined crossing budget with six ordinarily isolated hubs. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_isolated_marked_crossing_core
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (_hCount : (H.filter fun y => spokes G H y = 8).card = 6)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hI : G.IsIndepSet I) {u : Fin 67} (hu : u ∈ H)
    (hu8 : spokes G H u = 8) (huI : u ∉ I) :
    let X := H \ H.filter (fun y => spokes G H y = 8)
    let s := (I ∩ X).card
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    let C := ∑ y ∈ X \ I, min (bareContacts G (I ∩ H) y) 2
    effective G I + bareContacts G (I \ H) u + s + δ ≤
      5 * I.card + 3 * (I ∩ H).card + 2 + C := by
  exact noP_isolated_marked_crossing_core hG hNo14 hH hLow hSpokes hAlpha hP hIso hI hu hu8 huI

open Classical in
theorem noP_six_isolated_marked_crossing_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 6)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hGrade : ∀ x, bareDegree G x ≤ 9)
    (hI : G.IsIndepSet I) {u : Fin 67} (hu : u ∈ H)
    (hu8 : spokes G H u = 8) (huI : u ∉ I) :
    let X := H \ H.filter (fun y => spokes G H y = 8)
    let s := (I ∩ X).card
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    let C := ∑ y ∈ X \ I, min (bareContacts G (I ∩ H) y) 2
    (effective G I + bareContacts G (I \ H) u + s + δ ≤
      5 * I.card + 3 * (I ∩ H).card + 2 + C) ∧
      C ≤ min ((7 - s) * min 2 s) (s + 2 * δ) := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let S := I ∩ H
  let T := I ∩ X
  let Y := X \ I
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let C := ∑ y ∈ Y, min (bareContacts G S y) 2
  have hX : X.card = 7 := by
    change (H \ U).card = 7
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),hH,show U.card = 6 from hCount]
  have hPartY : Y.card + T.card = X.card := by
    simpa only [Y,T,inter_comm X I] using card_sdiff_add_card_inter X I
  have hBase := noP_six_isolated_marked_crossing_core hG hNo14 hH hLow hSpokes hAlpha hP hCount
    hIso hI hu hu8 huI
  change _ ∧ C ≤ min ((7 - T.card) * min 2 T.card) (T.card + 2 * δ)
  refine ⟨hBase,?_⟩
  have hContact (y : Fin 67) (hy : y ∈ Y) :
      bareContacts G S y ≤ bareContacts G T y := by
    apply card_le_card
    intro x hx
    obtain ⟨hxS,hyx⟩ := mem_filter.mp hx
    obtain ⟨hxI,hxH⟩ := mem_inter.mp hxS
    have hyH := (mem_sdiff.mp (mem_sdiff.mp hy).1).1
    have hxU : x ∉ U := fun h => hIso x hxH (mem_filter.mp h).2 y hyH hyx.1.symm
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxI,mem_sdiff.mpr ⟨hxH,hxU⟩⟩,hyx⟩
  apply le_min
  · have hSum : C ≤ ∑ y ∈ Y, min 2 T.card := by
      apply sum_le_sum
      intro y hy
      have hCap : bareContacts G T y ≤ T.card := card_filter_le _ _
      exact le_min (min_le_right _ _) ((min_le_left _ _).trans ((hContact y hy).trans hCap))
    rw [sum_const,smul_eq_mul] at hSum
    have hYCard : Y.card = 7 - T.card := by omega
    simpa [hYCard] using hSum
  · have hBound : C ≤ ∑ y ∈ Y, bareContacts G T y :=
      sum_le_sum (fun y hy => (min_le_left _ _).trans (hContact y hy))
    rw [sum_bareContacts_comm] at hBound
    have hEach (x : Fin 67) (hx : x ∈ T) :
        bareContacts G Y x ≤ 1 + 2 * (7 - spokes G H x) := by
      obtain ⟨hxH,hxU⟩ := mem_sdiff.mp (mem_inter.mp hx).2
      have hx8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
      have hs : Y ⊆ H := fun y hy => (mem_sdiff.mp (mem_sdiff.mp hy).1).1
      have hLe : bareContacts G Y x ≤ bareContacts G H x :=
        card_le_card (filter_subset_filter _ hs)
      have hc := hSpokes x hxH
      obtain ⟨hCut,hCutEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
      have hb : bareDegree G x ≤ 8 + (7 - spokes G H x) := by
        by_cases h7 : spokes G H x = 7
        · have := noP_six_isolated_seven_spoke_degree_le_eight hG hNo14 hH hLow
            hSpokes hAlpha hP hCount hIso hGrade hxH h7
          omega
        · have := hGrade x
          omega
      omega
    have hTotal := sum_le_sum hEach
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum] at hTotal
    have hTS : T ⊆ S := fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_sdiff.mp (mem_inter.mp hx).2).1⟩
    have hDef := sum_le_sum_of_subset_of_nonneg hTS (f := fun x => 7 - spokes G H x)
      (fun _ _ _ => Nat.zero_le _)
    change _ ≤ δ at hDef
    omega

#print axioms noP_six_isolated_marked_crossing_core
#print axioms noP_six_isolated_marked_crossing_budget

end Erdos151.Order67.ThirteenHighThirteen
