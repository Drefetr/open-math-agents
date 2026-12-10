import Order67PEmptySixNoMixedGrade

/-! A four-hub terminal requires a mixed bare crossing. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_no_mixed_four_hub_terminal_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ G.Adj u v)
    (hu8 : spokes G H u = 8) (ht : (J ∩ H).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    (J ∩ U).card = 4 →
    (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 0 →
    (∀ y ∈ (H \ J).erase u, y ∉ U → 2 ≤ bareContacts G (J ∩ H) y) → False := by
  intro U hk hDef hCross
  let X := H \ U
  let T := J ∩ X
  let O := X \ J
  have hUH : U ⊆ H := filter_subset _ _
  have hX7 : X.card = 7 := by
    change (H \ U).card = 7
    rw [card_sdiff_of_subset hUH,hH,show U.card = 6 from hCount]
  have hPart := card_sdiff_add_card_inter (J ∩ H) U
  have hEqT : (J ∩ H) \ U = T := by ext x; simp [T,X,and_assoc]
  have hEqU : J ∩ H ∩ U = J ∩ U := by
    ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hUH h.2⟩,h.2⟩⟩
  rw [hEqT,hEqU,hk,ht] at hPart
  have hT3 : T.card = 3 := by omega
  have hPartX := card_sdiff_add_card_inter X J
  rw [inter_comm X J,hX7,show (J ∩ X).card = 3 from hT3] at hPartX
  have hO4 : O.card = 4 := by change (X \ J).card = 4; omega
  have hEach (y : Fin 67) (hy : y ∈ O) : 2 ≤ bareContacts G T y := by
    obtain ⟨hyX,hyJ⟩ := mem_sdiff.mp hy
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hyX
    have hy8 : spokes G H y ≠ 8 := fun h => hyU (mem_filter.mpr ⟨hyH,h⟩)
    have hyu : y ≠ u := fun he => hy8 (he.symm ▸ hu8)
    have hHi := hCross y (mem_erase.mpr ⟨hyu,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩) hyU
    have hEq : (J ∩ H).filter (Bare G y) = T.filter (Bare G y) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxJH,hyx⟩ := mem_filter.mp hx
        obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxJH
        refine mem_filter.mpr ⟨mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,?_⟩⟩,hyx⟩
        intro hxU
        exact hNoMixed x hxH (mem_filter.mp hxU).2 y hyH hy8 hyx.1.symm
      · intro hx
        obtain ⟨hxT,hyx⟩ := mem_filter.mp hx
        obtain ⟨hxJ,hxX⟩ := mem_inter.mp hxT
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxJ,(mem_sdiff.mp hxX).1⟩,hyx⟩
    change 2 ≤ ((J ∩ H).filter (Bare G y)).card at hHi
    rwa [hEq] at hHi
  have hBound (x : Fin 67) (hx : x ∈ T) : bareContacts G O x ≤ 2 := by
    obtain ⟨hxJ,hxX⟩ := mem_inter.mp hx
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hxX
    have hDx := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hxJ,hxH⟩)
    rw [hDef] at hDx
    have hx8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
    have hc7 : spokes G H x = 7 := by have := hSpokes x hxH; omega
    have h10 := noP_six_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
    have hn10 := noP_six_no_mixed_no_ten_seven hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hNoMixed hxH hc7
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    have hMono : bareContacts G O x ≤ bareContacts G H x :=
      card_le_card (filter_subset_filter _ (sdiff_subset.trans sdiff_subset))
    omega
  have hLower := sum_le_sum hEach
  have hUpper := sum_le_sum hBound
  rw [sum_const,smul_eq_mul,hO4,sum_bareContacts_comm O T] at hLower
  rw [sum_const,smul_eq_mul,hT3] at hUpper
  omega

#print axioms noP_six_no_mixed_four_hub_terminal_impossible
end Erdos151.Order67.ThirteenHighThirteen
