import Order67PEmptyFiveNoMixedTenSeven

/-! Without a mixed bare edge, no missed-high twelve-set can meet its crossing quotas. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_five_no_mixed_no_twelve_cone
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (ht : (J ∩ H).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    (J ∩ U).card = 4 →
    (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) ≤ 1 → False := by
  intro U hk hBudget
  let X := H \ U
  let T := J ∩ X
  let O := X \ J
  have hUH : U ⊆ H := filter_subset _ _
  have hX8 : X.card = 8 := by
    change (H \ U).card = 8
    rw [card_sdiff_of_subset hUH,hH,show U.card = 5 from hCount]
  have hPart := card_sdiff_add_card_inter (J ∩ H) U
  have hEqT : (J ∩ H) \ U = T := by ext x; simp [T,X,and_assoc]
  have hEqU : J ∩ H ∩ U = J ∩ U := by
    ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hUH h.2⟩,h.2⟩⟩
  rw [hEqT,hEqU,ht] at hPart
  have hPartX := card_sdiff_add_card_inter X J
  rw [inter_comm X J,hX8] at hPartX
  let δ := ∑ x ∈ J ∩ H, (7 - spokes G H x)
  let S := (H \ J).erase u
  let shortage (x : Fin 67) := 2 - bareContacts G (J ∩ H) x - (if x ∈ U then 1 else 0)
  have hOsub : O ⊆ S := by
    intro y hy
    obtain ⟨hyX,hyJ⟩ := mem_sdiff.mp hy
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hyX
    exact mem_erase.mpr ⟨fun he => hyU (he ▸ mem_filter.mpr ⟨hu,hu8⟩),mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
  have hEach (y : Fin 67) (hy : y ∈ O) : 2 ≤ bareContacts G T y + shortage y := by
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp (mem_sdiff.mp hy).1
    have hy8 : spokes G H y ≠ 8 := fun h => hyU (mem_filter.mpr ⟨hyH,h⟩)
    have hEq : (J ∩ H).filter (Bare G y) = T.filter (Bare G y) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxJH,hyx⟩ := mem_filter.mp hx
        obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxJH
        refine mem_filter.mpr ⟨mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,?_⟩⟩,hyx⟩
        intro hxU
        apply hNoMixed x hxH (mem_filter.mp hxU).2 y hyH hy8
        exact ⟨hyx.1.symm,fun ⟨z,hxz,hyz⟩ => hyx.2 ⟨z,hyz,hxz⟩⟩
      · intro hx
        obtain ⟨hxT,hyx⟩ := mem_filter.mp hx
        obtain ⟨hxJ,hxX⟩ := mem_inter.mp hxT
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxJ,(mem_sdiff.mp hxX).1⟩,hyx⟩
    have hBC : bareContacts G (J ∩ H) y = bareContacts G T y := congrArg card hEq
    dsimp [shortage]
    rw [if_neg hyU,hBC]
    omega
  have hBound (x : Fin 67) (hx : x ∈ T) :
      bareContacts G O x ≤ 2 + 2 * (7 - spokes G H x) := by
    obtain ⟨hxJ,hxX⟩ := mem_inter.mp hx
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hxX
    have hx8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
    have hSp := hSpokes x hxH
    have h10 := noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    have hMono : bareContacts G O x ≤ bareContacts G H x :=
      card_le_card (filter_subset_filter _ (sdiff_subset.trans sdiff_subset))
    by_cases h7 : spokes G H x = 7
    · have hn10 : bareDegree G x ≠ 10 := fun hb => noP_five_no_mixed_no_ten_seven hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed hxH h7 hb
      omega
    · omega
  have hLower := sum_le_sum hEach
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_bareContacts_comm O T] at hLower
  have hUpper := sum_le_sum hBound
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at hUpper
  have hTS : T ⊆ J ∩ H := inter_subset_inter Subset.rfl sdiff_subset
  have hDef := sum_le_sum_of_subset_of_nonneg hTS (fun _ _ _ => Nat.zero_le _)
    (f := fun x => 7 - spokes G H x)
  have hShort := sum_le_sum_of_subset_of_nonneg hOsub (fun _ _ _ => Nat.zero_le _)
    (f := shortage)
  change δ + bareRemainingExcess G H J u + (∑ y ∈ S, shortage y) ≤ 1 at hBudget
  change T.card + (J ∩ U).card = 7 at hPart
  change O.card + T.card = 8 at hPartX
  omega

#print axioms noP_five_no_mixed_no_twelve_cone
end Erdos151.Order67.ThirteenHighThirteen