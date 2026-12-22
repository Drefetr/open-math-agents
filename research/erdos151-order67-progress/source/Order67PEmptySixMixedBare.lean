import Order67PEmptySixMixedLowTriple

/-! An ordinary mixed edge forces a bare mixed edge. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_ordinary_mixed_forces_bare_mixed
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (_hv8 : spokes G H v ≠ 8) (huv : G.Adj u v) :
    ∃ x ∈ H, spokes G H x = 8 ∧ ∃ y ∈ H, spokes G H y ≠ 8 ∧ Bare G x y := by
  by_contra! hNoMixed
  let U := H.filter fun x => spokes G H x = 8
  have hMiss (y : Fin 67) (hy : y ∈ (ElevenHighThirteen.lows H).filter (Bare G u)) :
      ¬ G.Adj v y := fun hyv => (mem_filter.mp hy).2.2 ⟨v,huv.symm,hyv⟩
  obtain ⟨J,_,_,_,_,_,ht,_,hk,hBudget⟩ :=
    noP_six_missed_high_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv hMiss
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
  rw [hEqT,hEqU,ht] at hPart
  have hPartX := card_sdiff_add_card_inter X J
  rw [inter_comm X J,hX7] at hPartX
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
    have h10 := noP_six_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    have hMono : bareContacts G O x ≤ bareContacts G H x :=
      card_le_card (filter_subset_filter _ (sdiff_subset.trans sdiff_subset))
    by_cases h7 : spokes G H x = 7
    · have hn10 : bareDegree G x ≠ 10 := noP_six_no_ten_seven hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH h7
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
  change δ + bareRemainingExcess G H J u + (∑ y ∈ S, shortage y) + 8 ≤
    2 * (J ∩ U).card at hBudget
  change (J ∩ U).card = 4 ∨ (J ∩ U).card = 5 at hk
  change T.card + (J ∩ U).card = 7 at hPart
  change O.card + T.card = 7 at hPartX
  rcases hk with h | h <;> omega

#print axioms noP_six_ordinary_mixed_forces_bare_mixed
end Erdos151.Order67.ThirteenHighThirteen
