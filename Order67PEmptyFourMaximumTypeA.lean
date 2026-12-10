import Order67PEmptyFourMaximumCrossings
import Order67PEmptyFourTypeACompanions


/-! Selected type-A highs are required by the maximum-set crossing quota. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_maximum_type_a_crossing_bound_exact
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let T := I ∩ X
    let A := T.filter fun x => bareDegree G x = 10
    3 ≤ T.card ∧ 2 * (9 - T.card) ≤
      (∑ x ∈ U, bareContacts G (H \ I) x) + 2 * T.card + A.card := by
  intro U X T A
  let S := I ∩ H
  let Y := H \ I
  change 3 ≤ T.card ∧ 2 * (9 - T.card) ≤ (∑ x ∈ U, bareContacts G Y x) + 2 * T.card + A.card
  obtain ⟨hIall,hd,_,_⟩ := noP_four_hubs_maximum_equality hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hI hI13
  change U ⊆ I at hIall
  obtain ⟨hWidth,hCut⟩ := noP_four_hubs_maximum_crossings hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hI hI13
  have hUS : U ⊆ S := fun x hx => mem_inter.mpr ⟨hIall hx,(mem_filter.mp hx).1⟩
  have hSU : S \ U = T := by ext x; simp [S,T,X,and_assoc]
  have hSPart := card_sdiff_add_card_eq_card hUS
  rw [hSU,show U.card = 4 from hCount] at hSPart
  change 7 ≤ S.card at hWidth
  have hYPart := card_sdiff_add_card_inter H I
  rw [inter_comm H I,hH] at hYPart
  change Y.card + S.card = 13 at hYPart
  have hY : Y.card = 9 - T.card := by omega
  have hXCap (x : Fin 67) (hx : x ∈ T) : bareContacts G Y x ≤ 2 + if x ∈ A then 1 else 0 := by
    obtain ⟨hxI,hxH,hxU⟩ := (mem_inter.mp hx).imp_right mem_sdiff.mp
    have hxS : x ∈ S := mem_inter.mpr ⟨hxI,hxH⟩
    have hh := single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hxS
    change (∑ x ∈ S, (7 - spokes G H x)) = 0 at hd
    have hs := hSpokes x hxH
    have hx8 : spokes G H x ≠ 8 := fun he => hxU (mem_filter.mpr ⟨hxH,he⟩)
    have hx7 : spokes G H x = 7 := by omega
    have h17 := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hxH
    have hMono : bareContacts G Y x ≤ bareContacts G H x :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    by_cases hx10 : bareDegree G x = 10
    · have hxA : x ∈ A := mem_filter.mpr ⟨hx,hx10⟩
      rw [if_pos hxA]
      omega
    · have hxA : x ∉ A := fun h => hx10 (mem_filter.mp h).2
      rw [if_neg hxA]
      omega
  have hSumT := sum_le_sum hXCap
  have he : T.filter (fun x => x ∈ A) = A := by ext x; simp [A]
  rw [sum_add_distrib,sum_const,smul_eq_mul,←sum_filter,he,sum_const,smul_eq_mul,mul_one] at hSumT
  have hSumSplit := sum_sdiff (f := fun x => bareContacts G Y x) hUS
  rw [hSU] at hSumSplit
  have hLo := sum_le_sum (s := Y) (f := fun _ => 2) (g := fun x => bareContacts G S x)
    (fun x hx => hCut x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul,sum_bareContacts_comm Y S,hY] at hLo
  constructor <;> omega

open Classical in
theorem noP_four_maximum_type_a_crossing_bound
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let T := I ∩ X
    let A := T.filter fun x => bareDegree G x = 10
    3 ≤ T.card ∧ 2 * (9 - T.card) ≤ 4 + 2 * T.card + A.card := by
  intro U X T A
  obtain ⟨hWidth,hBound⟩ := noP_four_maximum_type_a_crossing_bound_exact
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hI hI13
  change 2 * (9 - T.card) ≤ (∑ x ∈ U, bareContacts G (H \ I) x) + 2 * T.card + A.card at hBound
  have hCap (x : Fin 67) (hx : x ∈ U) : bareContacts G (H \ I) x ≤ 1 :=
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans
      (noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes hAlpha hP
        (mem_filter.mp hx).1 (mem_filter.mp hx).2)
  have hSum := sum_le_sum hCap
  rw [sum_const,smul_eq_mul,mul_one,show U.card = 4 from hCount] at hSum
  exact ⟨hWidth,by omega⟩

#print axioms noP_four_maximum_type_a_crossing_bound_exact
#print axioms noP_four_maximum_type_a_crossing_bound
end Erdos151.Order67.ThirteenHighThirteen
