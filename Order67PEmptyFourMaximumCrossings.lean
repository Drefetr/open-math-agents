import Order67PEmptyFourMaximum
import Order67PEmptySixInitial

/-! The exact high crossing floor of a maximum thirteen-set with four hubs. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_hubs_maximum_crossings
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    (7 ≤ (I ∩ H).card) ∧ ∀ y ∈ H, y ∉ I → 2 ≤ bareContacts G (I ∩ H) y := by
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let Y := H \ I
  let k := (I ∩ U).card
  let d := ∑ x ∈ S, (7 - spokes G H x)
  obtain ⟨hUI,hd,_,_⟩ :=
    noP_four_hubs_maximum_equality hG hNo14 hH hLow hSpokes hAlpha hP hCount hI hI13
  change U ⊆ I at hUI
  change d = 0 at hd
  have hk : k = 4 := (congrArg card (inter_eq_right.mpr hUI)).trans hCount
  have hf : 95 ≤ effective G I := effective_floor_at_independent_thirteen hNo14 hI hI13
  obtain ⟨hSoft,_⟩ := noP_raw_upper_from_grade_bounds (J := I) hG hNo14 hH hLow hSpokes hAlpha hP
  change (∑ x ∈ I, bareDegree G x) + k ≤ 5 * I.card + 5 * S.card + d at hSoft
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  constructor
  · change 7 ≤ S.card
    omega
  · intro y hy hyI
    have hBudget := thirteen_high_eight_spoke_excess_budget hI hI13 hH
      (fun x hx => hLow x (mem_sdiff.mp hx).2)
      (fun x hx => hSpokes x (mem_inter.mp hx).2) hf
    have he : S.filter (fun x => spokes G H x = 8) = I ∩ U := by
      ext x
      simp only [S,U,mem_filter,mem_inter]
      tauto
    change 4 + (∑ x ∈ S, (7 - spokes G H x)) + (∑ x ∈ Y, (2 - bareContacts G S x)) +
      ((∑ x ∈ univ \ I, (bareContacts G I x - 2)) - ∑ x ∈ Y, (bareContacts G S x - 2)) ≤
      (S.filter (fun x => spokes G H x = 8)).card at hBudget
    rw [he,show (I ∩ U).card = 4 from hk] at hBudget
    have hOne := single_le_sum (s := Y) (f := fun x => 2 - bareContacts G S x)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hy,hyI⟩ : y ∈ Y)
    change 4 + (∑ x ∈ S, (7 - spokes G H x)) + (∑ x ∈ Y, (2 - bareContacts G S x)) + _ ≤ 4 at hBudget
    change 2 ≤ bareContacts G S y
    omega

#print axioms noP_four_hubs_maximum_crossings
end Erdos151.Order67.ThirteenHighThirteen