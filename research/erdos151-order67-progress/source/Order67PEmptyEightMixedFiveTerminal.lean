import Order67PEmptyEightMixedLeafTerminal

/-! Exact degree and shortage equality in a mixed terminal with five selected hubs. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_mixed_five_selected_high_grades
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 8)
    (hGrade : ∀ x ∈ H, 7 ≤ spokes G H x → bareDegree G x ≤ 9)
    (hn : J.card = 12) (ht : (J ∩ H).card = 7)
    (hRaw : 88 ≤ ∑ x ∈ J, bareDegree G x)
    (hDef : (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 0) :
    ∀ x ∈ J ∩ H, bareDegree G x = 9 ∧
      (spokes G H x ≠ 8 → spokes G H x = 7) := by
  let S := J ∩ H
  have hS : S.card = 7 := ht
  have hSL (x : Fin 67) (hx : x ∈ S) : 7 ≤ spokes G H x := by
    have h := single_le_sum (f := fun y => 7 - spokes G H y)
      (fun _ _ => Nat.zero_le _) hx
    change 7 - spokes G H x ≤ ∑ y ∈ J ∩ H, (7 - spokes G H y) at h
    omega
  have hHi (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 9 :=
    hGrade x (mem_inter.mp hx).2 (hSL x hx)
  have hLowSum := sum_le_sum (s := J \ H)
    (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLowSum
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
  rw [sdiff_inter_self_left] at hSplit
  intro x hx
  have hxS : x ∈ S := hx
  have hOther := sum_le_sum (s := S.erase x)
    (fun y hy => hHi y (mem_erase.mp hy).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hxS,hS] at hOther
  have hAll := sum_erase_add S (bareDegree G) hxS
  have hUpper := hHi x hxS
  have hLowSpokes := hSL x hxS
  have hUpperSpokes := hSpokes x (mem_inter.mp hxS).2
  exact ⟨by omega,fun h => by omega⟩

#print axioms noP_eight_mixed_five_selected_high_grades

open Classical in
theorem noP_eight_mixed_five_saturates
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hk : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5)
    (hBudget :
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y -
          (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 10 ≤
        2 * (J ∩ H.filter (fun z => spokes G H z = 8)).card) :
    (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 0 ∧
      ∀ y ∈ (H \ J).erase u,
        (if spokes G H y = 8 then 1 else 2) ≤ bareContacts G (J ∩ H) y := by
  let U := H.filter fun y => spokes G H y = 8
  let W := (H \ J).erase u
  let d (y : Fin 67) := 2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0)
  rw [hk] at hBudget
  change _ + _ + (∑ y ∈ W, d y) + 10 ≤ 2 * 5 at hBudget
  refine ⟨by omega,?_⟩
  intro y hy
  have h1 := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hy
  change d y ≤ ∑ z ∈ W, d z at h1
  have h0 : d y = 0 := by omega
  have hyH := (mem_sdiff.mp (mem_erase.mp hy).2).1
  by_cases h : spokes G H y = 8
  · have hyU : y ∈ U := mem_filter.mpr ⟨hyH,h⟩
    simp only [d,if_pos hyU] at h0
    rw [if_pos h]
    omega
  · have hyU : y ∉ U := fun he => h (mem_filter.mp he).2
    simp only [d,if_neg hyU,Nat.sub_zero] at h0
    rw [if_neg h]
    omega

#print axioms noP_eight_mixed_five_saturates

end Erdos151.Order67.ThirteenHighThirteen
