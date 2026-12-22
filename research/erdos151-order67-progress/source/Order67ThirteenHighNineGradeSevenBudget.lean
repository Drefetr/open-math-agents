import Order67ThirteenHighNineGradeSevenTypes

/-!
# Budget inequalities for a grade-seven high at thirteen highs

Reference: `Erdos 151 Order 67 Proof.md`, lines 3300-3322.

This is the thirteen-high analogue of `twelve_nine_grade_seven_budgets`.  For an
independent nine-set `I`, writing `S = I ∩ H` and `T` for the grade-seven highs
inside `S`, the effective floor `52` gives

* `52 + excess ≤ 45 + |S| + |T|`, and
* `52 + |S| + d * |T| ≤ 71`

where `d` is any uniform slack `spokes + d ≤ 6` available at grade-seven highs.
The constant `71` is the thirteen-high value of `5(9 - |S|) + 6|S| + 2(13 - |S|)`.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- The two grade-seven budget inequalities at thirteen highs. -/
theorem thirteen_nine_grade_seven_budgets
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    {d : Nat} (hSeven : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v + d ≤ 6)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
    let S := I ∩ H
    let T := S.filter fun v => bareDegree G v = 7
    52 + (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤ 45 + S.card + T.card ∧
      52 + S.card + d * T.card ≤ 71 := by
  let S := I ∩ H
  let T := S.filter fun v => bareDegree G v = 7
  change 52 + (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤ 45 + S.card + T.card ∧
    52 + S.card + d * T.card ≤ 71
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hHigh : (H \ I).card + S.card = 13 := by
    rw [show S = H ∩ I from inter_comm I H, card_sdiff_add_card_inter, hH]
  have hFloor := effective_floor_at_local_nine hG hNo14 hI
    (ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)) hI9
  change 52 ≤ effective G I at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  change (∑ v ∈ I \ H, bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hSplit
  have hLow : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := I \ H) (fun v hv => hLowGrade v (mem_sdiff.mp hv).2)
  have hRawGrade : (∑ v ∈ S, bareDegree G v) ≤ 6 * S.card + T.card := by
    have hAt (v : Fin 67) (hv : v ∈ S) :
        bareDegree G v ≤ 6 + if bareDegree G v = 7 then 1 else 0 := by
      have := hGrade v (mem_inter.mp hv).2
      split <;> omega
    have hCap := sum_le_sum hAt
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hCap
    simpa [T, Nat.mul_comm] using hCap
  have hSpokeGrade : (∑ v ∈ S, spokes G H v) + d * T.card ≤ 6 * S.card := by
    have hAt (v : Fin 67) (hv : v ∈ S) :
        spokes G H v + (if bareDegree G v = 7 then d else 0) ≤ 6 := by
      split
      · exact hSeven v (mem_inter.mp hv).2 (by assumption)
      · simpa using hSpokes v (mem_inter.mp hv).2
    have hCap := sum_le_sum hAt
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul] at hCap
    simpa [T, Nat.mul_comm] using hCap
  have hPack := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => hLowGrade v (mem_sdiff.mp hv).2)
  change effective G I + _ ≤ 5 * (I \ H).card + (∑ v ∈ S, spokes G H v) +
    2 * (H \ I).card at hPack
  constructor <;> omega

#print axioms thirteen_nine_grade_seven_budgets

end Erdos151.Order67.ElevenHighThirteen
