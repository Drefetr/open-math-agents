import Order67ThirteenHighNineGradeSevenBudget
import Order67TenHighGradeSeven
import Order67ElevenHighNineGradeSix

/-!
# Reducing the thirteen-high grade-seven exclusion to a spoke bound

Reference: `Erdos 151 Order 67 Proof.md`, lines 3300-3326.

The last line of the grade-seven argument at thirteen highs is a budget close:
once every grade-seven high has at most one low bare spoke, the two budget
inequalities of `thirteen_nine_grade_seven_budgets` force the global bare excess
to be at most two, and `grade_seven_impossible_of_nine_excess_le_two` excludes
the grade.

This module isolates that reduction.  The single remaining input is
`thirteen_nine_grade_seven_spokes_le_one`, the exclusion of the `t ≤ 5`
high-spoke cases, which is the content of the preceding lines of the reference.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem selected_bare_high_neighbors_omitted_budget {I : Finset (Fin 67)} {v : Fin 67}
    (hI : G.IsIndepSet I) (hv : v ∈ I) : H.filter (Bare G v) ⊆ H \ I := by
  intro w hw
  obtain ⟨hwH, hvw⟩ := mem_filter.mp hw
  exact mem_sdiff.mpr ⟨hwH, fun h => hI hv h hvw.1.ne hvw.1⟩

open Classical in
/-- At thirteen highs, if every grade-seven high has at most one low bare spoke,
then every independent nine-set has bare excess at most two. -/
theorem thirteen_nine_excess_le_two_of_grade_seven_spokes_le_one
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSevenSpoke : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 1)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
    (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤ 2 := by
  by_contra! hExcess
  let S := I ∩ H
  let T := S.filter fun v => bareDegree G v = 7
  obtain ⟨hRaw, hMark⟩ := thirteen_nine_grade_seven_budgets hG hNo14 hH hAlpha hLowGrade
    hSpokes hGrade (d := 5) (fun v hv hv7 => by have := hSevenSpoke v hv hv7; omega) hI hI9
  change 52 + (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤ 45 + S.card + T.card at hRaw
  change 52 + S.card + 5 * T.card ≤ 71 at hMark
  have hS9 : S.card ≤ 9 := (card_le_card inter_subset_left).trans_eq hI9
  have hHigh : (H \ I).card + S.card = 13 := by
    rw [show S = H ∩ I from inter_comm I H, card_sdiff_add_card_inter, hH]
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨hxS, hx7⟩ := mem_filter.mp hx
  have hxH : x ∈ H := (mem_inter.mp hxS).2
  have hSpoke := hSevenSpoke x hxH hx7
  have hSplit := bare_grade_spoke_split (G := G) (H := H) x
  have hSend : 6 ≤ bareContacts G H x := by omega
  have hOmit : 6 ≤ (H \ I).card := hSend.trans (card_le_card
    (selected_bare_high_neighbors_omitted_budget (H := H) hI (mem_inter.mp hxS).1))
  omega

#print axioms thirteen_nine_excess_le_two_of_grade_seven_spokes_le_one

open Classical in
/-- At thirteen highs, if every grade-seven high has at most one low bare spoke,
then no high has bare degree seven. -/
theorem thirteen_nine_bare_grade_le_six_of_spokes_le_one
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSevenSpoke : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 1) :
    ∀ v ∈ H, bareDegree G v ≤ 6 := by
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  intro v hv
  by_contra! hBig
  have hv7 : bareDegree G v = 7 := by have := hGrade v hv; omega
  exact TenHighThirteen.grade_seven_impossible_of_nine_excess_le_two hG hDegree hAlpha
    (fun _ hI hI9 => thirteen_nine_excess_le_two_of_grade_seven_spokes_le_one
      hG hNo14 hH hAlpha hLowGrade hSpokes hGrade hSevenSpoke hI hI9) hv7

#print axioms thirteen_nine_bare_grade_le_six_of_spokes_le_one

end Erdos151.Order67.ElevenHighThirteen
