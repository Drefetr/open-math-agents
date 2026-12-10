import Order67ThirteenHighTwelveElevenThreeLocalNoAExternalTenFiveOthers

/-! An external (10,5) high has a local eleven successor omitting the hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_external_ten_five_local_eleven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hw : w ∈ (H \ bareRow G u).erase u) (hw10 : bareDegree G w = 10)
    (hw5 : spokes G H w = 5) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ OrdinaryLocal G I ∧ I.card = 11 ∧
      u ∉ I ∧ 4 ≤ bareContacts G (I \ H) w ∧ 9 ≤ bareContacts G I w ∧
      OrdinaryEnlargementStep G (bareRow G w) I := by
  let C := bareRow G w
  let B := bareRow G u
  let W := (H \ B).erase u
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hw)).1
  have hwB := (mem_sdiff.mp (mem_of_mem_erase hw)).2
  obtain ⟨a, b, hab, haS, hbS, hwa, hwb, ha9, ha6, hb9, hb6⟩ :=
    rank_twelve_eleven_three_local_no_a_no_ten_external_two_nine_six c hH hAlpha hSpokes
      huH hu11 hu3 hNoA hNoTen hw
  have haC : a ∈ C := mem_filter.mpr ⟨mem_univ _, hwa⟩
  have hbC : b ∈ C := mem_filter.mpr ⟨mem_univ _, hwb⟩
  have hGrades : ∀ x ∈ C ∩ H, bareDegree G x ≤ 9 := by
    intro x hx
    have hxC := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hwx := (mem_filter.mp hxC).2
    have hxu : x ≠ u := by
      intro he
      subst x
      exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwx.1.symm, fun ⟨z, huz, hwz⟩ => hwx.2 ⟨z, hwz, huz⟩⟩⟩)
    by_cases hxB : x ∈ B
    · have hh := rank_twelve_eleven_three_local_row_no_nine_seven_or_ten_old_types c hH hAlpha hSpokes
        huH hu11 hu3 hNoA hNoTen
      rcases hh.1 x (mem_inter.mpr ⟨hxB, hxH⟩) with ht | ht <;> omega
    · have hxw : x ≠ w := Ne.symm hwx.1.ne
      have hxW : x ∈ W.erase w := mem_erase.mpr ⟨hxw,
        mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩⟩
      exact rank_twelve_eleven_three_local_no_a_external_ten_five_other_grade_le_nine c hH hAlpha hSpokes
        huH hu11 hu3 hUnique hNoA hw hw10 hw5 hxW
  have hNot : ¬ OrdinaryLocal G C := rank_twelve_ten_five_low_grade_spokes_bare_row_not_local c hw10 hw5 hGrades
  have hC : G.IsIndepSet C := bare_row_independent w
  have hC10 : C.card = 10 := (bare_row_card w).trans hw10
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hC hNot
  have hI11 : I.card = 11 := by rw [hStep.size, hC10]
  have hOld : bareContacts G (C \ H) w = 5 := by
    have he : bareContacts G (C \ H) w = spokes G H w := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [C, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G C w = 10 := by
    change (C.filter (Bare G w)).card = 10
    have he : C.filter (Bare G w) = C := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hC10]
  have hDrop := low_contacts_drop_at_most_one (H := H) w hStep
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) w hStep
  simp only [sdiff_empty] at hAllDrop
  have hRet : 4 ≤ bareContacts G (I \ H) w := by omega
  have hTotal : 9 ≤ bareContacts G I w := by omega
  have hLocal := retained_contacts_local_of_successor_cap hwH hI (k := 2) (by omega)
    (fun K hK hKsize hwK => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hK (by omega) hwK)
  have huI : u ∉ I := by
    intro huI
    have haI : a ∉ I := by
      intro haI
      have hua := (mem_filter.mp (mem_inter.mp haS).1).2.1
      exact hI huI haI hua.ne hua
    have hbI : b ∉ I := by
      intro hbI
      have hub := (mem_filter.mp (mem_inter.mp hbS).1).2.1
      exact hI huI hbI hub.ne hub
    have haLost : a ∈ C \ I := mem_sdiff.mpr ⟨haC, haI⟩
    have hbLost : b ∈ C \ I := mem_sdiff.mpr ⟨hbC, hbI⟩
    exact hab ((card_le_one.mp hStep.lost) a haLost b hbLost)
  exact ⟨I, hI, hLocal, hI11, huI, hRet, hTotal, hStep⟩

#print axioms rank_twelve_eleven_three_unique_hub_no_a_external_ten_five_local_eleven
end Erdos151.Order67
