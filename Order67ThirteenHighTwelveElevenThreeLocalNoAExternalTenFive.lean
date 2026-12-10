import Order67ThirteenHighTwelveElevenThreeLocalNoANoExternalD

/-! An external (10,5) high sees all other external highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_local_no_a_no_old_ten_external_ten_five_sees_others
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hNoA : ∀ x ∈ bareRow G u ∩ H, ¬ (bareDegree G x = 9 ∧ spokes G H x = 7))
    (hw : w ∈ (H \ bareRow G u).erase u) (hw10 : bareDegree G w = 10)
    (hw5 : spokes G H w = 5) :
    ∀ x ∈ ((H \ bareRow G u).erase u).erase w, Bare G w x := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have hCross := rank_twelve_eleven_three_local_row_without_nine_seven_exact_crossings c hH hAlpha hSpokes
    huH hu11 hu3 hNoA
  have hOld2 : bareContacts G S w = 2 := hCross.2 w hw
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hw)).1
  have hwB := (mem_sdiff.mp (mem_of_mem_erase hw)).2
  have hCut := (bare_row_cut (G := G) (H := H) w).1
  have hCut2 := (bare_row_cut (G := G) (H := H) w).2
  change (bareRow G w ∩ H).card + spokes G H w = bareDegree G w at hCut
  change (bareRow G w ∩ H).card = bareContacts G H w at hCut2
  have hOldEq : bareContacts G S w = bareContacts G (H ∩ B) w := by rw [inter_comm H B]
  have hPart := bareContacts_partition (I := H) (H := B) (G := G) w
  rw [← hOldEq] at hPart
  have hOuterEq : bareContacts G (H \ B) w = bareContacts G W w := by
    unfold bareContacts
    congr 1
    ext x
    simp only [W, mem_filter, mem_erase, mem_sdiff]
    constructor
    · rintro ⟨⟨hxH, hxB⟩, hwx⟩
      have hxu : x ≠ u := by
        intro he
        subst x
        exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwx.1.symm, fun ⟨a, hua, hwa⟩ => hwx.2 ⟨a, hwa, hua⟩⟩⟩)
      exact ⟨⟨hxu, hxH, hxB⟩, hwx⟩
    · rintro ⟨⟨_, hxH, hxB⟩, hwx⟩
      exact ⟨⟨hxH, hxB⟩, hwx⟩
  have hW3 : bareContacts G W w = 3 := by omega
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS8 : S.card = 8 := by
    have hh := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hh
    omega
  have hOutside : (H \ B).card = 5 := by
    have hh := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hh
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hErase3 : (W.erase w).card = 3 := by rw [card_erase_of_mem hw, hW4]
  have hSub : W.filter (Bare G w) ⊆ W.erase w := by
    intro x hx
    exact mem_erase.mpr ⟨Ne.symm (mem_filter.mp hx).2.1.ne, (mem_filter.mp hx).1⟩
  have heq : W.filter (Bare G w) = W.erase w := eq_of_subset_of_card_le hSub (by
    change (W.erase w).card ≤ bareContacts G W w
    omega)
  intro x hx
  exact (mem_filter.mp (heq.symm ▸ hx)).2

#print axioms rank_twelve_eleven_three_local_no_a_no_old_ten_external_ten_five_sees_others
end Erdos151.Order67
