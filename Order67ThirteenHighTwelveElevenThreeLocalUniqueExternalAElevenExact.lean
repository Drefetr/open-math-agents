import Order67ThirteenHighTwelveElevenThreeLocalUniqueExternalAElevenSaturated

/-! The external A eleven retains all three other external highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_external_a_eleven_exact_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u w s q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hw : w ∈ (H \ bareRow G u).erase u) (hw9 : bareDegree G w = 9)
    (hw7 : spokes G H w = 7) (hs : s ∈ bareRow G u ∩ H) (hws : Bare G w s)
    (hq : q ∈ (H \ bareRow G u).erase u) (hq10 : bareDegree G q = 10)
    (hq5 : spokes G H q ≤ 5) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 11 ∧
      (J ∩ H).card = 6 ∧ u ∉ J ∧ (bareRow G w ∩ H) ⊆ J ∧
      5 ≤ bareContacts G (J \ H) w ∧ 7 ≤ bareContacts G J w ∧
      ((H \ bareRow G u).erase u).erase w ⊆ J ∧
      (∀ x ∈ (J ∩ H).erase q, bareDegree G x = 9 ∧ spokes G H x = 7) := by
  obtain ⟨ J, hJ, hLocal, hJ11, hJ6, huJ, hKeep, hRet, hTotal ⟩ :=
    rank_twelve_eleven_three_unique_hub_external_a_eleven c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hw hw9 hw7 hs hws
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let T := J ∩ H
  let A := T ∩ B
  let E := T \ B
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hw)).1
  have hwu := ne_of_mem_erase hw
  have hwJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) w)
  have hHub := rank_twelve_eleven_three_unique_hub_external_a_eleven_hub_contacts_always
    c hH hAlpha hSpokes huH hu11 hu3 hUnique hwH hwu hJ hLocal hJ11 hJ6 huJ hRet hTotal hq hq10 hq5
  have hA3 : A.card ≤ 3 := by
    have hh : A ⊆ J.filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨ (mem_inter.mp (mem_inter.mp hx).1).1, (mem_filter.mp (mem_inter.mp hx).2).2 ⟩
    have hc := card_le_card hh
    change A.card ≤ bareContacts G J u at hc
    omega
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS8 : S.card = 8 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨ huH, huB ⟩), hOutside]
  have hW3 : (W.erase w).card = 3 := by rw [card_erase_of_mem hw, hW4]
  have hSub : E ⊆ W.erase w := by
    intro x hx
    have hxT := (mem_sdiff.mp hx).1
    have hxJ := (mem_inter.mp hxT).1
    have hxH := (mem_inter.mp hxT).2
    have hxu : x ≠ u := fun he => huJ (he ▸ hxJ)
    have hxw : x ≠ w := fun he => hwJ (he ▸ hxJ)
    exact mem_erase.mpr ⟨ hxw, mem_erase.mpr ⟨ hxu, mem_sdiff.mpr ⟨ hxH, (mem_sdiff.mp hx).2 ⟩ ⟩ ⟩
  have hCards := card_sdiff_add_card_inter T B
  change E.card + A.card = T.card at hCards
  change T.card = 6 at hJ6
  have hEq : E = W.erase w := eq_of_subset_of_card_le hSub (by omega)
  have hAll : W.erase w ⊆ J := by
    intro x hx
    have hxE : x ∈ E := hEq.symm ▸ hx
    exact (mem_inter.mp (mem_sdiff.mp hxE).1).1
  have hA3lower : 3 ≤ A.card := by
    have hEbound := card_le_card hSub
    omega
  have hHub3 : 3 ≤ bareContacts G J u := by
    have hh : A ⊆ J.filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_filter.mp (mem_inter.mp hx).2).2⟩
    have hc := card_le_card hh
    change A.card ≤ bareContacts G J u at hc
    omega
  have hqw : q ≠ w := by intro he; subst q; omega
  have hqJ : q ∈ J := hAll (mem_erase.mpr ⟨hqw, hq⟩)
  have hqH := (mem_sdiff.mp (mem_of_mem_erase hq)).1
  have hSat := rank_twelve_eleven_three_unique_hub_external_a_eleven_saturated
    c hH hAlpha hSpokes huH hu11 hu3 hUnique hwH hwu hJ hLocal hJ11 hJ6 huJ hRet hTotal
    (mem_inter.mpr ⟨hqJ, hqH⟩) hq10 hq5 hHub3
  exact ⟨J, hJ, hLocal, hJ11, hJ6, huJ, hKeep, hRet, hTotal, hAll, hSat⟩


#print axioms rank_twelve_eleven_three_unique_hub_external_a_eleven_exact_profile
end Erdos151.Order67
