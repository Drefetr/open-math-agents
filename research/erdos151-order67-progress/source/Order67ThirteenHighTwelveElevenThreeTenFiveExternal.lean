import Order67ThirteenHighTwelveElevenThreeTenFiveTight

/-! The tight eleven successor contains every other external high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_one_new_high_ten_five_eleven_contains_external
    {G : SimpleGraph (Fin 67)} {H J K : Finset (Fin 67)} {u q w x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwJ : w ∉ J)
    (hw10 : bareDegree G w = 10) (hw5 : spokes G H w = 5)
    (hK : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hK11 : K.card = 11)
    (hRet : 4 ≤ bareContacts G (K \ H) w)
    (hStepK : OrdinaryEnlargementStep G (bareRow G w) K)
    (hxW : x ∈ (H \ bareRow G u).erase u) (hxw : x ≠ w) : x ∈ K := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let T := K ∩ H
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hS8 : S.card = 8 := hSat.1
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hOld := rank_twelve_eleven_three_one_new_high_large_omission_successor_retains_three c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ (by omega) hK hStepK
  have huK := hOld.2
  have hwK := omitted_of_positive_low_contacts (H := H) hK (by omega : 0 < bareContacts G (K \ H) w)
  have hT7 := rank_twelve_eleven_three_one_new_high_ten_five_eleven_seven_highs c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hw10 hw5 hK hLocal hK11 hRet hStepK
  change T.card = 7 at hT7
  have hTight := rank_twelve_eleven_three_one_new_high_ten_five_eleven_tight c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hw10 hw5 hK hLocal hK11 hRet hStepK
  have hOldCap : (T ∩ S).card ≤ 4 := by
    have hs : T ∩ S ⊆ K.filter (Bare G u) := by
      intro y hy
      have hyT := (mem_inter.mp hy).1
      have hyS := (mem_inter.mp hy).2
      exact mem_filter.mpr ⟨(mem_inter.mp hyT).1, (mem_filter.mp (mem_inter.mp hyS).1).2⟩
    have hh := card_le_card hs
    change (T ∩ S).card ≤ bareContacts G K u at hh
    omega
  by_contra hxK
  have hwE : w ∈ W := hwW
  have hxE : x ∈ W.erase w := mem_erase.mpr ⟨hxw, hxW⟩
  have hRemain : ((W.erase w).erase x).card = 2 := by
    rw [card_erase_of_mem hxE, card_erase_of_mem hwE, hW4]
  have hSub : T \ S ⊆ (W.erase w).erase x := by
    intro y hy
    have hyT := (mem_sdiff.mp hy).1
    have hyK := (mem_inter.mp hyT).1
    have hyH := (mem_inter.mp hyT).2
    have hyB : y ∉ B := by
      intro hyB
      exact (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨hyB, hyH⟩)
    have hyu : y ≠ u := fun he => huK (he ▸ hyK)
    have hyw : y ≠ w := fun he => hwK (he ▸ hyK)
    have hyx : y ≠ x := fun he => hxK (he ▸ hyK)
    exact mem_erase.mpr ⟨hyx, mem_erase.mpr ⟨hyw, mem_erase.mpr ⟨hyu, mem_sdiff.mpr ⟨hyH, hyB⟩⟩⟩⟩
  have hNewCap := card_le_card hSub
  rw [hRemain] at hNewCap
  have hPart := card_sdiff_add_card_inter T S
  omega

#print axioms rank_twelve_eleven_three_one_new_high_ten_five_eleven_contains_external
end Erdos151.Order67
