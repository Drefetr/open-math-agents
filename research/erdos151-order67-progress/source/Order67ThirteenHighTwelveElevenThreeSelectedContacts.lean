import Order67ThirteenHighTwelveElevenThreeSixContactContradiction

/-! The marked budget saturates every external high in a maximum successor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow spokeDeficit markedShortage)

open Classical in
/-- Each omitted external high has at least two bare contacts among selected highs. -/
theorem rank_twelve_eleven_three_omitted_external_two_selected_contacts
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hwH : w ∈ H) (hwu : w ≠ u) (hwJ : w ∉ J) :
    2 ≤ bareContacts G (J ∩ H) w := by
  let B := bareRow G u
  let S := B ∩ H
  let N := (J ∩ H) \ B
  have hB11 : B.card = 11 := (TwelveHighUpper.bare_row_card u).trans hu11
  have hJ12 : J.card = 12 := by rw [hStep.size, hB11]
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hKeep : S ⊆ J := hSat.2.1
  have hRet2 : bareContacts G (J \ H) u = 2 := hSat.2.2.1
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hLocal := ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve c.fourFree c.no14 hJ hLocal hJ12
  have hBudget := c.marked_budget hJ (mem_sdiff.mpr ⟨huH, huJ⟩)
  change effective G J + bareContacts G (J \ H) u + spokeDeficit G H J +
    markedShortage G H J u ≤ 5 * J.card + 2 * H.card + (J ∩ H).card at hBudget
  have hDef : spokeDeficit G H J = (J ∩ H).card + ∑ x ∈ J ∩ H, (7 - spokes G H x) := by
    unfold spokeDeficit
    calc
      _ = ∑ x ∈ J ∩ H, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have hs := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hJ12, hH, hDef] at hBudget
  have hShort0 : markedShortage G H J u = 0 := by omega
  have hAt := single_le_sum (s := (H \ J).erase u)
    (f := fun x => 2 - bareContacts G (J ∩ H) x) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hwu, mem_sdiff.mpr ⟨hwH, hwJ⟩⟩)
  change 2 - bareContacts G (J ∩ H) w ≤ markedShortage G H J u at hAt
  have hTotal : 2 ≤ bareContacts G (J ∩ H) w := by omega
  exact hTotal

#print axioms rank_twelve_eleven_three_omitted_external_two_selected_contacts
end Erdos151.Order67
