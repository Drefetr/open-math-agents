import Order67ThirteenHighTwelveNoEightAGradeTenExclusiveBudget

/-! A P-A edge gives an A terminal with zero high-crossing shortage. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_no_eight_p_a_terminal_zero_shortage
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hvp : Bare G v p)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hKeep : (bareRow G v ∩ H) ⊆ J)
    (hRet : 5 ≤ bareContacts G (J \ H) v) :
    markedShortage G H J v = 0 ∧
      ∀ y ∈ H \ J, y ≠ v → 2 ≤ bareContacts G (J ∩ H) y := by
  let T := J ∩ H
  have hpJ : p ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvp⟩, hpH⟩)
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hpTerm := single_le_sum (s := T) (f := fun z => 7 - spokes G H z)
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hpJ, hpH⟩)
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hDef : spokeDeficit G H J = T.card + ∑ z ∈ T, (7 - spokes G H z) := by
    unfold spokeDeficit
    change (∑ z ∈ T, (8 - spokes G H z)) = _
    calc
      _ = ∑ z ∈ T, (1 + (7 - spokes G H z)) := by
        apply sum_congr rfl
        intro z hz
        have hc := hSpokes z (mem_inter.mp hz).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  have hBudget := c.marked_budget hJ (mem_sdiff.mpr ⟨hvH, hvJ⟩)
  change effective G J + bareContacts G (J \ H) v + spokeDeficit G H J + markedShortage G H J v ≤
    5 * J.card + 2 * H.card + T.card at hBudget
  rw [hDef, hJ11, hH] at hBudget
  have hShort : markedShortage G H J v = 0 := by omega
  refine ⟨hShort, ?_⟩
  intro y hy hyv
  have hTerm := single_le_sum (s := (H \ J).erase v) (f := fun z => 2 - bareContacts G T z)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hyv, hy⟩)
  change 2 - bareContacts G T y ≤ markedShortage G H J v at hTerm
  change 2 ≤ bareContacts G T y
  omega

#print axioms rank_twelve_no_eight_p_a_terminal_zero_shortage
end Erdos151.Order67
