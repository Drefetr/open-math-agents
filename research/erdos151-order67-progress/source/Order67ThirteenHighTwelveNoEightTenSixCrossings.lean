import Order67ThirteenHighTwelveNoEightTenSixSuccessor

/-! The D successor saturates the high crossing budget. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_no_eight_ten_six_successor_omitted_high_contacts
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {w y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hwH : w ∈ H) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hI11 : I.card = 11) (hWidth : (I ∩ H).card = 6)
    (hRet : 5 ≤ bareContacts G (I \ H) w) (hTotal : 9 ≤ bareContacts G I w)
    (hTypes : ∀ x ∈ I ∩ H, (bareDegree G x = 9 ∧ spokes G H x = 7) ∨
      (bareDegree G x = 10 ∧ spokes G H x = 6))
    (hTwo : ((I ∩ H).filter (fun x => spokes G H x = 6)).card = 2)
    (hyH : y ∈ H) (hyI : y ∉ I) (hyw : y ≠ w) :
    bareContacts G (I ∩ H) y = 2 := by
  let T := I ∩ H
  have hwI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) w)
  have hDelta : (∑ x ∈ T, (7 - spokes G H x)) = 2 := by
    calc
      _ = ∑ x ∈ T, (if spokes G H x = 6 then 1 else 0) := by
        apply sum_congr rfl
        intro x hx
        rcases hTypes x hx with hp | hp <;> simp [hp.2]
      _ = (T.filter (fun x => spokes G H x = 6)).card := by rw [← sum_filter]; simp
      _ = 2 := hTwo
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨ hwH, hwI ⟩)
  change effective G I + bareContacts G (I \ H) w + spokeDeficit G H I +
    markedShortage G H I w ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hBudget
  have hDef : spokeDeficit G H I = T.card + ∑ x ∈ T, (7 - spokes G H x) := by
    unfold spokeDeficit
    change (∑ x ∈ T, (8 - spokes G H x)) = _
    calc
      _ = ∑ x ∈ T, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have hs := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  change effective G I + bareContacts G (I \ H) w + spokeDeficit G H I +
    markedShortage G H I w ≤ 5 * I.card + 2 * H.card + T.card at hBudget
  rw [hI11, hH, hDef, hDelta] at hBudget
  have hShort : markedShortage G H I w = 0 := by omega
  have hyTerm := single_le_sum (s := (H \ I).erase w)
    (f := fun x => 2 - bareContacts G T x) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨ hyw, mem_sdiff.mpr ⟨ hyH, hyI ⟩ ⟩)
  change 2 - bareContacts G T y ≤ markedShortage G H I w at hyTerm
  have hLower : 2 ≤ bareContacts G T y := by omega
  have hEx := sum_le_sum_of_subset_of_nonneg (s := ({w,y} : Finset (Fin 67))) (t := univ \ I)
    (f := fun x => bareContacts G I x - 2)
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_sdiff.mpr ⟨ mem_univ _, by assumption ⟩) (by intros; omega)
  simp [Ne.symm hyw] at hEx
  have hRawBound := rank_twelve_no_eight_raw_deficit_bound c hH hAlpha hSpokes (I := I)
  change (∑ x ∈ I, bareDegree G x) ≤ 5 * I.card + 4 * T.card +
    (∑ x ∈ T, (7 - spokes G H x)) at hRawBound
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hSub := card_le_card (filter_subset_filter (Bare G y) (show T ⊆ I from inter_subset_left))
  change bareContacts G T y ≤ bareContacts G I y at hSub
  change T.card = 6 at hWidth
  change bareContacts G T y = 2
  omega

#print axioms rank_twelve_no_eight_ten_six_successor_omitted_high_contacts
end Erdos151.Order67
