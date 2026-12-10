import Order67ThirteenHighTwelveElevenFourUniqueCrossExcess

/-! The tight external D successor selects exactly two D highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_twelve_eleven_four_external_d_successor_two_d
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (hwH : w ∈ H) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hI11 : I.card = 11) (hWidth : (I ∩ H).card = 6)
    (hRet : 5 ≤ bareContacts G (I \ H) w) (hTotal : 9 ≤ bareContacts G I w)
    (hTypes : ∀ x ∈ I ∩ H, (bareDegree G x = 9 ∧ spokes G H x = 7) ∨
      (bareDegree G x = 10 ∧ spokes G H x = 6)) :
    ((I ∩ H).filter (fun x => spokes G H x = 6)).card = 2 := by
  let T := I ∩ H
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hwH hI hI11 hRet
  change (∑ x ∈ T, (7 - spokes G H x)) ≤ 2 at hDelta
  have hBound := rank_twelve_no_eight_raw_deficit_bound c hH hAlpha hSpokes (I := I)
  change (∑ x ∈ I, bareDegree G x) ≤ 5 * I.card + 4 * T.card +
    (∑ x ∈ T, (7 - spokes G H x)) at hBound
  change T.card = 6 at hWidth
  have hwI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) w)
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ mem_univ _, hwI ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hDeltaEq : (∑ x ∈ T, (7 - spokes G H x)) = 2 := by omega
  have hIndicator : (∑ x ∈ T, (7 - spokes G H x)) =
      (T.filter (fun x => spokes G H x = 6)).card := by
    calc
      _ = ∑ x ∈ T, (if spokes G H x = 6 then 1 else 0) := by
        apply sum_congr rfl
        intro x hx
        rcases hTypes x hx with hh | hh <;> simp [hh.2]
      _ = _ := by rw [← sum_filter]; simp
  change (T.filter (fun x => spokes G H x = 6)).card = 2
  omega

#print axioms rank_twelve_eleven_four_external_d_successor_two_d
end Erdos151.Order67
