import Order67ThirteenHighTwelveElevenThreeLocalUniqueHighSum

/-! A marked local ten omitting the unique hub cannot retain eight contacts. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_local_ten_eight_contacts
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (huI : u ∉ I) (hWidth : (I ∩ H).card ≤ 4)
    (hwI : w ∉ I) (hTotal : 8 ≤ bareContacts G I w) : False := by
  let T := I ∩ H
  have huT : u ∉ T := fun hx => huI (mem_inter.mp hx).1
  have hHigh := rank_twelve_eleven_three_unique_hub_off_hub_high_sum
    c hH hAlpha hSpokes huH hu11 hu3 hUnique (inter_subset_right : T ⊆ H) huT
  change (∑ x ∈ T, bareDegree G x) ≤ 9 * T.card + 2 at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ mem_univ _, hwI ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change T.card ≤ 4 at hWidth
  omega

#print axioms rank_twelve_eleven_three_unique_hub_no_local_ten_eight_contacts
end Erdos151.Order67
