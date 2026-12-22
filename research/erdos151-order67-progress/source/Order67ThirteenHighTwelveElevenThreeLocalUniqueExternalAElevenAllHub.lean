import Order67ThirteenHighTwelveElevenThreeLocalUniqueExternalAElevenHub
import Order67ThirteenHighTwelveElevenThreeLocalUniqueOmitTenHighSum

/-! A selected low-spoke grade-ten high leaves at most three hub contacts. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_external_a_eleven_hub_contacts_always
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u w q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hwH : w ∈ H) (hwu : w ≠ u)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (huJ : u ∉ J)
    (hRet : 5 ≤ bareContacts G (J \ H) w) (hTotal : 7 ≤ bareContacts G J w)
    (hqW : q ∈ (H \ bareRow G u).erase u) (hq10 : bareDegree G q = 10) (hq5 : spokes G H q ≤ 5) :
    bareContacts G J u ≤ 3 := by
  by_cases hqJ : q ∈ J
  · exact rank_twelve_eleven_three_unique_hub_external_a_eleven_hub_contacts
      c hH hAlpha hSpokes huH hu11 hu3 hUnique hwH hwu hJ hLocal hJ11 hWidth huJ hRet hTotal
      (mem_inter.mpr ⟨hqJ, (mem_sdiff.mp (mem_of_mem_erase hqW)).1⟩) hq10 hq5
  let T := J ∩ H
  have huT : u ∉ T := fun hx => huJ (mem_inter.mp hx).1
  have hqT : q ∉ T := fun hx => hqJ (mem_inter.mp hx).1
  have hHigh := rank_twelve_eleven_three_unique_hub_off_hub_high_sum_omit_ten
    c hH hAlpha hSpokes huH hu11 hu3 hUnique hqW hq10 hqT (inter_subset_right : T ⊆ H) huT
  change (∑ x ∈ T, bareDegree G x) ≤ 9 * T.card + 1 at hHigh
  have hLow := sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hwJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) w)
  have hEx := sum_le_sum_of_subset_of_nonneg (s := ({w,u} : Finset (Fin 67))) (t := univ \ J)
    (f := fun x => bareContacts G J x - 2)
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_sdiff.mpr ⟨ mem_univ _, by assumption ⟩) (by intros; omega)
  simp [hwu] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  change T.card = 6 at hWidth
  omega

#print axioms rank_twelve_eleven_three_unique_hub_external_a_eleven_hub_contacts_always
end Erdos151.Order67
