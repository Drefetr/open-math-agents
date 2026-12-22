import Order67ThirteenHighTwelveElevenFourUniqueExternalD

/-! A retained D successor leaves no excess at the omitted eleven hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_twelve_eleven_four_external_d_successor_hub_contacts
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (hwH : w ∈ H) (hwu : w ≠ u) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hI11 : I.card = 11) (hWidth : (I ∩ H).card ≤ 6) (huI : u ∉ I)
    (hRet : 5 ≤ bareContacts G (I \ H) w) (hTotal : 9 ≤ bareContacts G I w) :
    bareContacts G I u ≤ 2 := by
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hwH hI hI11 hRet
  have hBound := rank_twelve_no_eight_raw_deficit_bound c hH hAlpha hSpokes (I := I)
  have hwI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) w)
  have hEx := sum_le_sum_of_subset_of_nonneg (s := ({w,u} : Finset (Fin 67))) (t := univ \ I)
    (f := fun x => bareContacts G I x - 2)
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_sdiff.mpr ⟨ mem_univ _, by assumption ⟩) (by intros; omega)
  simp [hwu] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  omega

#print axioms rank_twelve_eleven_four_external_d_successor_hub_contacts
end Erdos151.Order67
