import Order67ThirteenHighTwelveElevenThreeTwoHighGradeCap

/-! Local ten probes retaining six low spokes are impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_two_high_no_local_ten_four_highs_six_low
    {G : SimpleGraph (Fin 67)} {H J I : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hRet : 6 ≤ bareContacts G (I \ H) q)
    (hTotal : 8 ≤ bareContacts G I q) : False := by
  let T := I ∩ H
  have hEach : ∀ x ∈ T, bareDegree G x ≤ 9 + (if x = u then 2 else 0) := by
    intro x hx
    by_cases he : x = u
    · subst x
      simp [hu11]
    · have hh := rank_twelve_eleven_three_two_high_grade_cap_away_from_hub c hH hAlpha hSpokes
        huH hu11 hu3 hJ hStep (mem_inter.mp hx).2 he
      simp [he, hh]
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hHigh
  simp only [sum_const, smul_eq_mul] at hHigh
  have hUCard : (T.filter (· = u)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact ((mem_filter.mp ha).2).trans ((mem_filter.mp hb).2).symm
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hqI := omitted_of_positive_low_contacts (H := H) hI (by omega : 0 < bareContacts G (I \ H) q)
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change T.card ≤ 4 at hWidth
  omega

#print axioms rank_twelve_eleven_three_two_high_no_local_ten_four_highs_six_low
end Erdos151.Order67
