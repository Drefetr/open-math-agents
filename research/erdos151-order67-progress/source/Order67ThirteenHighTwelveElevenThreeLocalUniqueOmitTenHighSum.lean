import Order67ThirteenHighTwelveElevenThreeLocalUniqueExternalTwoTens

/-! Off-hub selected highs have grade sum at most nine each plus two. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_off_hub_high_sum_omit_ten
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hq : q ∈ (H \ bareRow G u).erase u) (hq10 : bareDegree G q = 10) (hqT : q ∉ T)
    (hSub : T ⊆ H) (huT : u ∉ T) :
    (∑ x ∈ T, bareDegree G x) ≤ 9 * T.card + 1 := by
  let W := (H \ bareRow G u).erase u
  let P := W.filter (fun x => bareDegree G x = 10)
  have hP : P.card ≤ 2 := rank_twelve_eleven_three_unique_hub_external_tens_at_most_two
    c hH hAlpha hSpokes huH hu11 hu3 hUnique
  have hqP : q ∈ P := mem_filter.mpr ⟨hq, hq10⟩
  have hPminus : (P.erase q).card ≤ 1 := by
    rw [card_erase_of_mem hqP]
    omega
  have hEach : ∀ x ∈ T, bareDegree G x ≤ 9 + (if x ∈ P then 1 else 0) := by
    intro x hx
    have hxH := hSub hx
    have hxu : x ≠ u := fun he => huT (he ▸ hx)
    have hc := hUnique x hxH hxu
    by_cases hx10 : bareDegree G x = 10
    · have hxB : x ∉ bareRow G u := by
        intro hxB
        exact rank_twelve_eleven_three_unique_hub_no_old_ten c hH hAlpha hSpokes
          huH hu11 hu3 hUnique (mem_inter.mpr ⟨ hxB, hxH ⟩) hx10
      have hxP : x ∈ P := mem_filter.mpr ⟨ mem_erase.mpr ⟨ hxu, mem_sdiff.mpr ⟨ hxH, hxB ⟩ ⟩, hx10 ⟩
      simp [hxP, hx10]
    · by_cases hxP : x ∈ P <;> simp [hxP] <;> omega
  have hh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hh
  have he : (∑ x ∈ T, if x ∈ P then 1 else 0) = (T.filter (fun x => x ∈ P)).card := by
    rw [← sum_filter]
    simp
  rw [he] at hh
  have hCount : (T.filter (fun x => x ∈ P)).card ≤ (P.erase q).card := by
    apply card_le_card
    intro x hx
    have hxT := (mem_filter.mp hx).1
    have hxP := (mem_filter.mp hx).2
    have hxq : x ≠ q := fun he => hqT (he ▸ hxT)
    exact mem_erase.mpr ⟨hxq, hxP⟩
  omega

#print axioms rank_twelve_eleven_three_unique_hub_off_hub_high_sum_omit_ten
end Erdos151.Order67
