import Order67ThirteenHighTwelveElevenFourUniqueExternalThreeUnique

/-! A rich external triple has one (10,5) high and two grade-nine highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_four_unique_hub_external_triple_profile
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hT3 : T.card = 3) (hInd : G.IsIndepSet T)
    (hSub : T ⊆ (H \ bareRow G u).erase u)
    (hSum : 28 ≤ ∑ x ∈ T, bareDegree G x) :
    ∃ q ∈ T, bareDegree G q = 10 ∧ spokes G H q = 5 ∧
      bareContacts G (bareRow G u ∩ H) q = 3 ∧
      ∀ x ∈ T.erase q, bareDegree G x = 9 := by
  let S := bareRow G u ∩ H
  let W := (H \ bareRow G u).erase u
  have hCap : ∀ x ∈ T, bareDegree G x ≤ 10 := by
    intro x hx
    have hxW := hSub hx
    exact hUnique x (mem_sdiff.mp (mem_of_mem_erase hxW)).1 (ne_of_mem_erase hxW)
  have hSome : ∃ q ∈ T, bareDegree G q = 10 := by
    by_contra hn
    push Not at hn
    have hh : ∀ x ∈ T, bareDegree G x ≤ 9 := by
      intro x hx
      have hc := hCap x hx
      have hn10 := hn x hx
      omega
    have hs := sum_le_sum hh
    rw [sum_const, smul_eq_mul, hT3] at hs
    omega
  obtain ⟨ q, hqT, hq10 ⟩ := hSome
  have hqW := hSub hqT
  have hqProf := rank_twelve_eleven_four_unique_hub_triple_ten_three_old c hH hAlpha hSpokes
    huH hu11 hu4 hUnique hT3 hInd hSub hqT hq10
  have hCross := rank_twelve_eleven_four_unique_hub_external_crossing_excess c hH hAlpha hSpokes
    huH hu11 hu4 hUnique
  change (∑ x ∈ W, (bareContacts G S x - 2)) ≤ 1 at hCross
  have hqEx := single_le_sum (s := W) (f := fun x => bareContacts G S x - 2)
    (fun _ _ => Nat.zero_le _) hqW
  have hqLower := hqProf.1
  change 3 ≤ bareContacts G S q at hqLower
  have hq3 : bareContacts G S q = 3 := by omega
  have hEach : ∀ x ∈ T.erase q, bareDegree G x ≤ 9 := by
    intro x hx
    have hxq := ne_of_mem_erase hx
    have hxT := mem_of_mem_erase hx
    have hxW := hSub hxT
    have hc := hCap x hxT
    by_contra hn
    have hx10 : bareDegree G x = 10 := by omega
    have hxProf := rank_twelve_eleven_four_unique_hub_triple_ten_three_old c hH hAlpha hSpokes
      huH hu11 hu4 hUnique hT3 hInd hSub hxT hx10
    have he := rank_twelve_eleven_four_unique_hub_external_three_old_unique c hH hAlpha hSpokes
      huH hu11 hu4 hUnique hxW hqW hxProf.1 hqProf.1
    exact hxq he
  have hTwo : (T.erase q).card = 2 := by rw [card_erase_of_mem hqT, hT3]
  have hUpper := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hTwo] at hUpper
  have hSplit := sum_erase_add T (fun x => bareDegree G x) hqT
  have hEq : (∑ x ∈ T.erase q, bareDegree G x) = ∑ _x ∈ T.erase q, 9 := by
    simp only [sum_const, smul_eq_mul, hTwo]
    omega
  have hAll := (sum_eq_sum_iff_of_le hEach).mp hEq
  exact ⟨ q, hqT, hq10, hqProf.2, hq3, fun x hx => hAll x hx ⟩

#print axioms rank_twelve_eleven_four_unique_hub_external_triple_profile
end Erdos151.Order67
