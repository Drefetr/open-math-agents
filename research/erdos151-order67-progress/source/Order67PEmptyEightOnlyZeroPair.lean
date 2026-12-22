import Order67PEmptyEightOnePairComplete
import Order67PEmptyEightTwoPairs
import Order67PEmptyEightMixedZeroPairProfile

/-! The sole remaining eight-hub profile has three doubles and two singles. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_only_zero_pair_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let N0 := X.filter fun x => bareContacts G U x = 0
    let N1 := X.filter fun x => bareContacts G U x = 1
    let N2 := X.filter fun x => bareContacts G U x = 2
    (∀ u ∈ U, bareContacts G H u = 1) ∧
    (∀ u ∈ U, ∀ v ∈ U, ¬ Bare G u v) ∧
    N0.card = 0 ∧ N1.card = 2 ∧ N2.card = 3 := by
  intro U X N0 N1 N2
  obtain ⟨a,ha,b,hb,hab⟩ := (noP_eight_forced_mixed_configuration hG hNo14 hH hLow hSpokes hAlpha hP hCount).1
  obtain ⟨haH,ha8⟩ := mem_filter.mp ha
  obtain ⟨hbH,hbU⟩ := mem_sdiff.mp hb
  have hb8 : spokes G H b ≠ 8 := fun h => hbU (mem_filter.mpr ⟨hbH,h⟩)
  have hOne (x : Fin 67) (hx : x ∈ U) : bareContacts G H x = 1 :=
    noP_eight_all_hubs_have_one_bare_high_contact hG hNo14 hH hLow hSpokes hAlpha hP hCount
      x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  obtain ⟨m,_,hInc,hShape⟩ := noP_eight_m_zero_pairs_profile_023 hG hNo14 hH hLow hSpokes hAlpha hP hCount
    haH ha8 hbH hb8 hab.1
  change 2 * m + (∑ x ∈ X, bareContacts G U x) = 8 at hInc
  change
    (m = 0 ∧ ((N0.card = 1 ∧ N1.card = 0 ∧ N2.card = 4) ∨
      (N0.card = 0 ∧ N1.card = 2 ∧ N2.card = 3))) ∨
    (m = 1 ∧ ((N0.card = 2 ∧ N1.card = 0 ∧ N2.card = 3) ∨
      (N0.card = 1 ∧ N1.card = 2 ∧ N2.card = 2) ∨
      (N0.card = 0 ∧ N1.card = 4 ∧ N2.card = 1))) ∨
    (m = 2 ∧ ((N0.card = 3 ∧ N1.card = 0 ∧ N2.card = 2) ∨
      (N0.card = 2 ∧ N1.card = 2 ∧ N2.card = 1) ∨
      (N0.card = 1 ∧ N1.card = 4 ∧ N2.card = 0))) at hShape
  rcases hShape with ⟨hm,h|h⟩ | ⟨rfl,h⟩ | ⟨rfl,_⟩
  · have hNoPair := noP_eight_zero_pair_incidence_forces_no_hub_pair hH hCount hOne hm hInc
    have hProfile (x : Fin 67) (hx : x ∈ X) : bareContacts G U x = 0 ∨ bareContacts G U x = 2 := by
      have hb := noP_eight_mixed_leaf_center_bound hG hNo14 hH hLow hSpokes hAlpha hP hCount hx
      change bareContacts G U x ≤ 2 at hb
      have hno : bareContacts G U x ≠ 1 := fun het => by
        have hp : 0 < N1.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,het⟩⟩
        omega
      omega
    exact (noP_eight_four_star_profile_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (fun x hx hx8 => hOne x (mem_filter.mpr ⟨hx,hx8⟩))
      (fun x hx hx8 y hy hy8 => hNoPair x (mem_filter.mpr ⟨hx,hx8⟩) y (mem_filter.mpr ⟨hy,hy8⟩))
      hProfile h haH ha8 hbH hb8 hab.1).elim
  · exact ⟨hOne,noP_eight_zero_pair_incidence_forces_no_hub_pair hH hCount hOne hm hInc,h⟩
  · exact (noP_eight_one_pair_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount hInc h).elim
  · exact (noP_eight_two_pairs_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount hInc).elim

#print axioms noP_eight_only_zero_pair_profile
end Erdos151.Order67.ThirteenHighThirteen
