import Order67PEmptyEightFourStarExtraction
import Order67PEmptyEightMixedZeroPair
import Order67PEmptyEightMixedNoIsolates
import Order67PEmptyEightMixedMatching

/-! Eliminate the four-double-leaf branch of the isolate-free, zero-pair case. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_m_zero_pairs_profile_023
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    {a b : Fin 67} (ha : a ∈ H) (ha8 : spokes G H a = 8)
    (hb : b ∈ H) (hb8 : spokes G H b ≠ 8) (hab : G.Adj a b) :
    ∃ m : ℕ, m ≤ 2 ∧
      2 * m + (∑ x ∈ H \ H.filter (fun y => spokes G H y = 8),
        bareContacts G (H.filter (fun y => spokes G H y = 8)) x) = 8 ∧
      let U := H.filter (fun y => spokes G H y = 8)
      let X := H \ U
      let N0 := X.filter (fun x => bareContacts G U x = 0)
      let N1 := X.filter (fun x => bareContacts G U x = 1)
      let N2 := X.filter (fun x => bareContacts G U x = 2)
      (m = 0 ∧ ((N0.card = 1 ∧ N1.card = 0 ∧ N2.card = 4) ∨
        (N0.card = 0 ∧ N1.card = 2 ∧ N2.card = 3))) ∨
      (m = 1 ∧ ((N0.card = 2 ∧ N1.card = 0 ∧ N2.card = 3) ∨
        (N0.card = 1 ∧ N1.card = 2 ∧ N2.card = 2) ∨
        (N0.card = 0 ∧ N1.card = 4 ∧ N2.card = 1))) ∨
      (m = 2 ∧ ((N0.card = 3 ∧ N1.card = 0 ∧ N2.card = 2) ∨
        (N0.card = 2 ∧ N1.card = 2 ∧ N2.card = 1) ∨
        (N0.card = 1 ∧ N1.card = 4 ∧ N2.card = 0))) := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let N0 := X.filter fun x => bareContacts G U x = 0
  let N1 := X.filter fun x => bareContacts G U x = 1
  let N2 := X.filter fun x => bareContacts G U x = 2
  have hOneH : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 1 :=
    noP_eight_all_hubs_have_one_bare_high_contact hG hNo14 hH hLow
      hSpokes hAlpha hP hCount
  have hOne : ∀ u ∈ U, bareContacts G H u = 1 := by
    intro u hu
    exact hOneH u (mem_filter.mp hu).1 (mem_filter.mp hu).2
  obtain ⟨m,hmle,hInc,hProfiles⟩ := noP_eight_mixed_exact_leaf_profiles
    hG hNo14 hH hLow hSpokes hAlpha hP hCount
  change
    (m = 0 ∧ ((N0.card = 1 ∧ N1.card = 0 ∧ N2.card = 4) ∨
      (N0.card = 0 ∧ N1.card = 2 ∧ N2.card = 3))) ∨
    (m = 1 ∧ ((N0.card = 2 ∧ N1.card = 0 ∧ N2.card = 3) ∨
      (N0.card = 1 ∧ N1.card = 2 ∧ N2.card = 2) ∨
      (N0.card = 0 ∧ N1.card = 4 ∧ N2.card = 1))) ∨
    (m = 2 ∧ ((N0.card = 3 ∧ N1.card = 0 ∧ N2.card = 2) ∨
      (N0.card = 2 ∧ N1.card = 2 ∧ N2.card = 1) ∨
      (N0.card = 1 ∧ N1.card = 4 ∧ N2.card = 0))) at hProfiles
  rcases hProfiles with hZero | hOnePair | hTwoPairs
  · rcases hZero with ⟨hm', hCases⟩
    rcases hCases with hFour | hThree
    · have hNoPair := noP_eight_zero_pair_incidence_forces_no_hub_pair
        hH hCount hOne hm' hInc
      have hLeaf (x : Fin 67) (hx : x ∈ X) : bareContacts G U x ≤ 2 :=
        noP_eight_mixed_leaf_center_bound hG hNo14 hH hLow hSpokes
          hAlpha hP hCount hx
      have hProfile : ∀ x ∈ H \ U,
          bareContacts G U x = 0 ∨ bareContacts G U x = 2 := by
        intro x hx
        by_cases hz : bareContacts G U x = 0
        · exact Or.inl hz
        · by_cases htwo : bareContacts G U x = 2
          · exact Or.inr htwo
          · have hnotone : bareContacts G U x ≠ 1 := by
              intro hone
              have hmem : x ∈ N1 := mem_filter.mpr ⟨hx, hone⟩
              have hpos := card_pos.mpr ⟨x, hmem⟩
              rw [hFour.2.1] at hpos
              exact Nat.ne_of_gt hpos rfl
            have hle := hLeaf x hx
            omega
      have hFourArg :
          let U := H.filter (fun x => spokes G H x = 8)
          let X := H \ U
          let N0 := X.filter (fun x => bareContacts G U x = 0)
          let N1 := X.filter (fun x => bareContacts G U x = 1)
          let N2 := X.filter (fun x => bareContacts G U x = 2)
          N0.card = 1 ∧ N1.card = 0 ∧ N2.card = 4 := by
        simpa [U, X, N0, N1, N2] using hFour
      have hNoPairH : ∀ a ∈ H, spokes G H a = 8 → ∀ b ∈ H,
          spokes G H b = 8 → ¬ Bare G a b := by
        intro a ha ha8 b hb hb8 hbare
        exact hNoPair a (mem_filter.mpr ⟨ha, ha8⟩)
          b (mem_filter.mpr ⟨hb, hb8⟩) hbare
      exact False.elim (noP_eight_four_star_profile_impossible
        hG hNo14 hH hLow hSpokes hAlpha hP hCount hOneH hNoPairH hProfile
        hFourArg ha ha8 hb hb8 hab)
    · refine ⟨0, by omega, ?_, ?_⟩
      · simpa [hm'] using hInc
      · left
        exact ⟨rfl, Or.inr (by simpa [U, X, N0, N1, N2] using hThree)⟩
  · rcases hOnePair with ⟨hm', hCases⟩
    subst m
    refine ⟨1, by omega, ?_, ?_⟩
    · simpa using hInc
    · right; left
      exact ⟨rfl, by simpa [U, X, N0, N1, N2] using hCases⟩
  · rcases hTwoPairs with ⟨hm', hCases⟩
    subst m
    refine ⟨2, by omega, ?_, ?_⟩
    · simpa using hInc
    · right; right
      exact ⟨rfl, by simpa [U, X, N0, N1, N2] using hCases⟩

#print axioms noP_eight_m_zero_pairs_profile_023

end Erdos151.Order67.ThirteenHighThirteen
