import Order67PEmptyEightOnlyZeroPair

/-! Named singleton centres in the remaining zero-pair profile. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_zero_pair_two_single_centres
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (∀ u ∈ U, bareContacts G H u = 1) ∧
    (∀ u ∈ U, ∀ v ∈ U, ¬Bare G u v) ∧
    ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ bareContacts G U a = 1 ∧ bareContacts G U b = 1 ∧
      (∀ x ∈ X, x ≠ a → x ≠ b → bareContacts G U x = 2) := by
  intro U X
  obtain ⟨hOne,hNo,h0,h1,_⟩ := noP_eight_only_zero_pair_profile
    hG hNo14 hH hLow hSpokes hAlpha hP hCount
  let N0 := X.filter fun x => bareContacts G U x = 0
  let N1 := X.filter fun x => bareContacts G U x = 1
  change N0.card = 0 at h0
  change N1.card = 2 at h1
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp h1
  have ha : a ∈ N1 := he.symm ▸ by simp
  have hb : b ∈ N1 := he.symm ▸ by simp
  obtain ⟨haX,ha1⟩ := mem_filter.mp ha
  obtain ⟨hbX,hb1⟩ := mem_filter.mp hb
  refine ⟨hOne,hNo,a,haX,b,hbX,hab,ha1,hb1,?_⟩
  intro x hx hxa hxb
  have hNonzero : bareContacts G U x ≠ 0 := by
    intro hx0
    have hm : x ∈ N0 := mem_filter.mpr ⟨hx,hx0⟩
    rw [card_eq_zero.mp h0] at hm
    exact notMem_empty _ hm
  have hNonsingle : bareContacts G U x ≠ 1 := by
    intro hx1
    have hm : x ∈ N1 := mem_filter.mpr ⟨hx,hx1⟩
    rw [he,mem_insert,mem_singleton] at hm
    exact hm.elim hxa hxb
  have hBound := noP_eight_mixed_leaf_center_bound hG hNo14 hH hLow hSpokes hAlpha hP hCount hx
  change bareContacts G U x ≤ 2 at hBound
  omega

#print axioms noP_eight_zero_pair_two_single_centres
end Erdos151.Order67.ThirteenHighThirteen
