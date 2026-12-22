import Order67ThirteenHighTwelveNoPEightMixedNoPairs
import Order67ThirteenHighTwelveNoPEightMixedZeroPairNonbareImpossible
import Order67ThirteenHighTwelveNoPEightMixedZeroPairBareImpossible

/-! Every count-eight profile at rank twelve is impossible. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_eight_eight_spokes_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8) : False := by
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let L := noPMixedLeaves G H
  let Z := X.filter fun q => (L q).card = 0
  let S := X.filter fun q => (L q).card = 1
  let D := X.filter fun q => (L q).card = 2
  have hI0 := rank_twelve_no_p_eight_no_isolates_round4 ctx hH hAlpha hP h8
  have hM0 := rank_twelve_no_p_eight_no_pairs ctx hH hAlpha hP h8
  have hCases := rank_twelve_no_p_eight_zero_pair_centers ctx hH hAlpha hP h8 hI0 hM0
  change (Z.card = 1 ∧ S.card = 0 ∧ D.card = 4) ∨ (Z.card = 0 ∧ S.card = 2 ∧ D.card = 3) at hCases
  have hCap (q : Fin 67) (hq : q ∈ X) : (L q).card ≤ 2 :=
    rank_twelve_no_p_eight_center_bound ctx hH hAlpha hP h8 hq
  rcases hCases with ⟨hZ1,hS0,hD4⟩ | ⟨hZ0,hS2,hD3⟩
  · obtain ⟨z,hZ⟩ := card_eq_one.mp hZ1
    obtain ⟨hz,hz0⟩ := mem_filter.mp (show z ∈ Z from hZ.symm ▸ mem_singleton_self z)
    apply rank_twelve_no_p_eight_four_stars_impossible ctx hH hAlpha hP h8 hM0 z hz hz0
    intro q hq
    obtain ⟨hqz,hqX⟩ := mem_erase.mp hq
    have hNo0 : (L q).card ≠ 0 := fun h => hqz (mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨hqX,h⟩))
    have hNo1 : (L q).card ≠ 1 := fun h =>
      (Nat.ne_of_gt (card_pos.mpr (show S.Nonempty from ⟨q,mem_filter.mpr ⟨hqX,h⟩⟩))) hS0
    have h := hCap q hqX
    change (L q).card = 2
    omega
  · obtain ⟨a,b,hab,hS⟩ := card_eq_two.mp hS2
    obtain ⟨ha,ha1⟩ := mem_filter.mp (show a ∈ S from hS.symm ▸ mem_insert_self a {b})
    obtain ⟨hb,hb1⟩ := mem_filter.mp (show b ∈ S from hS.symm ▸ mem_insert_of_mem (mem_singleton_self b))
    have hD (q : Fin 67) (hq : q ∈ X) (hqa : q ≠ a) (hqb : q ≠ b) : (L q).card = 2 := by
      have hNo0 : (L q).card ≠ 0 := fun h =>
        (Nat.ne_of_gt (card_pos.mpr (show Z.Nonempty from ⟨q,mem_filter.mpr ⟨hq,h⟩⟩))) hZ0
      have hNo1 : (L q).card ≠ 1 := fun h => by
        have hm := hS ▸ (show q ∈ S from mem_filter.mpr ⟨hq,h⟩)
        exact (mem_insert.mp hm).elim hqa (fun he => hqb (mem_singleton.mp he))
      have h := hCap q hq
      omega
    by_cases hBare : Bare G a b
    · exact rank_twelve_no_p_eight_zero_pair_bare_singles_impossible ctx hH hAlpha hP h8 hI0 hM0 ha hb hBare ha1 hb1 hD3 hD
    · exact rank_twelve_no_p_eight_nonbare_singles_impossible ctx hH hAlpha hP h8 hI0 hM0 a ha b hb hab hS hD hD3 hBare

#print axioms rank_twelve_no_p_eight_eight_spokes_impossible
end Erdos151.Order67
