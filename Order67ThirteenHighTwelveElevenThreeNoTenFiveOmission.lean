import Order67ThirteenHighTwelveElevenThreeTenFiveExternal

/-! Excluding the (10,5) omission in the one-new-high branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_one_new_high_no_ten_five_omission
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwJ : w ∉ J)
    (hw10 : bareDegree G w = 10) (hw5 : spokes G H w = 5) : False := by
  obtain ⟨K, hK, hLocal, hK11, hRet, hStepK⟩ :=
    rank_twelve_eleven_three_one_new_high_ten_five_local_eleven c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hw10 hw5
  let B := bareRow G u
  let W := (H \ B).erase u
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have huJ := omitted_of_positive_low_contacts (H := H) hJ (by
    have hh := hSat.2.2.1
    omega : 0 < bareContacts G (J \ H) u)
  have hqu : q ≠ u := fun he => huJ (he ▸ hqJ)
  have hqw : q ≠ w := fun he => hwJ (he ▸ hqJ)
  have hqW : q ∈ W := mem_erase.mpr ⟨hqu, mem_sdiff.mpr ⟨hqH, hqB⟩⟩
  have hqK := rank_twelve_eleven_three_one_new_high_ten_five_eleven_contains_external c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hw10 hw5 hK hLocal hK11 hRet hStepK hqW hqw
  have hTight := rank_twelve_eleven_three_one_new_high_ten_five_eleven_tight c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hw10 hw5 hK hLocal hK11 hRet hStepK
  have hq9 := hTight.2.2 q (mem_inter.mpr ⟨hqK, hqH⟩)
  have hq7 := hSat.2.2.2 q (mem_inter.mpr ⟨hqJ, hqH⟩)
  have hSub : H.filter (Bare G q) ⊆ {w} := by
    intro x hx
    have hxH := (mem_filter.mp hx).1
    have hqx := (mem_filter.mp hx).2
    have hxq : x ≠ q := Ne.symm hqx.1.ne
    by_contra hn
    have hxw : x ≠ w := by simpa using hn
    have hxu : x ≠ u := by
      intro he
      subst x
      exact hqB (mem_filter.mpr ⟨mem_univ _, ⟨hqx.1.symm, fun ⟨z, huz, hqz⟩ => hqx.2 ⟨z, hqz, huz⟩⟩⟩)
    by_cases hxB : x ∈ B
    · have hxJ := hSat.2.1 (mem_inter.mpr ⟨hxB, hxH⟩)
      exact hJ hqJ hxJ hqx.1.ne hqx.1
    · have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
      have hxK := rank_twelve_eleven_three_one_new_high_ten_five_eleven_contains_external c hH hAlpha hSpokes
        huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hw10 hw5 hK hLocal hK11 hRet hStepK hxW hxw
      exact hK hqK hxK hqx.1.ne hqx.1
  have hCap := card_le_card hSub
  simp only [card_singleton] at hCap
  change bareContacts G H q ≤ 1 at hCap
  have hCut := (bare_row_cut (G := G) (H := H) q).1
  have hCut2 := (bare_row_cut (G := G) (H := H) q).2
  change (bareRow G q ∩ H).card + spokes G H q = bareDegree G q at hCut
  change (bareRow G q ∩ H).card = bareContacts G H q at hCut2
  omega

#print axioms rank_twelve_eleven_three_one_new_high_no_ten_five_omission
end Erdos151.Order67
