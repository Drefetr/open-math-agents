import Order67ThirteenHighTwelveElevenThreeLocalNoALeafDomination
import Order67AtMostFiveHighCommon

/-! A near-nine keeping all but one old anchor is impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_leaf_no_near_nine
    {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hqS : q ∈ bareRow G u ∩ H) (hq7 : spokes G H q = 7)
    (hK : G.IsIndepSet K) (hK9 : K.card = 9) (hWidth : (K ∩ H).card ≤ 2)
    (hLost : (bareRow G q \ K).card ≤ 1) : False := by
  let A := bareRow G q
  let F := (A \ H).filter (Bare G q)
  have hF7 : F.card = 7 := by
    change bareContacts G (A \ H) q = 7
    have he : bareContacts G (A \ H) q = spokes G H q := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [A, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hLoss : (F \ K).card ≤ 1 := by
    have hs : F \ K ⊆ A \ K := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hx).1).1).1, (mem_sdiff.mp hx).2⟩
    exact (card_le_card hs).trans hLost
  have hPart := card_sdiff_add_card_inter F K
  have hRet : 6 ≤ bareContacts G (K \ H) q := by
    have hs : F ∩ K ⊆ (K \ H).filter (Bare G q) := by
      intro x hx
      have hxF := (mem_inter.mp hx).1
      have hxK := (mem_inter.mp hx).2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxK, (mem_sdiff.mp (mem_filter.mp hxF).1).2⟩,
        (mem_filter.mp hxF).2⟩
    have hh := card_le_card hs
    change (F ∩ K).card ≤ bareContacts G (K \ H) q at hh
    omega
  exact rank_twelve_eleven_three_unique_hub_no_a_near_leaf_nine_impossible c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hqS hq7 hK hK9 hWidth hRet

#print axioms rank_twelve_eleven_three_unique_hub_no_a_leaf_no_near_nine
end Erdos151.Order67
