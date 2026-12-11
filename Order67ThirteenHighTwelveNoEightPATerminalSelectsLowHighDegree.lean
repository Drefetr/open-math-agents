import Order67ThirteenHighTwelveNoEightNineATwoPDeficientNoLowSix

/-! A P-A terminal must select every high with at most one high bare neighbor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_p_a_terminal_selects_low_high_degree
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p a x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) (hap : Bare G a p)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hKeep : (bareRow G a ∩ H) ⊆ J)
    (hRet : 5 ≤ bareContacts G (J \ H) a)
    (hxH : x ∈ H) (hxa : x ≠ a) (hxOne : bareContacts G H x ≤ 1) : x ∈ J := by
  by_contra hxJ
  have hShort := rank_twelve_no_eight_p_a_terminal_zero_shortage c hH hAlpha hSpokes
    hpH hp10 haH ha9 ha7 hap hJ hLocal hJ11 hWidth hKeep hRet
  have hxTwo := hShort.2 x (mem_sdiff.mpr ⟨hxH,hxJ⟩) hxa
  have hMono : bareContacts G (J ∩ H) x ≤ bareContacts G H x :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  omega

#print axioms rank_twelve_no_eight_p_a_terminal_selects_low_high_degree
end Erdos151.Order67
