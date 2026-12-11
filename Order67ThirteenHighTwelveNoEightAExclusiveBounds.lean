import Order67ThirteenHighTwelveNoEightMarkedElevenExclusive

/-! Every A has three exclusive lows, or five when it sees a P high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)
open ManyHigh (bareRow)
open TwelveHighUpper (exclusiveLows)

open Classical in
theorem rank_twelve_no_eight_a_exclusive_low_bounds
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    3 ≤ (exclusiveLows G H v).card ∧
      (∀ p ∈ H, bareDegree G p = 10 → Bare G v p → 5 ≤ (exclusiveLows G H v).card) := by
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes hvH hv9 hv7
  let L := J \ H
  let T := J ∩ H
  let D := ∑ z ∈ T, (7 - spokes G H z)
  have hL5 : L.card = 5 := by
    have hc := card_sdiff_add_card_inter J H
    change L.card + T.card = J.card at hc
    change T.card = 6 at hWidth
    omega
  have hOld : ∀ l ∈ J \ H, Bare G v l := by
    have he : L.filter (Bare G v) = L := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      change L.card ≤ bareContacts G (J \ H) v
      omega
    intro l hl
    have hlF : l ∈ L.filter (Bare G v) := he.symm ▸ hl
    exact (mem_filter.mp hlF).2
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  have hBound := rank_twelve_no_eight_exclusive_of_marked_eleven D hJ hJ11 hWidth hH hvH hOld
    (fun l hl => c.lowGrade l (mem_sdiff.mp hl).2)
    (fun z hz => hSpokes z (mem_inter.mp hz).2)
    (by change D ≤ D; omega) hFloor
  let E := L.filter (fun l => bareContacts G H l = 1)
  have hSub : E ⊆ exclusiveLows G H v := by
    intro l hl
    obtain ⟨hlL, hlOne⟩ := mem_filter.mp hl
    have hvl := hOld l hlL
    apply mem_filter.mpr
    refine ⟨by simp [lows, (mem_sdiff.mp hlL).2], hvl, ?_⟩
    intro y hyH hyl
    have hSym : ∀ x y, Bare G x y → Bare G y x := by
      intro x y h; exact ⟨h.1.symm, fun ⟨z, hyz, hxz⟩ => h.2 ⟨z, hxz, hyz⟩⟩
    have hvIn : v ∈ H.filter (Bare G l) := mem_filter.mpr ⟨hvH, hSym v l hvl⟩
    have hyIn : y ∈ H.filter (Bare G l) := mem_filter.mpr ⟨hyH, hSym y l hyl⟩
    exact (card_le_one.mp (by change bareContacts G H l ≤ 1; omega)) y hyIn v hvIn
  change 3 + D ≤ E.card at hBound
  have hCard := card_le_card hSub
  have hGeneral : 3 + D ≤ (exclusiveLows G H v).card := by omega
  refine ⟨by omega, ?_⟩
  intro p hpH hp10 hvp
  have hpJ : p ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvp⟩, hpH⟩)
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hpTerm := single_le_sum (s := T) (f := fun z => 7 - spokes G H z)
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hpJ, hpH⟩)
  change _ ≤ D at hpTerm
  omega

#print axioms rank_twelve_no_eight_a_exclusive_low_bounds
end Erdos151.Order67
