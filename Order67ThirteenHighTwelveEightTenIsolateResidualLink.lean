import Order67ThirteenHighTwelveEightTenIsolateLabels
import Order67ThirteenHighTwelveTenSevenExteriorPure

/-! A high outside an isolate's pair, missing all family vertices, is bare to both pair members. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_eight_ten_isolate_residual_link
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v z : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hv : v ∈ eightTenHighs G H) (hIso : bareContacts G (eightTenHighs G H) v = 0)
    (hz : z ∈ H \ eightTenHighs G H) (hvz : ¬ Bare G v z)
    (hzP : ∀ x ∈ eightTenHighs G H, ¬ Bare G z x) :
    ∀ x ∈ (H \ eightTenHighs G H).filter (Bare G v), Bare G x z := by
  let P := eightTenHighs G H
  let R := (H \ P).filter (Bare G v)
  obtain ⟨J,hJ,_,hJ6,_,hRow,hRet,_,hGrade,hSp,_,hOff⟩ := rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha hv hIso
  have hD : (J ∩ H) \ P = R := hRow
  have hCols := rank_twelve_eight_ten_isolate_columns hH hv hIso hJ hJ6 hRow hRet hGrade hSp hOff
  obtain ⟨hzH,hzNot⟩ := mem_sdiff.mp hz
  have hzJ : z ∉ J := fun h => hvz (mem_filter.mp (hD ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨h,hzH⟩,hzNot⟩)).2
  have hSub : (J ∩ H).filter (Bare G z) ⊆ R := by
    intro x hx
    obtain ⟨hxS,hzx⟩ := mem_filter.mp hx
    exact hD ▸ mem_sdiff.mpr ⟨hxS,fun hxP => hzP x hxP hzx⟩
  have hz2 := hCols z (mem_sdiff.mpr ⟨hzH,hzJ⟩)
  have hR2 : R.card = 2 := rank_twelve_eight_ten_isolate_neighbor_pair_card hv hIso
  have hEq : (J ∩ H).filter (Bare G z) = R := by
    apply eq_of_subset_of_card_le hSub
    change _ ≤ bareContacts G (J ∩ H) z
    rw [hR2,hz2]
  intro x hx
  change x ∈ R at hx
  exact flipBare (mem_filter.mp (hEq.symm ▸ hx)).2

#print axioms rank_twelve_eight_ten_isolate_residual_link

open Classical in
theorem rank_twelve_eight_ten_isolate_pure_residual_pair
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v z : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hv : v ∈ eightTenHighs G H) (hIso : bareContacts G (eightTenHighs G H) v = 0)
    (hz : z ∈ H \ eightTenHighs G H) (hvz : ¬ Bare G v z)
    (hzP : ∀ x ∈ eightTenHighs G H, ¬ Bare G z x)
    (hTwo : ∀ x ∈ (H \ eightTenHighs G H).filter (Bare G v), 2 ≤ bareContacts G (eightTenHighs G H) x) :
    ∀ x ∈ (H \ eightTenHighs G H).filter (Bare G v), Bare G x z ∧ PureAt G x := by
  obtain ⟨J,_,_,_,hP4,hRow,_,_,hGrade,hSp,_,_⟩ := rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha hv hIso
  intro x hx
  obtain ⟨h10,h7⟩ := rank_twelve_eight_ten_isolate_pair_labels ctx hH hAlpha hv hIso hP4 hRow hGrade hSp hTwo x hx
  have hxz := rank_twelve_eight_ten_isolate_residual_link ctx hH hAlpha hv hIso hz hvz hzP x hx
  exact ⟨hxz,rank_twelve_ten_seven_pure_with_exterior_mate ctx hH hAlpha (mem_sdiff.mp (mem_filter.mp hx).1).1 h10 h7 hz hxz⟩

#print axioms rank_twelve_eight_ten_isolate_pure_residual_pair
end Erdos151.Order67
