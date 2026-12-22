import Order67ThirteenHighTwelveThreeMarksNineSevenIncidence
import Order67ThirteenHighTwelveCommonBarePairSum

/-! Each unmarked regular root owns at least three low vertices private to it among all highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

noncomputable def highBarePrivateFiber (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (x : Fin 67) : Finset (Fin 67) :=
  (lows H).filter fun l => Bare G x l ∧ ∀ y ∈ H, Bare G y l → y = x

theorem regular_root_three_private_lows
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7)
    {x : Fin 67} (hxH : x ∈ H) (hx8 : spokes G H x ≠ 8) :
    3 ≤ (highBarePrivateFiber G H x).card := by
  obtain ⟨e,hxJ,hn,hw,hk,hr,hDef,hRaw,hCross,hCharge⟩ :=
    three_marks_all_nine_seven_regular_root_incidence ctx hH hAlpha h hm hRows hxH hx8
  let L := e.J \ H
  let Y := (H \ e.J).erase x
  let Bad := L.filter fun l => ∃ y ∈ Y, Bare G l y
  let Good := L \ Bad
  have hPart := card_sdiff_add_card_inter e.J H
  change L.card + e.width = e.J.card at hPart
  have hLcard : L.card = 4 := by omega
  have hLbare : L.filter (Bare G x) = L := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    change L.card ≤ e.retainedLow x
    omega
  have hPoint (l : Fin 67) (hl : l ∈ L) :
      (if ∃ y ∈ Y, Bare G l y then 1 else 0) ≤ bareContacts G Y l := by
    by_cases hb : ∃ y ∈ Y, Bare G l y
    · have hPos : 0 < bareContacts G Y l := by
        obtain ⟨y,hy,hBare⟩ := hb
        exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hBare⟩⟩
      simp only [hb,if_true]
      omega
    · simp [hb]
  have hSum := sum_le_sum hPoint
  have hBadSum : (∑ l ∈ L, if ∃ y ∈ Y, Bare G l y then 1 else 0) = Bad.card := by
    rw [← sum_filter]
    simp [Bad]
  rw [hBadSum,sum_bareContacts_comm] at hSum
  change Bad.card ≤ (∑ y ∈ Y, e.retainedLow y) at hSum
  change (∑ y ∈ Y, e.retainedLow y) + e.lowExcess ≤ 1 at hCharge
  have hBadCard : Bad.card ≤ 1 := by omega
  have hBadSub : Bad ⊆ L := filter_subset _ _
  have hGoodCard : 3 ≤ Good.card := by
    have hh := card_sdiff_add_card Bad L
    have hpart := card_sdiff_add_card_inter L Bad
    rw [inter_eq_right.mpr hBadSub] at hpart
    change Good.card + Bad.card = L.card at hpart
    omega
  have hGoodSub : Good ⊆ highBarePrivateFiber G H x := by
    intro l hl
    have hlL := (mem_sdiff.mp hl).1
    have hlBad := (mem_sdiff.mp hl).2
    have hlJ := (mem_sdiff.mp hlL).1
    have hlH := (mem_sdiff.mp hlL).2
    have hxBare : Bare G x l := (mem_filter.mp (hLbare.symm ▸ hlL : l ∈ L.filter (Bare G x))).2
    apply mem_filter.mpr
    refine ⟨mem_sdiff.mpr ⟨mem_univ _,hlH⟩,hxBare,?_⟩
    intro y hyH hyBare
    by_contra hne
    by_cases hyJ : y ∈ e.J
    · exact e.independent hyJ hlJ hyBare.1.ne hyBare.1
    · have hyY : y ∈ Y := mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
      have hlBad' : l ∈ Bad := mem_filter.mpr ⟨hlL,⟨y,hyY,flipBare hyBare⟩⟩
      exact hlBad hlBad'
  have hh := card_le_card hGoodSub
  omega

#print axioms regular_root_three_private_lows
end Erdos151.Order67.AfterIsolation
