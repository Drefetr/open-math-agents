import Order67ThirteenHighTwelveNoEightNoTenOneLowerRow
import Order67ThirteenHighThirteenQEmpty

/-! Each A supplies five lows exclusive among the twelve grade-nine highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (exclusiveLows)
open ThirteenHighThirteen (exclusiveLowSet mem_exclusiveLowSet sum_exclusiveLows_le_exclusiveLowSet)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_no_ten_one_lower_exclusive_count
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (huH : u ∈ H) (hu8 : bareDegree G u ≤ 8) :
    let A := H.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 7)
    5 * A.card ≤ ((lows H).filter (fun l => bareContacts G (H.erase u) l = 1)).card := by
  intro A
  let P := H.erase u
  let L := lows H
  have hAP : A ⊆ P := by
    intro a ha
    obtain ⟨haH, ha9, ha7⟩ := mem_filter.mp ha
    exact mem_erase.mpr ⟨fun he => by rw [he] at ha9; omega, haH⟩
  have hFive (a : Fin 67) (ha : a ∈ A) : 5 ≤ (exclusiveLows G P a).card := by
    obtain ⟨haH, ha9, ha7⟩ := mem_filter.mp ha
    obtain ⟨J, hJ, hLocal, hJ11, hWidth, _, hRet, hTotal, hNine, _, _, hCols⟩ :=
      rank_twelve_no_eight_no_ten_one_lower_a_terminal ctx hH hAlpha hSp hB haH ha9 ha7 huH hu8
    have hSub : (J \ H).filter (Bare G a) ⊆ exclusiveLows G P a := by
      intro l hl
      obtain ⟨hlL, hal⟩ := mem_filter.mp hl
      obtain ⟨hlJ, hlH⟩ := mem_sdiff.mp hlL
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun h => hlH (mem_of_mem_erase h)⟩, hal, ?_⟩
      intro y hy hyBare
      obtain ⟨hyu, hyH⟩ := mem_erase.mp hy
      by_contra hya
      have hyJ : y ∉ J := fun h => hJ h hlJ hyBare.1.ne hyBare.1
      have h2 := hCols y (mem_sdiff.mpr ⟨hyH, hyJ⟩) hya hyu
      have hCap := rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess ctx hH hAlpha
        haH hJ hLocal hJ11 hWidth hRet hTotal (fun v hv => (hNine v hv).le) hyJ hya
      let S := (J ∩ H).filter (Bare G y)
      have hNot : l ∉ S := fun h => hlH (mem_inter.mp (mem_filter.mp h).1).2
      have hAdd : insert l S ⊆ J.filter (Bare G y) := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨hlJ, hyBare⟩
        · exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hz).1).1, (mem_filter.mp hz).2⟩
      have hCard := card_le_card hAdd
      rw [card_insert_of_notMem hNot, show S.card = 2 from h2] at hCard
      change 3 ≤ bareContacts G J y at hCard
      omega
    exact hRet.trans (card_le_card hSub)
  have hSum : 5 * A.card ≤ ∑ a ∈ A, (exclusiveLows G P a).card := by
    simpa [Nat.mul_comm] using sum_le_sum hFive
  have hEx := sum_exclusiveLows_le_exclusiveLowSet (G := G) hAP
  have hOnly : exclusiveLowSet G P A ⊆ L.filter (fun l => bareContacts G P l = 1) := by
    intro l hl
    obtain ⟨hlP, a, haA, hal, hUniq⟩ := mem_exclusiveLowSet.mp hl
    obtain ⟨haH, ha9, ha7⟩ := mem_filter.mp haA
    have hlH : l ∉ H := by
      intro h
      have hlu : l = u := by
        by_contra hn
        exact hlP (mem_erase.mpr ⟨hn, h⟩)
      subst l
      have := rank_twelve_no_eight_no_ten_a_high_neighbor_grade_nine ctx hH hAlpha hSp hB
        haH ha9 ha7 huH hal
      omega
    have he : P.filter (Bare G l) = {a} := by
      ext v
      simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hvP, hlv⟩ => hUniq v hvP (flipBare hlv),
        fun h => h.symm ▸ ⟨hAP haA, flipBare hal⟩⟩
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hlH⟩, ?_⟩
    unfold bareContacts
    rw [he, card_singleton]
  exact hSum.trans (hEx.trans (card_le_card hOnly))

#print axioms rank_twelve_no_eight_no_ten_one_lower_exclusive_count
end Erdos151.Order67
