import Order67ThirteenHighTwelveNoEightNoTenLowerGrades
import Order67ThirteenHighTwelveNoEightNineSevenTerminalFourALowExclusive
import Order67ThirteenHighThirteenQEmpty

/-! A terminal selecting two (9,6) highs gives five exclusive lows to its (9,7) centre. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open TwelveHighUpper (exclusiveLows)
open ThirteenHighThirteen (exclusiveLowSet mem_exclusiveLowSet sum_exclusiveLows_le_exclusiveLowSet)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_no_ten_a_five_exclusive_of_two_lower
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (hD2 : 2 ≤ (H.filter (fun v => bareDegree G v ≤ 8)).card) :
    5 ≤ (exclusiveLows G H a).card := by
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal, hN2, hNType, _⟩ :=
    (rank_twelve_no_eight_no_ten_a_lower_grade_profile ctx hH hAlpha hSp hB haH ha9 ha7).2 hD2
  let X := J ∩ H
  let A := X.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 7)
  let N := X.filter (fun v => spokes G H v ≠ 7)
  have hAll9 (v : Fin 67) (hv : v ∈ X) : bareDegree G v = 9 := by
    have hvH := (mem_inter.mp hv).2
    have h := hB v hvH
    by_contra! hn
    exact rank_twelve_no_eight_a_terminal_pure_no_low_grade ctx haH hJ hLocal
      hJ11 hWidth hRet hTotal (fun v hv => hB v (mem_inter.mp hv).2)
      hvH (mem_inter.mp hv).1 (by omega)
  have hA4 : A.card = 4 := by
    have he : X.filter (fun v => spokes G H v = 7) = A := by
      ext v
      simp only [A, mem_filter]
      exact ⟨fun ⟨h, h7⟩ => ⟨h, hAll9 v h, h7⟩, fun ⟨h, _, h7⟩ => ⟨h, h7⟩⟩
    have hPart := card_filter_add_card_filter_not (s := X) (fun v => spokes G H v = 7)
    rw [he] at hPart
    change A.card + N.card = X.card at hPart
    change N.card = 2 at hN2
    change X.card = 6 at hWidth
    omega
  have hSub : (J \ H).filter (Bare G a) ⊆ exclusiveLows G H a := by
    intro l hl
    obtain ⟨hlOut, hal⟩ := mem_filter.mp hl
    obtain ⟨hlJ, hlH⟩ := mem_sdiff.mp hlOut
    refine mem_filter.mpr ⟨by simp [lows, hlH], hal, ?_⟩
    intro y hyH hyl
    by_contra hya
    exact rank_twelve_no_eight_nine_seven_terminal_four_a_low_exclusive
      ctx hH hAlpha hSp haH hJ hLocal hJ11 hWidth hRet hTotal hA4 hlJ hlH hal hyH hya hyl
  exact hRet.trans (card_le_card hSub)

#print axioms rank_twelve_no_eight_no_ten_a_five_exclusive_of_two_lower

open Classical in
theorem thirteen_high_exclusive_incidence_cap
    {G : SimpleGraph (Fin 67)} {H E : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hE : E ⊆ H) :
    (∑ v ∈ H, spokes G H v) + 4 * (∑ v ∈ E, (exclusiveLows G H v).card) ≤ 270 := by
  let L := lows H
  have hL54 : L.card = 54 := by change (univ \ H).card = 54; simp [card_sdiff, hH]
  have hOnly : exclusiveLowSet G H E ⊆ L.filter (fun l => bareContacts G H l = 1) := by
    intro l hl
    obtain ⟨hlH, u, huE, hul, hUniq⟩ := mem_exclusiveLowSet.mp hl
    have symm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
      ⟨h.1.symm, fun ⟨z, hzy, hzx⟩ => h.2 ⟨z, hzx, hzy⟩⟩
    have he : H.filter (Bare G l) = {u} := by
      ext v
      simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hvH, hlv⟩ => hUniq v hvH (symm hlv),
        fun he => he.symm ▸ ⟨hE huE, symm hul⟩⟩
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hlH⟩, ?_⟩
    change (H.filter (Bare G l)).card = 1
    rw [he, card_singleton]
  have hExCap := (sum_exclusiveLows_le_exclusiveLowSet hE).trans (card_le_card hOnly)
  have hCap := sum_bareContacts_add_four_mul_exclusive_le (G := G) H L
    (fun l hl => ctx.lowGrade l (mem_sdiff.mp hl).2)
  change (∑ v ∈ H, spokes G H v) + _ ≤ 5 * L.card at hCap
  omega

#print axioms thirteen_high_exclusive_incidence_cap
end Erdos151.Order67
