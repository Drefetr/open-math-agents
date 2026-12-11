import Order67ThirteenHighTwelveNoEightNoTenLowerGrades
import Order67ThirteenHighTwelveNoEightCrossingCounts
import Order67WeightedRetainedLowBudget

/-! The sum of retained-low reuse and high spoke deficits at an A terminal is at most two. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective)
open ManyHigh (bareRow)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_a_retained_cost
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hpH : p ∈ H) (hp9 : bareDegree G p = 9) (hp7 : spokes G H p = 7) :
    ∃ J R : Finset (Fin 67), (bareRow G p ∩ H) ⊆ J ∧ R ⊆ (lows H).filter (Bare G p) ∧ R.card = 5 ∧
      (∑ l ∈ R, (bareContacts G H l - 1)) + ∑ v ∈ J ∩ H, (7 - spokes G H v) ≤ 2 := by
  obtain ⟨J, hJ, hLocal, hJ11, hJ6, hKeep, hRet, _⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal ctx hH hAlpha hSp hpH hp9 hp7
  let R := bareRetainedLows G H J p
  have hLow5 : (J \ H).card = 5 := by have h := card_sdiff_add_card_inter J H; omega
  have hUpper : R.card ≤ (J \ H).card := card_filter_le _ _
  have hR5 : R.card = 5 := by change 5 ≤ R.card at hRet; omega
  have hSub : R ⊆ (lows H).filter (Bare G p) := by
    intro l hl
    obtain ⟨hlLow, hpl⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hlLow).2⟩, hpl⟩
  have hpJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) p)
  have hf : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal hJ11
  have hCap := bare_terminal_remaining_excess_cap hJ hpH hpJ
    (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
    (fun x hx => ctx.spokesCap x (mem_inter.mp hx).2) (floor := 74) hf
  have hDef : (∑ x ∈ J ∩ H, (8 - bareContacts G (univ \ H) x)) = 6 + ∑ v ∈ J ∩ H, (7 - spokes G H v) := by
    calc
      _ = ∑ x ∈ J ∩ H, (1 + (7 - spokes G H x)) := sum_congr rfl fun x hx => by
        change 8 - spokes G H x = _
        have h := hSp x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hJ6]
  rw [hDef, hJ11, hJ6, hH, show (bareRetainedLows G H J p).card = 5 from hR5] at hCap
  have hShort := sum_bareContacts_retained_le_shortage_add_remaining_excess
    (M := H) (m := p) hJ (Subset.rfl : H ⊆ H)
  rw [sum_bareContacts_comm] at hShort
  change (∑ l ∈ R, bareContacts G (H.erase p) l) ≤ _ at hShort
  have hEq (l : Fin 67) (hl : l ∈ R) : bareContacts G H l - 1 = bareContacts G (H.erase p) l := by
    have hpl := (mem_filter.mp hl).2
    have hp := mem_filter.mpr ⟨hpH, flipBare hpl⟩
    have he : (H.erase p).filter (Bare G l) = (H.filter (Bare G l)).erase p := by
      ext x
      simp only [mem_filter, mem_erase]
      tauto
    change (H.filter (Bare G l)).card - 1 = ((H.erase p).filter (Bare G l)).card
    rw [he, card_erase_of_mem hp]
  have hBound : (∑ l ∈ R, bareContacts G (H.erase p) l) + ∑ v ∈ J ∩ H, (7 - spokes G H v) ≤ 2 := by
    omega
  exact ⟨J, R, hKeep, hSub, hR5, (sum_congr rfl hEq).symm ▸ hBound⟩

#print axioms rank_twelve_no_eight_a_retained_cost
end Erdos151.Order67
