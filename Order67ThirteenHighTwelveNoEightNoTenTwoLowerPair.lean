import Order67ThirteenHighTwelveNoEightNoTenLowerGrades
import Order67ThirteenHighTwelveNoEightNoTenTwoLowerSuccessor
import Order67ThirteenHighTwelveElevenThreeRetainFourDeficit
import Order67ThirteenHighTwelveNoEightCrossingCounts

/-! With two lower-grade highs, all A terminals select the same two (9,6) highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_no_ten_two_lower_unique_pair
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (hD2 : (H.filter (fun v => bareDegree G v ≤ 8)).card = 2) :
    let D := H.filter (fun v => bareDegree G v ≤ 8)
    ∃ p q, p ∈ H ∧ q ∈ H ∧ p ≠ q ∧ bareDegree G p = 9 ∧ spokes G H p = 6 ∧
      bareDegree G q = 9 ∧ spokes G H q = 6 ∧
      (∀ x ∈ D, Bare G x p ∧ Bare G x q) ∧
      (∃ x ∈ D, bareDegree G x = 8 ∧ spokes G H x = 6 ∧ H.filter (Bare G x) = {p, q}) ∧
      ∀ r ∈ H, (∀ x ∈ D, Bare G x r) → r = p ∨ r = q := by
  intro D
  change D.card = 2 at hD2
  obtain ⟨I, _, _, _, _, _, _, _, hN2, hNType, hDN⟩ :=
    (rank_twelve_no_eight_no_ten_a_lower_grade_profile ctx hH hAlpha hSp hB haH ha9 ha7).2 hD2.ge
  let N := (I ∩ H).filter (fun v => spokes G H v ≠ 7)
  obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_card_iff.mp (show 1 < N.card by
    change N.card = 2 at hN2
    omega)
  obtain ⟨hp9, hp6⟩ := hNType p hp
  obtain ⟨hq9, hq6⟩ := hNType q hq
  have hpH := (mem_inter.mp (mem_filter.mp hp).1).2
  have hqH := (mem_inter.mp (mem_filter.mp hq).1).2
  have hPair (x : Fin 67) (hx : x ∈ D) : Bare G x p ∧ Bare G x q := ⟨hDN x hx p hp, hDN x hx q hq⟩
  have hDRow : D ⊆ (bareRow G p ∩ H).filter (fun v => bareDegree G v ≤ 8) := by
    intro x hx
    obtain ⟨hxH, hx8⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, flipBare (hPair x hx).1⟩,
      hxH⟩, hx8⟩
  have hpTwo := hD2.symm.le.trans (card_le_card hDRow)
  obtain ⟨J, hJ, _, hJ11, _, hKeep, hRet, _⟩ :=
    rank_twelve_no_eight_no_ten_nine_six_two_lower_successor ctx hH hAlpha hSp hB hpH hp9 hp6 hpTwo
  have hDef := rank_twelve_eleven_retaining_four_deficit_le_three ctx hH hAlpha hSp hpH hJ hJ11 hRet
  have hDJ : D ⊆ J ∩ H := fun x hx =>
    mem_inter.mpr ⟨hKeep (mem_filter.mp (hDRow hx)).1, (mem_filter.mp hx).1⟩
  have hDefD := sum_le_sum_of_subset_of_nonneg (f := fun v => 7 - spokes G H v) hDJ
    (fun _ _ _ => Nat.zero_le _)
  have hPairSubset (x : Fin 67) (hx : x ∈ D) : ({p, q} : Finset _) ⊆ H.filter (Bare G x) := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_filter.mpr ⟨hpH, (hPair x hx).1⟩
    · cases mem_singleton.mp hv
      exact mem_filter.mpr ⟨hqH, (hPair x hx).2⟩
  have hPair2 : ({p, q} : Finset _).card = 2 := by simp [hpq]
  have hC6 (x : Fin 67) (hx : x ∈ D) : spokes G H x ≤ 6 := by
    have hCut := bare_row_cut (G := G) (H := H) x
    have hc := card_le_card (hPairSubset x hx)
    rw [hPair2] at hc
    change 2 ≤ bareContacts G H x at hc
    have hx8 := (mem_filter.mp hx).2
    omega
  have hFind : ∃ x ∈ D, spokes G H x = 6 := by
    by_contra! h
    have hFour : 4 ≤ ∑ x ∈ D, (7 - spokes G H x) := by
      simpa [hD2] using (sum_le_sum (s := D) (f := fun _ => (2 : ℕ))
        (g := fun x => 7 - spokes G H x) (fun x hx => by
          have := hC6 x hx
          have := h x hx
          omega))
    omega
  obtain ⟨x, hx, hx6⟩ := hFind
  have hCut := bare_row_cut (G := G) (H := H) x
  have hx8 := (mem_filter.mp hx).2
  have hEq : H.filter (Bare G x) = {p, q} := by
    apply (eq_of_subset_of_card_le (hPairSubset x hx) _).symm
    rw [hPair2]
    change bareContacts G H x ≤ 2
    omega
  have hxDegree : bareDegree G x = 8 := by
    have hc := congrArg Finset.card hEq
    rw [hPair2] at hc
    change bareContacts G H x = 2 at hc
    omega
  refine ⟨p, q, hpH, hqH, hpq, hp9, hp6, hq9, hq6, hPair, ⟨x, hx, hxDegree, hx6, hEq⟩, ?_⟩
  intro r hrH hrAll
  have hr : r ∈ H.filter (Bare G x) := mem_filter.mpr ⟨hrH, hrAll x hx⟩
  rw [hEq] at hr
  simpa only [mem_insert, mem_singleton] using hr

#print axioms rank_twelve_no_eight_no_ten_two_lower_unique_pair
end Erdos151.Order67
