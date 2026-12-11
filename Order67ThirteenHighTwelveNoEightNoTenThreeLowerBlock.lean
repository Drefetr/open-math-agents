import Order67ThirteenHighTwelveNoEightNoTenTwoLowerSuccessor
import Order67ThirteenHighTwelveNoEightMarkedElevenExclusive
import Order67ThirteenHighTwelveNoEightCrossingCounts

/-! The two (9,6) highs sharing three lower-grade neighbours give a saturated terminal. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (exclusiveLows)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_no_ten_three_lower_block
    {G : SimpleGraph (Fin 67)} {H D : Finset (Fin 67)} {p q : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ w ∈ H, spokes G H w ≤ 7) (hB : ∀ w ∈ H, bareDegree G w ≤ 9)
    (hpH : p ∈ H) (hp9 : bareDegree G p = 9) (hp6 : spokes G H p = 6)
    (hqH : q ∈ H) (hpq : p ≠ q)
    (hD : D = H.filter (fun w => bareDegree G w ≤ 8)) (hD3 : D.card = 3)
    (hpD : ∀ w ∈ D, Bare G p w) (hqD : ∀ w ∈ D, Bare G q w) :
    (∀ w ∈ D, bareDegree G w = 8 ∧ spokes G H w = 6) ∧
    4 ≤ (exclusiveLows G H p).card ∧
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ (J ∩ H).card = 7 ∧
      D ⊆ J ∩ H ∧ (∀ z ∈ (J ∩ H) \ D, bareDegree G z = 9 ∧ spokes G H z = 7) ∧
      ∀ z ∈ H \ J, z ≠ p → 2 ≤ bareContacts G (J ∩ H) z := by
  have hDH : D ⊆ H := hD ▸ filter_subset _ _
  have hDGrade (w : Fin 67) (hw : w ∈ D) : bareDegree G w ≤ 8 := by
    rw [hD] at hw
    exact (mem_filter.mp hw).2
  have hpN : D = bareRow G p ∩ H := by
    apply eq_of_subset_of_card_le
    · intro w hw
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpD w hw⟩, hDH hw⟩
    · have hCut := (bare_row_cut (G := G) (H := H) p).1
      omega
  have hOld : 2 ≤ ((bareRow G p ∩ H).filter (fun z => bareDegree G z ≤ 8)).card := by
    rw [← hpN, filter_eq_self.mpr hDGrade, hD3]
    decide
  obtain ⟨J, hJ, hLocal, hJ11, hJ7, hKeep, hRet, _⟩ :=
    rank_twelve_no_eight_no_ten_nine_six_two_lower_successor ctx hH hAlpha hSp hB hpH hp9 hp6 hOld
  let X := J ∩ H
  have hDX : D ⊆ X := fun w hw => mem_inter.mpr ⟨hKeep (hpN ▸ hw), hDH hw⟩
  have hDSp (w : Fin 67) (hw : w ∈ D) : bareDegree G w ≤ 8 ∧ spokes G H w ≤ 6 := by
    have hb := hDGrade w hw
    have hSub : ({p, q} : Finset _) ⊆ H.filter (Bare G w) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨hpH, flipBare (hpD w hw)⟩
      · cases mem_singleton.mp hz
        exact mem_filter.mpr ⟨hqH, flipBare (hqD w hw)⟩
    have hC := card_le_card hSub
    rw [card_insert_of_notMem (by simpa using hpq), card_singleton] at hC
    change 2 ≤ bareContacts G H w at hC
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) w
    exact ⟨hb, by omega⟩
  let δ := ∑ z ∈ X, (7 - spokes G H z)
  have hDSum : 3 ≤ ∑ z ∈ D, (7 - spokes G H z) := by
    simpa [hD3] using
      (sum_le_sum (s := D) (f := fun _ => (1 : ℕ)) (g := fun z => 7 - spokes G H z)
        (fun z hz => by have := (hDSp z hz).2; omega))
  have hDLe : (∑ z ∈ D, (7 - spokes G H z)) ≤ δ :=
    sum_le_sum_of_subset_of_nonneg hDX (fun _ _ _ => Nat.zero_le _)
  have hpJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega :
    0 < bareContacts G (J \ H) p)
  have hf : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal hJ11
  have hDef : spokeDeficit G H J = X.card + δ := by
    unfold spokeDeficit
    change (∑ z ∈ X, (8 - spokes G H z)) = _
    calc
      _ = ∑ z ∈ X, (1 + (7 - spokes G H z)) := by
        apply sum_congr rfl
        intro z hz
        have := hSp z (mem_inter.mp hz).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp [δ]
  have hBudget := ctx.marked_budget hJ (mem_sdiff.mpr ⟨hpH, hpJ⟩)
  change effective G J + bareContacts G (J \ H) p + spokeDeficit G H J +
    markedShortage G H J p ≤ 5 * J.card + 2 * H.card + X.card at hBudget
  rw [hDef, hJ11, hH] at hBudget
  have hδ : δ = 3 := by omega
  have hDPoint (w : Fin 67) (hw : w ∈ D) : bareDegree G w = 8 ∧ spokes G H w = 6 := by
    have hb := (hDSp w hw).1
    have hs := (hDSp w hw).2
    have hSum := sum_erase_add D (fun z => 7 - spokes G H z) hw
    have hOthers : 2 ≤ ∑ z ∈ D.erase w, (7 - spokes G H z) := by
      simpa [card_erase_of_mem hw, hD3] using
        (sum_le_sum (s := D.erase w) (f := fun _ => (1 : ℕ)) (g := fun z => 7 - spokes G H z)
          (fun z hz => by have := (hDSp z (mem_of_mem_erase hz)).2; omega))
    have hw6 : spokes G H w = 6 := by omega
    have hSub : ({p, q} : Finset _) ⊆ H.filter (Bare G w) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨hpH, flipBare (hpD w hw)⟩
      · cases mem_singleton.mp hz
        exact mem_filter.mpr ⟨hqH, flipBare (hqD w hw)⟩
    have hC := card_le_card hSub
    rw [card_insert_of_notMem (by simpa using hpq), card_singleton] at hC
    change 2 ≤ bareContacts G H w at hC
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) w
    exact ⟨by omega, hw6⟩
  have hComplement (z : Fin 67) (hz : z ∈ X \ D) : bareDegree G z = 9 ∧ spokes G H z = 7 := by
    obtain ⟨hzX, hzD⟩ := mem_sdiff.mp hz
    have hzH := (mem_inter.mp hzX).2
    have hz9 : bareDegree G z = 9 := by
      have hCap := hB z hzH
      by_contra! hn
      exact hzD (hD.symm ▸ mem_filter.mpr ⟨hzH, by omega⟩)
    have hPair := sum_le_sum_of_subset_of_nonneg (s := insert z D) (t := X)
      (f := fun w => 7 - spokes G H w) (insert_subset hzX hDX) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hzD] at hPair
    change (7 - spokes G H z) + ∑ w ∈ D, (7 - spokes G H w) ≤ δ at hPair
    have := hSp z hzH
    exact ⟨hz9, by omega⟩
  have hExcl : 4 ≤ (exclusiveLows G H p).card :=
    rank_twelve_no_eight_exclusive_of_eleven_retaining_four 3 ctx hH hpH hSp hJ hLocal hJ11 hJ7 hRet
      (show 3 ≤ δ by omega)
  refine ⟨hDPoint, hExcl, J, hJ, hJ7, hDX, hComplement, ?_⟩
  intro z hz hzp
  have hShort := single_le_sum (s := (H \ J).erase p) (f := fun v => 2 - bareContacts G X v)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hzp, hz⟩)
  change 2 - bareContacts G X z ≤ markedShortage G H J p at hShort
  change 2 ≤ bareContacts G X z
  omega

#print axioms rank_twelve_no_eight_no_ten_three_lower_block
end Erdos151.Order67
