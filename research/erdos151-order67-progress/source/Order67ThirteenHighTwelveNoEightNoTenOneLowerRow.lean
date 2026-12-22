import Order67ThirteenHighTwelveNoEightNoTenLowerGrades
import Order67ThirteenHighTwelveNoEightATerminalPureNoExcess
import Order67ThirteenHighTwelveNoEightCrossingCounts

/-! The unique lower-grade high exhausts the crossing shortage of each A terminal. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow spokeDeficit markedShortage)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_no_ten_one_lower_a_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (huH : u ∈ H) (hu8 : bareDegree G u ≤ 8) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 11 ∧
      (J ∩ H).card = 6 ∧ (bareRow G a ∩ H) ⊆ J ∧
      5 ≤ bareContacts G (J \ H) a ∧ 7 ≤ bareContacts G J a ∧
      (∀ v ∈ J ∩ H, bareDegree G v = 9) ∧
      (∀ v ∈ J ∩ H, spokes G H v ≠ 7 → spokes G H v = 6 ∧ Bare G u v) ∧
      ((J ∩ H).filter (fun v => spokes G H v ≠ 7)).card ≤ 2 ∧
      ∀ v ∈ H \ J, v ≠ a → v ≠ u → bareContacts G (J ∩ H) v = 2 := by
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal ctx hH hAlpha hSp haH ha9 ha7
  let S := J ∩ H
  let N := S.filter (fun v => spokes G H v ≠ 7)
  let δ := ∑ v ∈ S, (7 - spokes G H v)
  have hPure (v : Fin 67) (hv : v ∈ S) : bareDegree G v ≤ 9 := hB v (mem_inter.mp hv).2
  have hNine (v : Fin 67) (hv : v ∈ S) : bareDegree G v = 9 := by
    obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
    have hcap := hPure v hv
    by_contra! hn
    exact rank_twelve_no_eight_a_terminal_pure_no_low_grade ctx haH hJ hLocal
      hJ11 hWidth hRet hTotal hPure hvH hvJ (by omega)
  have hau : u ≠ a := by intro h; rw [h] at hu8; omega
  have huJ : u ∉ J := fun h => by have := hNine u (mem_inter.mpr ⟨h, huH⟩); omega
  have hNSub : N ⊆ S := filter_subset _ _
  have huF : S.filter (Bare G u) ⊆ N := by
    intro v hv
    obtain ⟨hvS, huv⟩ := mem_filter.mp hv
    have hvH := (mem_inter.mp hvS).2
    refine mem_filter.mpr ⟨hvS, ?_⟩
    intro hv7
    have := rank_twelve_no_eight_no_ten_a_high_neighbor_grade_nine ctx hH hAlpha hSp hB
      hvH (hNine v hvS) hv7 huH (flipBare huv)
    omega
  have huCross := card_le_card huF
  change bareContacts G S u ≤ N.card at huCross
  have hDefPoint (v : Fin 67) (hv : v ∈ N) : 1 ≤ 7 - spokes G H v := by
    obtain ⟨hvS, hv7⟩ := mem_filter.mp hv
    have := hSp v (mem_inter.mp hvS).2
    omega
  have hNLower : N.card ≤ ∑ v ∈ N, (7 - spokes G H v) := by
    simpa using sum_le_sum hDefPoint
  have hNUpper : (∑ v ∈ N, (7 - spokes G H v)) ≤ δ :=
    sum_le_sum_of_subset_of_nonneg hNSub (fun _ _ _ => Nat.zero_le _)
  have haJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega :
    0 < bareContacts G (J \ H) a)
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal hJ11
  have hDef : spokeDeficit G H J = S.card + δ := by
    unfold spokeDeficit
    change (∑ v ∈ S, (8 - spokes G H v)) = _
    calc
      _ = ∑ v ∈ S, (1 + (7 - spokes G H v)) := by
        apply sum_congr rfl
        intro v hv
        have := hSp v (mem_inter.mp hv).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp [δ]
  have hBudget := ctx.marked_budget hJ (mem_sdiff.mpr ⟨haH, haJ⟩)
  change effective G J + bareContacts G (J \ H) a + spokeDeficit G H J +
    markedShortage G H J a ≤ 5 * J.card + 2 * H.card + S.card at hBudget
  rw [hDef, hJ11, hH] at hBudget
  have huO : u ∈ (H \ J).erase a := mem_erase.mpr ⟨hau, mem_sdiff.mpr ⟨huH, huJ⟩⟩
  have huShort := single_le_sum (s := (H \ J).erase a) (f := fun v => 2 - bareContacts G S v)
    (fun _ _ => Nat.zero_le _) huO
  change 2 - bareContacts G S u ≤ markedShortage G H J a at huShort
  have hNC : N.card = δ := by omega
  have huN : S.filter (Bare G u) = N := by
    apply eq_of_subset_of_card_le huF
    change N.card ≤ bareContacts G S u
    omega
  have hN6 (v : Fin 67) (hv : v ∈ N) : spokes G H v = 6 := by
    have hSum : (∑ _v ∈ N, (1 : ℕ)) = ∑ v ∈ N, (7 - spokes G H v) := by
      simp only [sum_const, smul_eq_mul, mul_one]
      omega
    have hPoint := (sum_eq_sum_iff_of_le hDefPoint).mp hSum v hv
    omega
  have hN2 : N.card ≤ 2 := by omega
  refine ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal, hNine, ?_, hN2, ?_⟩
  · intro v hvS hv7
    have hvN : v ∈ N := mem_filter.mpr ⟨hvS, hv7⟩
    exact ⟨hN6 v hvN, (mem_filter.mp (huN.symm ▸ hvN)).2⟩
  · intro v hv hva hvu
    have hvJ := (mem_sdiff.mp hv).2
    have hUpper := rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess ctx hH hAlpha haH
      hJ hLocal hJ11 hWidth hRet hTotal hPure hvJ hva
    have hMono := card_le_card (filter_subset_filter (Bare G v) (show S ⊆ J from inter_subset_left))
    change bareContacts G S v ≤ bareContacts G J v at hMono
    have hPair : ({u, v} : Finset _) ⊆ (H \ J).erase a :=
      insert_subset huO (singleton_subset_iff.mpr (mem_erase.mpr ⟨hva, hv⟩))
    have hShort := sum_le_sum_of_subset_of_nonneg (f := fun v => 2 - bareContacts G S v)
      hPair (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [hvu.symm]), sum_singleton] at hShort
    change (2 - bareContacts G S u) + (2 - bareContacts G S v) ≤ markedShortage G H J a at hShort
    change bareContacts G S v = 2
    omega

#print axioms rank_twelve_no_eight_no_ten_one_lower_a_terminal
end Erdos151.Order67
