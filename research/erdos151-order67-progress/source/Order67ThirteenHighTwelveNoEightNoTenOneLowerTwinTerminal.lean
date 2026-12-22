import Order67ThirteenHighTwelveNoEightNineSixSuccessorChain
import Order67ThirteenHighTwelveElevenThreeRetainFourDeficit
import Order67ThirteenHighTwelveNoEightATerminalPureNoLowGrade

/-! Twin (9,6) vertices force an eleven terminal that drops their lower-grade common neighbour. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_no_ten_one_lower_twin_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v w u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7) (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv6 : spokes G H v = 6)
    (hvw : v ≠ w) (hTwin : H.filter (Bare G v) = H.filter (Bare G w))
    (huH : u ∈ H) (hu8 : bareDegree G u ≤ 8) (huDef : 4 ≤ 7 - spokes G H u)
    (hvu : Bare G v u) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 11 ∧
      (J ∩ H).card = 6 ∧ u ∉ J ∧
      5 ≤ bareContacts G (J \ H) v ∧ 7 ≤ bareContacts G J v ∧
      (∀ x ∈ J ∩ H, bareDegree G x = 9) := by
  let B := bareRow G v
  let X := B ∩ H
  have hX3 : X.card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) v).1
    change X.card + spokes G H v = bareDegree G v at h
    omega
  have huX : u ∈ X := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvu⟩, huH⟩
  have hRowSum : (∑ z ∈ X, bareDegree G z) ≤ 28 := by
    have h := sum_le_sum (s := X) (fun z hz => hB z (mem_inter.mp hz).2)
    rw [sum_const, smul_eq_mul, hX3] at h
    omega
  have hRawCap (J : Finset (Fin 67)) :
      (∑ x ∈ J, bareDegree G x) + (if u ∈ J then 1 else 0) ≤
        5 * J.card + 4 * (J ∩ H).card := by
    let S := J ∩ H
    have hHigh (x : Fin 67) (hx : x ∈ S) : bareDegree G x + (if x = u then 1 else 0) ≤ 9 := by
      by_cases he : x = u
      · subst x
        simp
        omega
      · simpa [he] using hB x (mem_inter.mp hx).2
    have hHsum := sum_le_sum hHigh
    rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq'] at hHsum
    have he : u ∈ S ↔ u ∈ J := by simp [S, huH]
    simp only [he] at hHsum
    have hLow := sum_le_sum (s := J \ H) (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hPart := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
    rw [show J \ S = J \ H from sdiff_inter_self_left J H] at hPart
    have hCard : (J \ H).card + S.card = J.card := card_sdiff_add_card_inter J H
    change _ ≤ 5 * J.card + 4 * S.card
    omega
  rcases rank_twelve_no_eight_nine_six_successor_with_both_chains ctx hH hAlpha hSp hvH hv9 hv6 hRowSum
    with ⟨I, hI, hLocal, hI10, hWidth, hRet, hTotal, hChain⟩ |
      ⟨J, hJ, hLocal, hJ11, hWidth, hRet, hTotal, hChain⟩
  · have hf : 63 ≤ effective G I := effective_floor_at_local_ten ctx.fourFree ctx.no14 hI hLocal hI10
    have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega :
      0 < bareContacts G (I \ H) v)
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
    have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
    have hUpper := hRawCap I
    have hI5 : (I ∩ H).card = 5 := by omega
    have hKeep : X ⊆ I := (enlargement_chain_of_full_high_gain (H := H) hChain
      (by change (I ∩ H).card = X.card + 2 * 1; omega)).1
    have huI := hKeep huX
    simp [huI] at hUpper
    have hWSub : X ⊆ I.filter (Bare G w) := by
      intro z hz
      have hzv : z ∈ H.filter (Bare G v) :=
        mem_filter.mpr ⟨(mem_inter.mp hz).2, (mem_filter.mp (mem_inter.mp hz).1).2⟩
      rw [hTwin] at hzv
      exact mem_filter.mpr ⟨hKeep hz, (mem_filter.mp hzv).2⟩
    have hW3 := card_le_card hWSub
    change X.card ≤ bareContacts G I w at hW3
    have hwI : w ∉ I := by
      intro hwI
      have hwu := (mem_filter.mp (hWSub huX)).2
      exact hI hwI huI hwu.1.ne hwu.1
    have hBoth := effective_sum_add_two_excess_le_bare_sum hI hvI hwI hvw
    change effective G I + (bareContacts G I v - 2) + (bareContacts G I w - 2) ≤ _ at hBoth
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal hJ11
    have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega :
      0 < bareContacts G (J \ H) v)
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
    have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvJ⟩)
    have hUpper := hRawCap J
    have hJ6 : (J ∩ H).card = 6 := by
      have hDef := rank_twelve_eleven_retaining_four_deficit_le_three ctx hH hAlpha hSp hvH hJ hJ11 hRet
      have hNot7 : (J ∩ H).card ≠ 7 := by
        intro h7
        have hKeep : X ⊆ J := (enlargement_chain_of_full_high_gain (H := H) hChain
          (by change (J ∩ H).card = X.card + 2 * 2; omega)).1
        have hU := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
          (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hKeep huX, huH⟩)
        omega
      omega
    have huJ : u ∉ J := by
      intro huJ
      simp [huJ] at hUpper
      omega
    have hLow6 : (B \ H).card = 6 := by
      have h := card_sdiff_add_card_inter B H
      have hB9 : B.card = 9 := hv9
      change (B \ H).card + X.card = B.card at h
      omega
    have hLostHigh : 0 < (X \ J).card := card_pos.mpr ⟨u, mem_sdiff.mpr ⟨huX, huJ⟩⟩
    have hKeepLow := enlargement_chain_retains_lows hChain
      (show X ⊆ B from inter_subset_left) (sdiff_subset : B \ H ⊆ B)
      (show Disjoint X (B \ H) from by
        apply Finset.disjoint_left.mpr
        intro z hzX hzL
        exact (mem_sdiff.mp hzL).2 (mem_inter.mp hzX).2)
    have hRetain := card_le_card (show (B \ H) ∩ J ⊆ (J \ H).filter (Bare G v) from by
      intro z hz
      obtain ⟨hzB, hzJ⟩ := mem_inter.mp hz
      obtain ⟨hzB, hzH⟩ := mem_sdiff.mp hzB
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzJ, hzH⟩, (mem_filter.mp hzB).2⟩)
    change ((B \ H) ∩ J).card ≤ bareContacts G (J \ H) v at hRetain
    have hRet5 : 5 ≤ bareContacts G (J \ H) v := by omega
    refine ⟨J, hJ, hLocal, hJ11, hJ6, huJ, hRet5, hTotal, ?_⟩
    intro x hx
    have hx9 := hB x (mem_inter.mp hx).2
    by_contra! hn
    exact rank_twelve_no_eight_a_terminal_pure_no_low_grade ctx hvH hJ hLocal
      hJ11 hJ6 hRet5 hTotal (fun z hz => hB z (mem_inter.mp hz).2)
      (mem_inter.mp hx).2 (mem_inter.mp hx).1 (by omega)

#print axioms rank_twelve_no_eight_no_ten_one_lower_twin_terminal
end Erdos151.Order67
