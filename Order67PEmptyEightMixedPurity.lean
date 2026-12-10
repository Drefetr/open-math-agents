import Order67PEmptyEightTerminals
import Order67PEmptyMarkedUBudget

/-! Purity of the `(9,7)` hubs in the rank-thirteen mixed `P = empty` case. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

private theorem eight_mixed_purity_bare_symm {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z, hzy, hyx⟩ => h.2 ⟨z, hyx, hzy⟩⟩

open Classical in
/-- Every `(9,7)` high is pure when the eight-spoke class supplies a low
triple. A nonbare ordinary neighbor creates a ten-set whose local successors
of sizes ten through twelve exceed their raw width bounds; a size-thirteen
successor retains four low spokes and contradicts the low-triple cap. -/
theorem noP_eight_mixed_nine_seven_pure_of_low_triple
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hTriple : ∃ y ∉ H, 3 ≤ bareContacts G (H.filter fun x => spokes G H x = 8) y)
    {u : Fin 67} (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu7 : spokes G H u = 7) :
    ∀ v, G.Adj u v → Bare G u v := by
  classical
  let B := bareRow G u
  have hBInd : G.IsIndepSet B := bare_row_independent u
  have hB9 : B.card = 9 := (bare_row_card u).trans hu9
  have hBWidth : (B ∩ H).card = 2 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hRet : bareContacts G (B \ H) u = 7 := by
    have hEq : bareContacts G (B \ H) u = spokes G H u := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hLowCard : (B \ H).card = 7 := by
    have hEq : ((B \ H).filter (Bare G u)) = B \ H := by
      apply filter_eq_self.mpr
      intro x hx
      exact (mem_filter.mp (mem_sdiff.mp hx).1).2
    change ((B \ H).filter (Bare G u)).card = 7 at hRet
    rw [hEq] at hRet
    exact hRet
  have hAll : bareContacts G B u = 9 := by
    change (B.filter (Bare G u)).card = 9
    have hEq : B.filter (Bare G u) = B := by
      apply filter_eq_self.mpr
      intro x hx
      exact (mem_filter.mp hx).2
    rw [hEq, hB9]
  intro v huv
  by_contra hNot
  have hvB : v ∉ B := fun h => hNot (mem_filter.mp h).2
  have hMiss : ∀ x ∈ B, ¬ G.Adj v x := by
    intro x hx hvx
    exact (mem_filter.mp hx).2.2 ⟨v, huv.symm, hvx⟩
  let I := insert v B
  have hI : G.IsIndepSet I := indep_insert_of_misses hBInd hMiss
  have hI10 : I.card = 10 := by dsimp [I]; rw [card_insert_of_notMem hvB, hB9]
  have hWidthI : (I ∩ H).card ≤ 3 := by
    have hSub : I ∩ H ⊆ insert v (B ∩ H) := by
      intro x hx
      rcases mem_insert.mp (mem_inter.mp hx).1 with rfl | hxB
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hxB, (mem_inter.mp hx).2⟩)
    have hLe := card_le_card hSub
    have hc := card_insert_le v (B ∩ H)
    omega
  obtain ⟨J, m, hJ, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hI
  change EnlargementChain I J m at hChain
  obtain ⟨hSize, hLost, _⟩ := enlargement_chain_bounds hChain
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hRankEq : J.card = 10 + m := by omega
  have hWidth' : (J ∩ H).card ≤ 3 + 2 * m := by
    change (J ∩ H).card ≤ _
    omega
  have hRetain : 7 ≤ bareContacts G (J \ H) u + m := by
    have hPart := card_sdiff_add_card_inter (B \ H) J
    have hCsub : B \ H ⊆ I := fun x hx => mem_insert_of_mem (mem_sdiff.mp hx).1
    have hLoss : ((B \ H) \ J).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left J hCsub)).trans hLost
    have hSub : (B \ H) ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxBH, hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxB, hxH⟩ := mem_sdiff.mp hxBH
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ, hxH⟩, (mem_filter.mp hxB).2⟩
    have hLe := card_le_card hSub
    rw [hLowCard] at hPart
    have hLe' : ((B \ H) ∩ J).card ≤ bareContacts G (J \ H) u := by
      simpa [bareContacts] using hLe
    omega
  have hAllContact : 9 ≤ bareContacts G J u + m := by
    have hPart := card_sdiff_add_card_inter B J
    have hSub : B ∩ J ⊆ J.filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2⟩
    have hLe := card_le_card hSub
    rw [hB9] at hPart
    have hLe' : (B ∩ J).card ≤ bareContacts G J u := by
      simpa [bareContacts] using hLe
    have hBsub : B ⊆ I := subset_insert _ _
    have hLossB : (B \ J).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left J hBsub)).trans hLost
    omega
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hCenter := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hCenter
  change effective G J + (bareContacts G J u - 2) ≤ (∑ x ∈ J, bareDegree G x) at hCenter
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 5 * J.card + 4 * (J ∩ H).card := by
    have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
      have h := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
      rw [sum_const, smul_eq_mul] at h
      simpa [Nat.mul_comm] using h
    have hHighSum : (∑ x ∈ J ∩ H, bareDegree G x) ≤ 9 * (J ∩ H).card := by
      have h := sum_le_sum (s := J ∩ H)
        (fun x hx => hGrade x (mem_inter.mp hx).2)
      rw [sum_const, smul_eq_mul] at h
      simpa [Nat.mul_comm] using h
    have hSplit := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    rw [sdiff_inter_self_left] at hSplit
    have hPart := card_sdiff_add_card_inter J H
    omega
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with hn | hn | hn | hn
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal hn
    have hEx : 7 ≤ bareContacts G J u - 2 := by omega
    have hRawLo := hCenter
    change _ ≤ (∑ x ∈ J, bareDegree G x) at hRawLo
    have hRawHi := hRawUpper
    rw [hn] at hRawHi
    have ht : (J ∩ H).card ≤ 3 := by omega
    have hBound : 5 * 10 + 4 * 3 ≤ 62 := by omega
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal hn
    have hEx : 6 ≤ bareContacts G J u - 2 := by omega
    have hRawLo := hCenter
    change _ ≤ (∑ x ∈ J, bareDegree G x) at hRawLo
    have hRawHi := hRawUpper
    rw [hn] at hRawHi
    have ht : (J ∩ H).card ≤ 5 := by omega
    have hBound : 5 * 11 + 4 * 5 ≤ 75 := by omega
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hn
    have hEx : 5 ≤ bareContacts G J u - 2 := by omega
    have hRawLo := hCenter
    change _ ≤ (∑ x ∈ J, bareDegree G x) at hRawLo
    have hRawHi := hRawUpper
    rw [hn] at hRawHi
    have ht : (J ∩ H).card ≤ 7 := by omega
    have hBound : 5 * 12 + 4 * 7 ≤ 88 := by omega
    omega
  · rcases hTriple with ⟨y, hyH, hy3⟩
    have hLowKeep : 4 ≤ bareContacts G (J \ H) u := by omega
    have huOut : u ∉ J := by
      intro huIn
      have hrPos : 0 < bareContacts G (J \ H) u := by omega
      have hrPos' : 0 < ((J \ H).filter (Bare G u)).card := by
        simpa [bareContacts] using hrPos
      obtain ⟨x, hx⟩ := card_pos.mp hrPos'
      have hxJ := (mem_sdiff.mp (mem_filter.mp hx).1).1
      have hxBare := (mem_filter.mp hx).2
      exact hJ huIn hxJ hxBare.1.ne hxBare.1
    have hCap := noP_eight_no_maximum_retaining_four_of_low_triple
      hG hNo14 hH hLow hSpokes hAlpha hP hCount hyH hy3 hJ hn hu huOut
    change bareContacts G (J \ H) u ≤ 3 at hCap
    omega

#print axioms noP_eight_mixed_nine_seven_pure_of_low_triple

end Erdos151.Order67.ThirteenHighThirteen
