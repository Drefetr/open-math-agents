import Order67ThirteenHighTwelveNoEightNineSixLocalTen

/-! Every (9,6) high is pure in the no-eight rank-twelve branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_no_eight_nine_six_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hwH : w ∈ H) (hw9 : bareDegree G w = 9) (hw6 : spokes G H w = 6) :
    ∀ z, G.Adj w z → Bare G w z := by
  intro z hwz
  by_contra hNot
  let B := bareRow G w
  let I := insert z B
  have hB : G.IsIndepSet B := bare_row_independent w
  have hzB : z ∉ B := fun hzB => hNot (mem_filter.mp hzB).2
  have hMiss : ∀ x ∈ B, ¬ G.Adj z x := by
    intro x hx hzx
    have hwx := (mem_filter.mp hx).2
    exact hwx.2 ⟨ z, hwz.symm, hzx ⟩
  have hI : G.IsIndepSet I := indep_insert_of_misses hB hMiss
  have hB9 : B.card = 9 := (bare_row_card w).trans hw9
  have hI10 : I.card = 10 := by change (insert z B).card = 10; rw [card_insert_of_notMem hzB, hB9]
  have hB3 : (B ∩ H).card = 3 := by
    have hc := (bare_row_cut (G := G) (H := H) w).1
    change (B ∩ H).card + spokes G H w = bareDegree G w at hc
    omega
  have hIWidth : (I ∩ H).card ≤ 4 := by
    have hSub : I ∩ H ⊆ insert z (B ∩ H) := by
      intro x hx
      have hxI := (mem_inter.mp hx).1
      have hxH := (mem_inter.mp hx).2
      rcases mem_insert.mp hxI with he | hxB
      . exact mem_insert.mpr (Or.inl he)
      . exact mem_insert.mpr (Or.inr (mem_inter.mpr ⟨ hxB, hxH ⟩))
    have hc := card_le_card hSub
    have hins := card_insert_le z (B ∩ H)
    omega
  have hOld : bareContacts G (B \ H) w = 6 := by
    have he : bareContacts G (B \ H) w = spokes G H w := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G B w = 9 := by
    change (B.filter (Bare G w)).card = 9
    have he : B.filter (Bare G w) = B := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hB9]
  have hSubLow : B \ H ⊆ I \ H := by
    intro x hx
    exact mem_sdiff.mpr ⟨ mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2 ⟩
  have hLowContact := card_le_card (filter_subset_filter (Bare G w) hSubLow)
  change bareContacts G (B \ H) w ≤ bareContacts G (I \ H) w at hLowContact
  have hContact := card_le_card (filter_subset_filter (Bare G w) (subset_insert z B))
  change bareContacts G B w ≤ bareContacts G I w at hContact
  have hRet : 6 ≤ bareContacts G (I \ H) w := by omega
  have hTotal : 9 ≤ bareContacts G I w := by omega
  have hLocal : OrdinaryLocal G I := by
    by_contra hNotLocal
    obtain ⟨ J, hJ, hStep ⟩ := exists_ordinary_enlargement_step hI hNotLocal
    have hJ11 : J.card = 11 := by rw [hStep.size, hI10]
    have hDrop := low_contacts_drop_at_most_one (H := H) w hStep
    have hAllDrop := low_contacts_drop_at_most_one (H := ∅) w hStep
    simp only [sdiff_empty] at hAllDrop
    have hJRet : 5 ≤ bareContacts G (J \ H) w := by omega
    have hJTotal : 8 ≤ bareContacts G J w := by omega
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hJWidth := enlargement_chain_high_count (H := H) hChain
    have hJWidth6 : (J ∩ H).card ≤ 6 := by omega
    have hProfile := rank_twelve_no_eight_eleven_six_low_five_total_eight_profile c hH hAlpha hSpokes
      hwH hJ hJ11 hJWidth6 hJRet hJTotal
    have hFour : (I ∩ H).card = 4 := by omega
    have hzH : z ∈ H := by
      by_contra hzH
      have he : I ∩ H = B ∩ H := by
        ext x
        simp only [I, mem_inter, mem_insert]
        constructor
        . rintro ⟨ (rfl | hx), hxH ⟩
          . exact False.elim (hzH hxH)
          . exact ⟨ hx, hxH ⟩
        . rintro ⟨ hx, hxH ⟩
          exact ⟨ Or.inr hx, hxH ⟩
      rw [he, hB3] at hFour
      omega
    have hzI : z ∈ I := mem_insert_self _ _
    have hzLostZero : ((I ∩ H) \ J).card = 0 := by omega
    have hKeep : I ∩ H ⊆ J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hzLostZero)
    have hzJ := hKeep (mem_inter.mpr ⟨ hzI, hzH ⟩)
    have hzProfile := hProfile.2 z (mem_inter.mpr ⟨ hzJ, hzH ⟩)
    have hzBare : Bare G z w := by
      rcases hzProfile with hp | hp
      . exact rank_twelve_nine_seven_pure c hH hAlpha hSpokes hzH hp.1 hp.2 w hwz.symm
      . exact rank_twelve_grade_ten_five_spokes_pure c hH hAlpha hSpokes hzH hp.1 (by omega) w hwz.symm
    exact hNot ⟨ hzBare.1.symm, fun ⟨ t, hwt, hzt ⟩ => hzBare.2 ⟨ t, hzt, hwt ⟩ ⟩
  exact rank_twelve_no_eight_no_local_ten_four_high_six_low_nine_total c hH hAlpha hSpokes
    hwH hI hLocal hI10 hIWidth hRet hTotal

#print axioms rank_twelve_no_eight_nine_six_pure
end Erdos151.Order67
