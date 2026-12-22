import Order67PEmptySixElevenGrades

/-! The six-hub branch with no ordinary edges to non-hub highs. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_six_no_mixed_no_ten_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ G.Adj u v)
    {v : Fin 67} (hv : v ∈ H) (hvExact : spokes G H v = 7) :
    bareDegree G v ≠ 10 := by
  intro hb
  let U := H.filter fun y => spokes G H y = 8
  have hU6 : U.card = 6 := hCount
  have hUCap : bareContacts G U v = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxU,hvx⟩ := mem_filter.mp hx
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    exact hNoMixed x hxH hx8 v hv (by omega) hvx.1.symm
  obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) v
  let A := bareRow G v
  have hA : A.card = 10 := (bare_row_card v).trans hb
  change (A ∩ H).card + spokes G H v = bareDegree G v at hc
  obtain ⟨J,m,hJ,hLocal,hChain⟩ :=
    exists_ordinary_local_after_enlargements (bare_row_independent (G := G) v)
  change EnlargementChain A J m at hChain
  obtain ⟨hSize,hLost,hGain⟩ := enlargement_chain_bounds hChain
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  let r := bareContacts G (J \ H) v
  have hR : 7 ≤ r + m := by
    let C := A \ H
    have hPart := card_sdiff_add_card_inter A H
    have hC : C.card = 7 := by change (A \ H).card = 7; omega
    have hLoss : (C \ J).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : C ⊆ A))).trans hLost
    have hPartC := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G v) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hLe : (C ∩ J).card ≤ r := card_le_card hSub
    omega
  have hvJ := omitted_of_positive_low_contacts hJ (show 0 < r by omega)
  have hEq : A ∩ U = U.filter (Bare G v) := by
    ext x
    simp [A,bareRow,and_comm]
  have hK : (J ∩ U).card ≤ 2 * m := by
    have hSub : J ∩ U ⊆ (A ∩ U) ∪ (J \ A) := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      by_cases hxA : x ∈ A
      · exact mem_union_left _ (mem_inter.mpr ⟨hxA,hxU⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hxJ,hxA⟩)
    have hLe := (card_le_card hSub).trans (card_union_le _ _)
    rw [hEq] at hLe
    change (J ∩ U).card ≤ bareContacts G U v + (J \ A).card at hLe
    omega
  have hMark (f : ℕ) (hf : f ≤ effective G J) :
      f + 6 + r ≤ 5 * J.card + 26 + 2 * (J ∩ U).card := by
    have hh := noP_marked_non_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hv (by omega : spokes G H v ≠ 8) hvJ hf
    change f + U.card + r + _ + _ ≤ 5 * J.card + 26 + 2 * (J ∩ U).card at hh
    omega
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    have hCenter := TwelveHighUpper.effective_add_center_excess_le_raw
      (H := (∅ : Finset (Fin 67))) hJ hvJ
    simp only [sdiff_empty] at hCenter
    change effective G J + (bareContacts G J v - 2) ≤ ∑ x ∈ J, bareDegree G x at hCenter
    have hRet : r ≤ bareContacts G J v := card_le_card (filter_subset_filter _ sdiff_subset)
    have hWidth := enlargement_chain_high_count (H := H) hChain
    have hS3 : (J ∩ H).card ≤ 3 := by omega
    have hHi := sum_le_sum (s := J ∩ H) fun x hx =>
      noP_six_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount (mem_inter.mp hx).2
    have hLo := sum_le_sum (s := J \ H) fun x hx => hLow x (mem_sdiff.mp hx).2
    rw [sum_const,smul_eq_mul] at hHi hLo
    have hPart := card_sdiff_add_card_inter J H
    have hRaw := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    rw [sdiff_inter_self_left] at hRaw
    omega
  · have hh := hMark 74 (effective_floor_at_local_eleven hG hNo14 hJ hLocal h)
    omega
  · have hh := hMark 84 (effective_floor_at_local_twelve hG hNo14 hJ hLocal h)
    omega
  · have hh := hMark 95 (effective_floor_at_independent_thirteen hNo14 hJ h)
    omega

#print axioms noP_six_no_mixed_no_ten_seven


open Classical in
theorem noP_six_no_mixed_missed_high_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ G.Adj u v)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H)
    (hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      v ∈ J ∧ u ∉ J ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      ((J ∩ U).card = 4 ∨ (J ∩ U).card = 5) ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 8
        ≤ 2 * (J ∩ U).card := by
  intro U
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hn,ht,hr,hk⟩ :=
    noP_six_missed_high_cone_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv hMiss
  have hW := noP_six_missed_terminal_width hG hNo14 hH hLow hSpokes hAlpha hP hCount
    hJ hLocal hu hu8 huJ hn ht hr hk
  rcases hW with ⟨h11,h5,h6,hk⟩ | ⟨h12,h7,h5,hk⟩
  · exfalso
    obtain ⟨hk2,_,hGrades⟩ := noP_six_missed_terminal_eleven_grades hG hNo14 hH hLow hSpokes
      hAlpha hP hCount hJ hLocal hu hu8 huJ h11 h5 h6 hk
    have hX : (J ∩ (H \ U)).Nonempty := by
      by_contra he
      have hDisj : J ∩ H ⊆ J ∩ U := by
        intro x hx
        obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
        refine mem_inter.mpr ⟨hxJ,?_⟩
        by_contra hxU
        exact he ⟨x,mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩⟩
      have hh := card_le_card hDisj
      change (J ∩ U).card = 2 at hk2
      omega
    obtain ⟨x,hx⟩ := hX
    obtain ⟨hx10,hx7⟩ := hGrades x hx
    exact noP_six_no_mixed_no_ten_seven hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hNoMixed (mem_sdiff.mp (mem_inter.mp hx).2).1 hx7 hx10
  · refine ⟨J,hJ,hLocal,hvJ,huJ,h12,h7,h5,hk,?_⟩
    have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h12
    have hb := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP hJ hu huJ hf
    simp only [hu8,if_true] at hb
    change 84 + U.card + bareContacts G (J \ H) u +
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) ≤
      5 * J.card + 26 + 1 + 2 * (J ∩ U).card at hb
    rw [show U.card = 6 from hCount,h5,h12] at hb
    omega

#print axioms noP_six_no_mixed_missed_high_terminal
end Erdos151.Order67.ThirteenHighThirteen
