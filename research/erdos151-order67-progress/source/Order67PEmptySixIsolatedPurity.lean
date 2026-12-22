import Order67PEmptySixIsolatedGradeNine
import Order67PEmptySevenIsolatedGrade

/-! Purity of degree-nine highs with at least five spokes and six isolated hubs. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent
  omitted_of_positive_low_contacts effective_add_center_excess_le_raw)

open Classical in
theorem noP_six_isolated_grade_nine_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    (hGrade : ∀ x, bareDegree G x ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu5 : 5 ≤ spokes G H u)
    {v : Fin 67} (huv : G.Adj u v) : Bare G u v := by
  by_contra hNonbare
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  let I := insert v A
  let C := A \ H
  have hU6 : U.card = 6 := hCount
  have hA9 : A.card = 9 := (bare_row_card u).trans hu9
  have hvA : v ∉ A := fun h => hNonbare (mem_filter.mp h).2
  have hI : G.IsIndepSet I := indep_insert_of_misses (bare_row_independent u)
    (fun x hx hvx => (mem_filter.mp hx).2.2 ⟨v,huv.symm,hvx⟩)
  have hI10 : I.card = 10 := by change (insert v A).card = 10; rw [card_insert_of_notMem hvA,hA9]
  have hIsoA (x : Fin 67) (hx : x ∈ I) : x ∉ U := by
    intro hxU
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    rcases mem_insert.mp hx with rfl | hx
    · exact hIso x hxH hx8 u hu huv.symm
    · exact hIso x hxH hx8 u hu (mem_filter.mp hx).2.1.symm
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hu8 : spokes G H u ≠ 8 := fun he => by
    have hZero : A ∩ H = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      hIso u hu he x (mem_inter.mp hx).2 (mem_filter.mp (mem_inter.mp hx).1).2.1
    rw [hZero,card_empty,he,hu9] at hCut
    omega
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  change EnlargementChain I J m at hChain
  obtain ⟨hSize,hLost,hGain⟩ := enlargement_chain_bounds hChain
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let S := J ∩ H
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hR : spokes G H u ≤ r + m := by
    have hPart := card_sdiff_add_card_inter A H
    have hC : C.card = spokes G H u := by change (A \ H).card = _; omega
    have hLoss : (C \ J).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left J ((sdiff_subset : C ⊆ A).trans (subset_insert _ _)))).trans hLost
    have hPartC := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hLe : (C ∩ J).card ≤ r := card_le_card hSub
    omega
  have huJ := omitted_of_positive_low_contacts hJ (show 0 < r by omega)
  have hUnew : J ∩ U ⊆ J \ I := fun x hx =>
    mem_sdiff.mpr ⟨(mem_inter.mp hx).1,fun hh => hIsoA x hh (mem_inter.mp hx).2⟩
  have hK : k ≤ (J \ I).card := card_le_card hUnew
  have hMark := noP_isolated_marked_budget_by_count hG hNo14 hH hLow hSpokes hAlpha hP
    hIso hJ hu huJ
  change effective G J + r + δ ≤ 5 * J.card + 2 * (13 - U.card) + 3 * k + _ at hMark
  rw [hU6,if_neg hu8] at hMark
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    omega
  · have hf : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ h
    have hk6 : k = 6 := by omega
    have hδ0 : δ = 0 := by omega
    have hIHigh : (I ∩ H).card ≤ 5 := by
      have hSub : I ∩ H ⊆ insert v (A ∩ H) := by
        intro x hx
        obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
        rcases mem_insert.mp hxI with he | hxA
        · exact mem_insert.mpr (Or.inl he)
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hxA,hxH⟩)
      have hLe := (card_le_card hSub).trans (card_insert_le _ _)
      omega
    have hWidth := enlargement_chain_high_count (H := H) hChain
    change S.card + _ ≤ (I ∩ H).card + 2 * m at hWidth
    have hG8 (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 8 := by
      have hxH := (mem_inter.mp hx).2
      by_cases hx8 : spokes G H x = 8
      · have hZero : bareContacts G H x = 0 := by
          apply card_eq_zero.mpr
          exact eq_empty_iff_forall_notMem.mpr fun y hy =>
            hIso x hxH hx8 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1
        obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) x
        omega
      · have hDx : 7 - spokes G H x ≤ δ :=
          single_le_sum (s := S) (f := fun y => 7 - spokes G H y) (fun _ _ => Nat.zero_le _) hx
        have hx7 : spokes G H x = 7 := by have := hSpokes x hxH; omega
        exact noP_six_isolated_seven_spoke_degree_le_eight hG hNo14 hH hLow hSpokes hAlpha
          hP hCount hIso hGrade hxH hx7
    have hSumH := sum_le_sum hG8
    have hSumL := sum_le_sum (s := J \ H) fun x hx => hLow x (mem_sdiff.mp hx).2
    rw [sum_const,smul_eq_mul] at hSumH hSumL
    have hPart := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hPart
    have hRaw := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    rw [sdiff_inter_self_left] at hRaw
    change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
      ∑ x ∈ J, bareDegree G x at hRaw
    have hTotal : 9 ≤ bareContacts G J u + m := by
      have hLoss := (card_le_card (sdiff_subset_sdiff_left J (subset_insert v A))).trans hLost
      have hPart := card_sdiff_add_card_inter A J
      have hSub : A ∩ J ⊆ J.filter (Bare G u) := fun x hx =>
        mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
      have hLe : (A ∩ J).card ≤ bareContacts G J u := card_le_card hSub
      omega
    have hEx := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
    simp only [sdiff_empty] at hEx
    change effective G J + (bareContacts G J u - 2) ≤ ∑ x ∈ J, bareDegree G x at hEx
    omega

#print axioms noP_six_isolated_grade_nine_pure
end Erdos151.Order67.ThirteenHighThirteen
