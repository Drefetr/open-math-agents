import Order67ThirteenHighTwelveNoEightNoTenOneLowerFourCycles
import Order67ThirteenHighTwelveNoEightNoTenOneLowerComponentCount
import Order67ThirteenHighTwelveNoEightNoTenOneLowerTerminalExclusive
import Order67ThirteenHighTwelveNoEightNoTenOneLowerTwinTerminal

/-! Five or more three-neighbour highs force more exclusive lows than the graph has. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (exclusiveLows)
open ThirteenHighThirteen (exclusiveLowSet mem_exclusiveLowSet sum_exclusiveLows_le_exclusiveLowSet)
open RankTwelveCrossing

open Classical in
theorem rank_twelve_no_eight_no_ten_one_lower_at_most_four_marks
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7) (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (huH : u ∈ H) (hu8 : bareDegree G u ≤ 8)
    (hOnly : ∀ x ∈ H, x ≠ u → bareDegree G x = 9) :
    (H.filter (Bare G u)).card ≤ 4 := by
  by_contra! hLarge
  let P := H.erase u
  let M := H.filter (Bare G u)
  let A := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)
  let F := P.attach.image (bareComponent G P)
  let U := F.filter (fun C => (C ∩ M).card = 2)
  let D := U.biUnion (fun C => C ∩ M)
  change 4 < M.card at hLarge
  have hP : P.card = 12 := by simp [P, card_erase_of_mem huH, hH]
  have hMP : M ⊆ P := fun x h =>
    mem_erase.mpr ⟨(mem_filter.mp h).2.1.ne.symm, (mem_filter.mp h).1⟩
  have hAP : A ⊆ P := by
    intro x hx
    obtain ⟨hxH, hx9, _⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨fun h => by rw [h] at hx9; omega, hxH⟩
  have hMA (x : Fin 67) (hx : x ∈ M) : x ∉ A := by
    intro hA
    obtain ⟨hxH, hx9, hx7⟩ := mem_filter.mp hA
    have := rank_twelve_no_eight_no_ten_a_high_neighbor_grade_nine ctx hH hAlpha hSp hB
      hxH hx9 hx7 huH (flipBare (mem_filter.mp hx).2)
    omega
  have hMInd (x : Fin 67) (hx : x ∈ M) (y : Fin 67) (hy : y ∈ M) : ¬ Bare G x y :=
    fun h => h.2 ⟨u, (mem_filter.mp hx).2.1, (mem_filter.mp hy).2.1⟩
  have hDeg := rank_twelve_no_eight_no_ten_one_lower_regular ctx hH hAlpha hSp hB haH ha9 ha7 huH hu8 hOnly
  obtain ⟨hF3, hF4⟩ := rank_twelve_no_eight_no_ten_one_lower_three_components ctx hH hAlpha hSp hB
    haH ha9 ha7 huH hu8 hOnly
  change F.card = 3 at hF3
  change ∀ C ∈ F, C.card = 4 at hF4
  have hCP (C : Finset (Fin 67)) (hC : C ∈ F) : C ⊆ P := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hC
    exact filter_subset _ _
  have hClosed (C : Finset (Fin 67)) (hC : C ∈ F) :
      ∀ v ∈ C, ∀ w ∈ P, Bare G v w → w ∈ C := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hC
    exact fun _ hv _ hw h => bareComponent_closed hv hw h
  have hCcap (C : Finset (Fin 67)) (hC : C ∈ F) : (C ∩ M).card ≤ 2 := by
    have hc := regular_closed_bare_independent_cap hDeg (hCP C hC) (hClosed C hC) hMInd
    have h4 := hF4 C hC
    omega
  obtain ⟨hCover, hSeparate⟩ := bareComponents_partition (G := G) (P := P)
  change F.biUnion id = P at hCover
  change (F : Set (Finset (Fin 67))).PairwiseDisjoint id at hSeparate
  have hApart (B : Finset (Finset (Fin 67))) (hBF : B ⊆ F) :
      (B : Set (Finset (Fin 67))).PairwiseDisjoint (fun C => C ∩ M) := by
    intro C hC E hE hCE
    exact (hSeparate (hBF hC) (hBF hE) hCE).mono inter_subset_left inter_subset_left
  have hMCover : F.biUnion (fun C => C ∩ M) = M := by
    ext x
    constructor
    · intro h
      obtain ⟨C, _, hx⟩ := mem_biUnion.mp h
      exact (mem_inter.mp hx).2
    · intro hx
      have h : x ∈ F.biUnion id := hCover.symm ▸ hMP hx
      obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨C, hC, mem_inter.mpr ⟨hxC, hx⟩⟩
  have hMsum := card_biUnion (hApart F Subset.rfl)
  rw [hMCover] at hMsum
  have hDsum := card_biUnion (hApart U (filter_subset _ _))
  change D.card = _ at hDsum
  have hDouble : D.card = 2 * U.card := by
    rw [hDsum, show (∑ C ∈ U, (C ∩ M).card) = ∑ _C ∈ U, (2 : ℕ) from
      sum_congr rfl (fun C hC => (mem_filter.mp hC).2)]
    simp [Nat.mul_comm]
  have hMcap : M.card ≤ 6 := by
    have hc := sum_le_sum (s := F) (f := fun C => (C ∩ M).card) (g := fun _ => (2 : ℕ)) hCcap
    rw [sum_const, smul_eq_mul, hF3] at hc
    omega
  have hUpper : M.card ≤ 3 + U.card := by
    have hc := sum_le_sum (s := F) (f := fun C => (C ∩ M).card)
      (g := fun C => 1 + if (C ∩ M).card = 2 then 1 else 0) (fun C hC => by
        have h2 := hCcap C hC
        split <;> omega)
    rw [sum_add_distrib, sum_const, smul_eq_mul, hF3, ← sum_filter] at hc
    rw [sum_const, smul_eq_mul, mul_one] at hc
    exact hMsum.trans_le (by simpa [U] using hc)
  obtain ⟨hAM, _, huDef⟩ := rank_twelve_no_eight_no_ten_one_lower_spoke_sets ctx hH hAlpha hSp hB
    haH ha9 ha7 huH hu8 hOnly
  change A.card + M.card = 12 at hAM
  change M.card ≤ 7 - spokes G H u + 1 at huDef
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨huI, hWidth, _, _⟩ := rank_twelve_no_eight_no_ten_one_lower_maximum ctx hH hAlpha hSp hB
    haH ha9 ha7 huH hu8 hOnly hI.isIndepSet (hI.card_eq.trans hAlpha)
  have hISub : I ∩ H ⊆ P := fun x hx =>
    mem_erase.mpr ⟨fun e => huI (e ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
  have hDSub : D ⊆ M := fun x hx => by
    obtain ⟨_, _, hx⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hx).2
  have hFiveD (v : Fin 67) (hv : v ∈ D) : 5 ≤ (exclusiveLows G P v).card := by
    obtain ⟨C, hCU, hvCM⟩ := mem_biUnion.mp hv
    obtain ⟨hvC, hvM⟩ := mem_inter.mp hvCM
    obtain ⟨hCF, hC2⟩ := mem_filter.mp hCU
    have hRem : 0 < ((C ∩ M).erase v).card := by rw [card_erase_of_mem hvCM, hC2]; decide
    obtain ⟨w, hw⟩ := card_pos.mp hRem
    obtain ⟨hwv, hwCM⟩ := mem_erase.mp hw
    obtain ⟨hwC, hwM⟩ := mem_inter.mp hwCM
    have hRows := regular_four_component_equal_rows hP hDeg hISub
      (hI.isIndepSet.mono (coe_subset.mpr inter_subset_left)) hWidth (hCP C hCF)
      (hClosed C hCF) (hF4 C hCF) hvC hwC (hMInd v hvM w hwM)
    have hTwin : H.filter (Bare G v) = H.filter (Bare G w) := by
      ext x
      by_cases hxu : x = u
      · subst x
        simp only [mem_filter, huH, true_and]
        exact iff_of_true (flipBare (mem_filter.mp hvM).2) (flipBare (mem_filter.mp hwM).2)
      · have he := congrArg (fun X : Finset (Fin 67) => x ∈ X) hRows
        simpa [P, hxu] using Iff.of_eq he
    have hvP := hMP hvM
    obtain ⟨hvu, hvH⟩ := mem_erase.mp hvP
    have hv9 := hOnly v hvH hvu
    have hv6 := ((rank_twelve_no_eight_no_ten_one_lower_types ctx hH hAlpha hSp hB
      haH ha9 ha7 huH hu8 hOnly v hvH hvu).resolve_left (fun h => hMA v hvM (mem_filter.mpr ⟨hvH, hv9, h⟩))).1
    obtain ⟨J, hJ, hLocal, hJ11, hJ6, huJ, hRet, hTotal, hNine⟩ :=
      rank_twelve_no_eight_no_ten_one_lower_twin_terminal ctx hH hAlpha hSp hB hvH hv9 hv6
        hwv.symm hTwin huH hu8 (by omega) (flipBare (mem_filter.mp hvM).2)
    exact rank_twelve_one_lower_terminal_exclusive ctx hH hAlpha hvH huH huJ hDeg hJ hLocal
      hJ11 hJ6 (fun x hx => (hNine x hx).le) hRet hTotal
  have hFiveA (v : Fin 67) (hv : v ∈ A) : 5 ≤ (exclusiveLows G P v).card := by
    obtain ⟨hvH, hv9, hv7⟩ := mem_filter.mp hv
    obtain ⟨J, hJ, hLocal, hJ11, hJ6, _, hRet, hTotal, hNine, _, _, _⟩ :=
      rank_twelve_no_eight_no_ten_one_lower_a_terminal ctx hH hAlpha hSp hB hvH hv9 hv7 huH hu8
    have huJ : u ∉ J := fun h => by have h9 := hNine u (mem_inter.mpr ⟨h, huH⟩); omega
    exact rank_twelve_one_lower_terminal_exclusive ctx hH hAlpha hvH huH huJ hDeg hJ hLocal
      hJ11 hJ6 (fun x hx => (hNine x hx).le) hRet hTotal
  have hAD : Disjoint A D := Finset.disjoint_left.mpr fun x hx h => hMA x (hDSub h) hx
  have hRSub : A ∪ D ⊆ P := fun x hx => (mem_union.mp hx).elim (fun h => hAP h) (fun h => hMP (hDSub h))
  have hEligible : exclusiveLowSet G P (A ∪ D) ⊆ lows H := by
    intro l hl
    obtain ⟨hlP, v, _, _, hUniq⟩ := mem_exclusiveLowSet.mp hl
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hlH
    have hlu : l = u := by by_contra h; exact hlP (mem_erase.mpr ⟨h, hlH⟩)
    subst l
    have he : M ⊆ {v} := fun w hw => mem_singleton.mpr (hUniq w (hMP hw) (flipBare (mem_filter.mp hw).2))
    have h := card_le_card he
    rw [card_singleton] at h
    omega
  have hTotal := (sum_exclusiveLows_le_exclusiveLowSet (G := G) hRSub).trans (card_le_card hEligible)
  have hFive : 5 * (A ∪ D).card ≤ ∑ x ∈ A ∪ D, (exclusiveLows G P x).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := A ∪ D) (f := fun _ => (5 : ℕ))
      (g := fun x => (exclusiveLows G P x).card) (fun x hx => (mem_union.mp hx).elim (hFiveA x) (hFiveD x)))
  rw [card_union_of_disjoint hAD] at hFive
  have hL : (lows H).card = 54 := by simp [lows, card_sdiff_of_subset (subset_univ H), hH]
  omega

#print axioms rank_twelve_no_eight_no_ten_one_lower_at_most_four_marks
end Erdos151.Order67
