import Order67ThirteenHighTwelveOneLowerSupportFamily
import Order67ThirteenHighTwelveNoEightNoTenOneLowerComplement

/-! If there is one lower-grade high, the other twelve form three four-cycles. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveCrossing

open Classical in
def oneLowerAProbe (G : SimpleGraph (Fin 67)) (H P : Finset (Fin 67)) : Set (Finset (Fin 67)) :=
  {Y | Y ⊆ P ∧ ∃ J : Finset (Fin 67), ∃ v ∈ H,
    bareDegree G v = 9 ∧ spokes G H v = 7 ∧
    G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 11 ∧ (J ∩ H).card = 6 ∧ Y = J ∩ H ∧
    5 ≤ bareContacts G (J \ H) v ∧ 7 ≤ bareContacts G J v}

open Classical in
theorem rank_twelve_no_eight_no_ten_one_lower_support_family
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (huH : u ∈ H) (hu8 : bareDegree G u ≤ 8)
    (hOnly : ∀ v ∈ H, v ≠ u → bareDegree G v = 9) :
    let P := H.erase u
    let F := P.attach.image (bareComponent G P)
    let M := H.filter (Bare G u)
    let Q := oneLowerAProbe G H P
    (F.card = 3 ∧ ∀ C ∈ F, C.card = 4) ∧
    (∀ Y ∈ Q, (Y ∩ M).card ≤ 2) ∧
    (∃ S ∈ Q,
      (∀ Y ∈ Q, ∀ C ∈ F, C ∩ Y = C ∩ S ∨ C ∩ Y = C \ S) ∧
      (∀ C ∈ F, ∃ Y ∈ Q, C ∩ Y = C \ S)) := by
  intro P F M Q
  have hP12 : P.card = 12 := by change (H.erase u).card = 12; rw [card_erase_of_mem huH, hH]
  have hMP : M ⊆ P := by
    intro v hv
    obtain ⟨hvH, huv⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨huv.1.ne.symm, hvH⟩
  have hMInd (v : Fin 67) (hv : v ∈ M) (w : Fin 67) (hw : w ∈ M) : ¬ Bare G v w :=
    fun h => h.2 ⟨u, (mem_filter.mp hv).2.1, (mem_filter.mp hw).2.1⟩
  have hDeg := rank_twelve_no_eight_no_ten_one_lower_regular ctx hH hAlpha hSp hB haH ha9 ha7 huH hu8 hOnly
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hM4 : 4 ≤ M.card := (rank_twelve_no_eight_no_ten_one_lower_maximum
    ctx hH hAlpha hSp hB haH ha9 ha7 huH hu8 hOnly hMax.isIndepSet (hMax.card_eq.trans hAlpha)).2.2.2
  have hObtain (v : Fin 67) (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
      ∃ Y ∈ Q, v ∉ Y := by
    obtain ⟨J, hJ, hLocal, hJ11, hWidth, _, hRet, hTotal, hNine, _, _, _⟩ :=
      rank_twelve_no_eight_no_ten_one_lower_a_terminal ctx hH hAlpha hSp hB hvH hv9 hv7 huH hu8
    have hYSub : J ∩ H ⊆ P := by
      intro x hx
      have hx9 := hNine x hx
      exact mem_erase.mpr ⟨fun he => by rw [he] at hx9; omega, (mem_inter.mp hx).2⟩
    have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega :
      0 < bareContacts G (J \ H) v)
    exact ⟨J ∩ H, ⟨hYSub, J, v, hvH, hv9, hv7, hJ, hLocal, hJ11, hWidth, rfl, hRet, hTotal⟩,
      fun h => hvJ (mem_inter.mp h).1⟩
  obtain ⟨S, hS, _⟩ := hObtain a haH ha9 ha7
  have hSub (Y : Finset (Fin 67)) (hY : Y ∈ Q) : Y ⊆ P := hY.1
  have hSupport (Y : Finset (Fin 67)) (hY : Y ∈ Q) : G.IsIndepSet Y ∧ Y.card = 6 := by
    obtain ⟨_, J, v, hvH, hv9, hv7, hJ, hLocal, hJ11, hWidth, rfl, hRet, hTotal⟩ := hY
    exact ⟨hJ.mono (coe_subset.mpr inter_subset_left), hWidth⟩
  have hCount (Y : Finset (Fin 67)) (hY : Y ∈ Q) : (Y ∩ M).card ≤ 2 := by
    obtain ⟨_, J, v, hvH, hv9, hv7, hJ, hLocal, hJ11, hWidth, rfl, hRet, hTotal⟩ := hY
    have hDef := rank_twelve_eleven_retaining_five_deficit_le_two ctx hH hAlpha hSp hvH hJ hJ11 hRet
    have hOne (x : Fin 67) (hx : x ∈ (J ∩ H) ∩ M) : 1 ≤ 7 - spokes G H x := by
      obtain ⟨hxH, hux⟩ := mem_filter.mp (mem_inter.mp hx).2
      have hx9 := hOnly x hxH hux.1.ne.symm
      have hs := hSp x hxH
      by_contra! h
      have := rank_twelve_no_eight_no_ten_a_high_neighbor_grade_nine ctx hH hAlpha hSp hB
        hxH hx9 (by omega) huH (flipBare hux)
      omega
    have hLower : ((J ∩ H) ∩ M).card ≤ ∑ x ∈ (J ∩ H) ∩ M, (7 - spokes G H x) := by
      simpa using sum_le_sum hOne
    have hUpper := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
      (inter_subset_left : (J ∩ H) ∩ M ⊆ J ∩ H) (fun _ _ _ => Nat.zero_le _)
    omega
  have hOmit (v : Fin 67) (hv : v ∈ P \ M) : ∃ Y ∈ Q, v ∉ Y := by
    obtain ⟨hvP, hvM⟩ := mem_sdiff.mp hv
    obtain ⟨hvu, hvH⟩ := mem_erase.mp hvP
    have hv7 : spokes G H v = 7 :=
      (rank_twelve_no_eight_no_ten_one_lower_types ctx hH hAlpha hSp hB haH ha9 ha7 huH hu8 hOnly v hvH hvu
        ).resolve_right (fun h => hvM (mem_filter.mpr ⟨hvH, h.2⟩))
    exact hObtain v hvH (hOnly v hvH hvu) hv7
  obtain ⟨hSInd, hS6⟩ := hSupport S hS
  obtain ⟨hCover, hSeparate⟩ := bareComponents_partition (G := G) (P := P)
  change F.biUnion id = P at hCover
  change (F : Set (Finset (Fin 67))).PairwiseDisjoint id at hSeparate
  obtain ⟨hF3, hSumSides, hSides⟩ := regular_support_component_count hP12 hDeg (hSub S hS) hSInd hS6
  change F.card ≤ 3 at hF3
  change (∑ C ∈ F, (C ∩ S).card) = 6 at hSumSides
  have hParity (Y : Finset (Fin 67)) (hY : Y ∈ Q) (C : Finset (Fin 67)) (hC : C ∈ F) :
      C ∩ Y = C ∩ S ∨ C ∩ Y = C \ S := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hC
    obtain ⟨hYInd, hY6⟩ := hSupport Y hY
    exact regular_support_component_sides hP12 hDeg (hSub Y hY) (hSub S hS) hY6 hS6 hYInd hSInd x
  have hHalf (C : Finset (Fin 67)) (hC : C ∈ F) :
      2 ≤ (C ∩ S).card ∧ (C ∩ M).card ≤ (C ∩ S).card := by
    obtain ⟨hLo, hSize⟩ := hSides C hC
    obtain ⟨x, _, rfl⟩ := mem_image.mp hC
    have hCP : bareComponent G P x ⊆ P := filter_subset _ _
    have hClosed : ∀ v ∈ bareComponent G P x, ∀ w ∈ P, Bare G v w → w ∈ bareComponent G P x :=
      fun _ hv _ hw h => bareComponent_closed hv hw h
    have he := regular_closed_bare_independent_cap hDeg hCP hClosed hMInd
    exact ⟨hLo, by omega⟩
  have hFPositive : 0 < F.card := by
    have haP : a ∈ P := mem_erase.mpr ⟨fun h => by rw [h] at ha9; omega, haH⟩
    have he : a ∈ F.biUnion id := hCover.symm ▸ haP
    obtain ⟨C, hC, _⟩ := mem_biUnion.mp he
    exact card_pos.mpr ⟨C, hC⟩
  have hFlip := support_family_realizes_opposite_side hCover hSeparate hMP (by omega : 3 ≤ M.card)
    hS hCount hHalf hParity hOmit
  have hFCard : F.card = 3 := by
    by_contra h
    have hAtMostTwo : F.card ≤ 2 := by omega
    obtain ⟨X, hX, Y, hY, hDisj, hUnion⟩ :=
      support_family_complementary_of_at_most_two_components hCover hFPositive hAtMostTwo hS hSub hParity hFlip
    obtain ⟨_, J, v, hvH, hv9, hv7, hJ, hLocal, hJ11, hWidth, hvShape, hRet, hTotal⟩ := hX
    obtain ⟨_, K, w, hwH, _, _, hK, hKLocal, hK11, hKwidth, hwShape, hKRet, hKTotal⟩ := hY
    rw [hvShape, hwShape] at hDisj hUnion
    exact rank_twelve_no_eight_no_ten_one_lower_complementary_terminals_impossible ctx hH hAlpha
      hSp hB hvH hv9 hv7 hwH huH hu8 hOnly hJ hLocal hJ11 hWidth hRet hTotal
      hK hKLocal hK11 hKwidth hKRet hKTotal hDisj hUnion
  refine ⟨⟨hFCard, ?_⟩, hCount, S, hS, hParity, hFlip⟩
  intro C hC
  have hRest := sum_le_sum (s := F.erase C) (f := fun _ => (2 : ℕ)) (g := fun D => (D ∩ S).card)
    (fun D hD => (hSides D (mem_of_mem_erase hD)).1)
  rw [sum_const, smul_eq_mul, card_erase_of_mem hC, hFCard] at hRest
  have hSplit := sum_erase_add F (fun D => (D ∩ S).card) hC
  obtain ⟨hLo, hSize⟩ := hSides C hC
  omega

open Classical in
theorem rank_twelve_no_eight_no_ten_one_lower_three_components
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (huH : u ∈ H) (hu8 : bareDegree G u ≤ 8)
    (hOnly : ∀ v ∈ H, v ≠ u → bareDegree G v = 9) :
    let P := H.erase u
    let F := P.attach.image (bareComponent G P)
    F.card = 3 ∧ ∀ C ∈ F, C.card = 4 :=
  (rank_twelve_no_eight_no_ten_one_lower_support_family ctx hH hAlpha hSp hB
    haH ha9 ha7 huH hu8 hOnly).1

#print axioms rank_twelve_no_eight_no_ten_one_lower_three_components
end Erdos151.Order67
