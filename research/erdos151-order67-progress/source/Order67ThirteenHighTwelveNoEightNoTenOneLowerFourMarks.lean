import Order67ThirteenHighTwelveOneLowerThreeRowsMarked
import Order67ThirteenHighTwelveNoEightNoTenOneLowerFourCycleContacts
import Order67ThirteenHighTwelveNoEightNoTenOneLowerComponentCount
import Order67ThirteenHighTwelveNoEightNoTenOneLowerFiveLows

/-! Four marked highs leave too many lows forced onto the same seven-spoke high. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ThirteenHighThirteen (bareContacts_union_disjoint)
open RankTwelveCrossing

open Classical in
theorem rank_twelve_no_eight_no_ten_one_lower_four_marks_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7) (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (huH : u ∈ H) (hu8 : bareDegree G u ≤ 8)
    (hOnly : ∀ x ∈ H, x ≠ u → bareDegree G x = 9) (hM : (H.filter (Bare G u)).card = 4) : False := by
  let P := H.erase u
  let M := H.filter (Bare G u)
  let F := P.attach.image (bareComponent G P)
  let Q := oneLowerAProbe G H P
  change M.card = 4 at hM
  have hP : P.card = 12 := by simp [P, card_erase_of_mem huH, hH]
  have hMP : M ⊆ P := fun v h => mem_erase.mpr ⟨(mem_filter.mp h).2.1.ne.symm, (mem_filter.mp h).1⟩
  have hMInd (x : Fin 67) (hx : x ∈ M) (y : Fin 67) (hy : y ∈ M) : ¬ Bare G x y :=
    fun h => h.2 ⟨u, (mem_filter.mp hx).2.1, (mem_filter.mp hy).2.1⟩
  have hTypes := rank_twelve_no_eight_no_ten_one_lower_types ctx hH hAlpha hSp hB haH ha9 ha7 huH hu8 hOnly
  have hM6 (v : Fin 67) (hv : v ∈ M) : spokes G H v = 6 := by
    obtain ⟨hvH, huv⟩ := mem_filter.mp hv
    rcases hTypes v hvH huv.1.ne.symm with h7 | h6
    · have := rank_twelve_no_eight_no_ten_a_high_neighbor_grade_nine ctx hH hAlpha hSp hB
        hvH (hOnly v hvH huv.1.ne.symm) h7 huH (flipBare huv)
      omega
    · exact h6.1
  have hDeg := rank_twelve_no_eight_no_ten_one_lower_regular ctx hH hAlpha hSp hB haH ha9 ha7 huH hu8 hOnly
  obtain ⟨⟨hF3, hF4⟩, hCount, S, hS, hParity, hFlip⟩ :=
    rank_twelve_no_eight_no_ten_one_lower_support_family ctx hH hAlpha hSp hB haH ha9 ha7 huH hu8 hOnly
  change F.card = 3 at hF3
  change ∀ C ∈ F, C.card = 4 at hF4
  change ∀ Y ∈ Q, (Y ∩ M).card ≤ 2 at hCount
  change S ∈ Q at hS
  change ∀ Y ∈ Q, ∀ C ∈ F, C ∩ Y = C ∩ S ∨ C ∩ Y = C \ S at hParity
  change ∀ C ∈ F, ∃ Y ∈ Q, C ∩ Y = C \ S at hFlip
  have hSub (Y : Finset (Fin 67)) (hY : Y ∈ Q) : Y ⊆ P := hY.1
  have hSupport (Y : Finset (Fin 67)) (hY : Y ∈ Q) : G.IsIndepSet Y ∧ Y.card = 6 := by
    obtain ⟨_, J, v, hvH, hv9, hv7, hJ, hLocal, hJ11, hWidth, rfl, hRet, hTotal⟩ := hY
    exact ⟨hJ.mono (coe_subset.mpr inter_subset_left), hWidth⟩
  have hNo (X : Finset (Fin 67)) (hX : X ∈ Q) (Y : Finset (Fin 67)) (hY : Y ∈ Q)
      (hd : Disjoint X Y) (he : X ∪ Y = P) : False := by
    obtain ⟨_, J, v, hvH, hv9, hv7, hJ, hJL, hJ11, hJ6, rfl, hJRet, hJTotal⟩ := hX
    obtain ⟨_, K, w, hwH, hw9, hw7, hK, hKL, hK11, hK6, rfl, hKRet, hKTotal⟩ := hY
    exact rank_twelve_no_eight_no_ten_one_lower_complementary_terminals_impossible ctx hH hAlpha hSp hB
      hvH hv9 hv7 hwH huH hu8 hOnly hJ hJL hJ11 hJ6 hJRet hJTotal hK hKL hK11 hK6 hKRet hKTotal hd he
  have hCP (C : Finset (Fin 67)) (hC : C ∈ F) : C ⊆ P := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hC
    exact filter_subset _ _
  have hClosed (C : Finset (Fin 67)) (hC : C ∈ F) : ∀ x ∈ C, ∀ y ∈ P, Bare G x y → y ∈ C := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hC
    exact fun _ hx _ hy h => bareComponent_closed hx hy h
  obtain ⟨hCover, hSep⟩ := bareComponents_partition (G := G) (P := P)
  change F.biUnion id = P at hCover
  change (F : Set (Finset (Fin 67))).PairwiseDisjoint id at hSep
  have hCap (C : Finset (Fin 67)) (hC : C ∈ F) : (C ∩ M).card ≤ 2 := by
    have h := regular_closed_bare_independent_cap hDeg (hCP C hC) (hClosed C hC) hMInd
    have h4 := hF4 C hC
    omega
  have hOne (C : Finset (Fin 67)) (hC : C ∈ F) : C ∩ M ⊆ C ∩ S ∨ C ∩ M ⊆ C \ S := by
    by_cases hx : ∃ x ∈ C ∩ M, x ∈ S
    · obtain ⟨x, hxCM, hxS⟩ := hx
      left
      intro y hy
      refine mem_inter.mpr ⟨(mem_inter.mp hy).1, ?_⟩
      by_contra hyS
      obtain ⟨hSInd, hS6⟩ := hSupport S hS
      have hr := regular_four_component_row hP hDeg (hSub S hS) hSInd hS6
        (hCP C hC) (hClosed C hC) (hF4 C hC) (mem_inter.mp hxCM).1
      rw [if_pos hxS] at hr
      have h : y ∈ P.filter (Bare G x) := hr.symm ▸ mem_sdiff.mpr ⟨(mem_inter.mp hy).1, hyS⟩
      exact hMInd x (mem_inter.mp hxCM).2 y (mem_inter.mp hy).2 (mem_filter.mp h).2
    · right
      exact fun y hy => mem_sdiff.mpr ⟨(mem_inter.mp hy).1, fun hyS => hx ⟨y, hy, hyS⟩⟩
  obtain ⟨C₀, C₁, C₂, h₀₁, h₀₂, h₁₂, hFE, T, hT, Y, hY, Z, hZ, hMU,
    hy₀, hy₁, hy₂, hz₀, hz₁, hz₂⟩ :=
    four_marks_support_rows hCover hSep hF3 hMP hM.ge hS hCount hSub hCap hOne hParity hFlip hNo
  have h₀ : C₀ ∈ F := by simp [hFE]
  have h₁ : C₁ ∈ F := by simp [hFE]
  have h₂ : C₂ ∈ F := by simp [hFE]
  have hd₀₁ := hSep h₀ h₁ h₀₁
  have hd₀₂ := hSep h₀ h₂ h₀₂
  have hd₁₂ := hSep h₁ h₂ h₁₂
  have hUnion : C₀ ∪ C₁ ∪ C₂ = P := by
    rw [← hCover, hFE]
    ext v
    simp only [mem_union, mem_biUnion, mem_insert, mem_singleton, id_eq]
    constructor
    · intro hv
      rcases hv with (hv | hv) | hv
      · exact ⟨C₀, Or.inl rfl, hv⟩
      · exact ⟨C₁, Or.inr (Or.inl rfl), hv⟩
      · exact ⟨C₂, Or.inr (Or.inr rfl), hv⟩
    · rintro ⟨C, hC, hv⟩
      rcases hC with e | e | e
      · exact Or.inl (Or.inl (e ▸ hv))
      · exact Or.inl (Or.inr (e ▸ hv))
      · exact Or.inr (e ▸ hv)
  have hCols (X : Finset (Fin 67)) (hX : X ∈ Q) (l : Fin 67) (hl : l ∈ lows H) : bareContacts G X l ≤ 2 := by
    obtain ⟨_, J, v, hvH, hv9, hv7, hJ, hJL, hJ11, hJ6, rfl, hRet, hTotal⟩ := hX
    have hlH : l ∉ H := (mem_sdiff.mp hl).2
    have he := card_le_card (filter_subset_filter (Bare G l) (inter_subset_left : J ∩ H ⊆ J))
    change bareContacts G (J ∩ H) l ≤ bareContacts G J l at he
    apply he.trans
    by_cases hlJ : l ∈ J
    · have halt : J.filter (Bare G l) = ∅ := filter_eq_empty_iff.mpr fun x hx hlx => hJ hlJ hx hlx.1.ne hlx.1
      change (J.filter (Bare G l)).card ≤ 2
      simp [halt]
    · exact rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess ctx hH hAlpha hvH
        hJ hJL hJ11 hJ6 hRet hTotal (fun x hx => hB x (mem_inter.mp hx).2) hlJ (fun e => hlH (e ▸ hvH))
  obtain ⟨hTInd, hT6⟩ := hSupport T hT
  have hSide (C : Finset (Fin 67)) (hC : C ∈ F) (l : Fin 67) :=
    four_component_low_contact_sides hP hDeg (hSub T hT) hTInd hT6 (hCP C hC) (hClosed C hC) (hF4 C hC) l
  let U := (C₀ ∩ T) ∪ (C₁ \ T) ∪ (C₂ \ T)
  have hUP : U ⊆ P := union_subset (union_subset (inter_subset_left.trans (hCP C₀ h₀))
    (sdiff_subset.trans (hCP C₁ h₁))) (sdiff_subset.trans (hCP C₂ h₂))
  have hU₁ : Disjoint (C₀ ∩ T) (C₁ \ T) := hd₀₁.mono inter_subset_left sdiff_subset
  have hU₂ : Disjoint ((C₀ ∩ T) ∪ (C₁ \ T)) (C₂ \ T) :=
    (disjoint_union_left.mpr ⟨hd₀₂, hd₁₂⟩).mono (union_subset_union inter_subset_left sdiff_subset) sdiff_subset
  have hCards (C : Finset (Fin 67)) (hC : C ∈ F) : (C ∩ T).card = 2 ∧ (C \ T).card = 2 := by
    have he := regular_closed_support_balance hP hDeg (hSub T hT) hTInd hT6 (hCP C hC) (hClosed C hC)
    have hp := card_sdiff_add_card_inter C T
    have hc := hF4 C hC
    omega
  have hU6 : U.card = 6 := by
    change ((C₀ ∩ T) ∪ (C₁ \ T) ∪ (C₂ \ T)).card = 6
    rw [card_union_of_disjoint hU₂, card_union_of_disjoint hU₁, (hCards C₀ h₀).1,
      (hCards C₁ h₁).2, (hCards C₂ h₂).2]
  obtain ⟨R, hR, hR8, hR5⟩ := rank_twelve_no_eight_no_ten_one_lower_five_contact_lows ctx hH hAlpha
    hSp hB haH ha9 ha7 huH hu8 hOnly hM
  have hU5 (l : Fin 67) (hl : l ∈ R) : bareContacts G U l = 5 := by
    have hp := bareContacts_on_three_component_parts (G := G) (l := l) hUnion Subset.rfl hd₀₁ hd₀₂ hd₁₂
    rw [inter_eq_left.mpr (hCP C₀ h₀), inter_eq_left.mpr (hCP C₁ h₁), inter_eq_left.mpr (hCP C₂ h₂)] at hp
    have ht := bareContacts_on_three_component_parts (G := G) (l := l) hUnion (hSub T hT) hd₀₁ hd₀₂ hd₁₂
    have hy := bareContacts_on_three_component_parts (G := G) (l := l) hUnion (hSub Y hY) hd₀₁ hd₀₂ hd₁₂
    have hz := bareContacts_on_three_component_parts (G := G) (l := l) hUnion (hSub Z hZ) hd₀₁ hd₀₂ hd₁₂
    rw [hy₀, hy₁, hy₂] at hy
    rw [hz₀, hz₁, hz₂] at hz
    have hSplit (C : Finset (Fin 67)) : bareContacts G C l = bareContacts G (C ∩ T) l + bareContacts G (C \ T) l := by
      have hd : Disjoint (C ∩ T) (C \ T) := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
      have he : (C ∩ T) ∪ (C \ T) = C := by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      have h := bareContacts_union_disjoint (G := G) hd l
      rwa [he] at h
    rw [hSplit C₀, hSplit C₁, hSplit C₂] at hp
    have h5 := hR5 l hl
    change bareContacts G P l = 5 at h5
    have hTCols := hCols T hT l (hR hl)
    have hYCols := hCols Y hY l (hR hl)
    have hZCols := hCols Z hZ l (hR hl)
    obtain ⟨hi0, hc0⟩ := hSide C₀ h₀ l
    obtain ⟨hi1, hc1⟩ := hSide C₁ h₁ l
    obtain ⟨hi2, hc2⟩ := hSide C₂ h₂ l
    have hBad := five_contacts_on_three_high_sides
      (b := bareContacts G (C₁ \ T) l) (y := bareContacts G (C₁ ∩ T) l)
      (c := bareContacts G (C₂ \ T) l) (z := bareContacts G (C₂ ∩ T) l)
      hc0 (by omega) (by omega) hi0 (hi1.elim Or.inr Or.inl) (hi2.elim Or.inr Or.inl)
      (by omega) (by omega) (by omega) (by omega)
    change bareContacts G ((C₀ ∩ T) ∪ (C₁ \ T) ∪ (C₂ \ T)) l = 5
    rw [bareContacts_union_disjoint hU₂, bareContacts_union_disjoint hU₁]
    omega
  let A := U \ M
  have hA2 : A.card = 2 := by
    change (U \ M).card = 2
    rw [card_sdiff_of_subset hMU, hU6, hM]
  have hSplit (l : Fin 67) : bareContacts G U l = bareContacts G A l + bareContacts G M l := by
    have hd : Disjoint (U \ M) M := disjoint_left.mpr fun x hx hm => (mem_sdiff.mp hx).2 hm
    have he := bareContacts_union_disjoint (G := G) hd l
    rwa [sdiff_union_of_subset hMU] at he
  have hR3 (l : Fin 67) (hl : l ∈ R) : 3 ≤ bareContacts G M l := by
    have h := hU5 l hl
    have he := hSplit l
    have hc : bareContacts G A l ≤ 2 := (card_filter_le _ _).trans hA2.le
    omega
  have hSumM : (∑ l ∈ R, bareContacts G M l) ≤ 24 := by
    rw [sum_bareContacts_comm R M]
    have hUp := sum_le_sum (s := M) (f := bareContacts G R) (g := fun _ => (6 : ℕ)) (fun v hv => by
      have hc := card_le_card (filter_subset_filter (Bare G v) hR)
      change bareContacts G R v ≤ spokes G H v at hc
      exact hc.trans (hM6 v hv).le)
    rw [sum_const, smul_eq_mul, hM] at hUp
    exact hUp
  have hR3' (l : Fin 67) (hl : l ∈ R) : bareContacts G M l = 3 := by
    have hRem := sum_le_sum (s := R.erase l) (f := fun _ => (3 : ℕ)) (g := bareContacts G M)
      (fun x hx => hR3 x (mem_of_mem_erase hx))
    rw [sum_const, smul_eq_mul, card_erase_of_mem hl, hR8] at hRem
    have he := sum_erase_add R (bareContacts G M) hl
    have hl3 := hR3 l hl
    omega
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < A.card from hA2.symm ▸ (by decide : 0 < 2))
  have hvH := mem_of_mem_erase (hUP (mem_sdiff.mp hv).1)
  have hHit : R ⊆ (lows H).filter (Bare G v) := by
    intro l hl
    have h := hU5 l hl
    rw [hSplit l, hR3' l hl] at h
    have he : A.filter (Bare G l) = A := eq_of_subset_of_card_le (filter_subset _ _) (by
      change A.card ≤ bareContacts G A l
      omega)
    exact mem_filter.mpr ⟨hR hl, flipBare (mem_filter.mp (he.symm ▸ hv)).2⟩
  have hSize := card_le_card hHit
  change R.card ≤ spokes G H v at hSize
  have hv7 := hSp v hvH
  omega

#print axioms rank_twelve_no_eight_no_ten_one_lower_four_marks_impossible
end Erdos151.Order67
