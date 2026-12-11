import Order67ThirteenHighTenMAtMostTwoNoSelectedProfile
import Order67ThirteenHighTenMAtMostTwoNoSelectedRows
import Order67DominatingEightPrivate

/-! An omitted degree-eight seven-spoke mark forces a second ordinary local
terminal from its own bare row. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_seven_spoke_grade_eight_second_terminal
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    {z : Fin 67} (hzH : z ∈ H) (hz7 : spokes G H z = 7)
    (hz8 : bareDegree G z = 8) :
    ∃ J : Finset (Fin 67), ∃ m : ℕ,
      G.IsIndepSet J ∧ OrdinaryLocal G J ∧ EnlargementChain (bareRow G z) J m ∧
      (m = 1 ∨ m = 2) ∧
      8 - m ≤ bareContacts G J z ∧
      7 - m ≤ bareContacts G (J \ H) z ∧
      (J ∩ H).card ≤ 1 + 2 * m := by
  let A := bareRow G z
  let C := (lows H).filter (Bare G z)
  have hA8 : A.card = 8 := (TwelveHighUpper.bare_row_card z).trans hz8
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent z
  have hzA : z ∉ A := by
    intro hzA
    exact (mem_filter.mp hzA).2.1.ne rfl
  have hCenter : ∀ x ∈ A, G.Adj z x := by
    intro x hx
    exact (mem_filter.mp hx).2.1
  have hNoSafe : ¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ Safe G S := by
    rintro ⟨S,hS,hSafe⟩
    have h := hNo14 S hSafe
    omega
  have hNotLocal := common_neighbor_eight_not_ordinary_local hG hA8 hA hzA hCenter
    (by
      intro x hx
      exact degree_le_thirteen_of_no_safe_fourteen hG hNoSafe x)
  obtain ⟨J,m,hJ,hLoc,hChain⟩ := exists_ordinary_local_after_enlargements hA
  have hm0 : m ≠ 0 := by
    intro he
    subst m
    cases hChain
    exact hNotLocal hLoc
  have ⟨hJSize,hALost,_⟩ := enlargement_chain_bounds hChain
  have hJMax : J.card ≤ 10 := hJ.card_le_indepNum.trans_eq hAlpha
  have hmLe : m ≤ 2 := by rw [hJSize,hA8] at hJMax; omega
  have hCcard : C.card = 7 := by simpa [C, bareContacts] using hz7
  have hCsub : C ⊆ A := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  have hCLost : (C \ J).card ≤ m := by
    exact (card_le_card (sdiff_subset_sdiff_left J hCsub)).trans hALost
  have hCRetain : 7 - m ≤ bareContacts G (J \ H) z := by
    have hPart := card_sdiff_add_card_inter C J
    have hKeepSub : C ∩ J ⊆ (J \ H).filter (Bare G z) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxLow,hxBare⟩ := mem_filter.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxLow).2⟩,hxBare⟩
    have hKeep := card_le_card hKeepSub
    change (C ∩ J).card ≤ bareContacts G (J \ H) z at hKeep
    omega
  have hARetain : 8 - m ≤ bareContacts G J z := by
    have hPart := card_sdiff_add_card_inter A J
    have hKeepSub : A ∩ J ⊆ J.filter (Bare G z) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
    have hKeep := card_le_card hKeepSub
    change (A ∩ J).card ≤ bareContacts G J z at hKeep
    omega
  have hAHigh : (A ∩ H).card = 1 := by
    have hCut := bare_grade_spoke_split (G := G) (H := H) z
    have hEq : (A ∩ H).card = bareContacts G H z := by
      have hSet : A ∩ H = H.filter (Bare G z) := by
        ext x
        simp [A,bareRow, and_comm]
      rw [hSet]
      rfl
    rw [hz8,hz7,← hEq] at hCut
    omega
  have hWidth0 := enlargement_chain_high_count (H := H) hChain
  have hWidth : (J ∩ H).card ≤ 1 + 2 * m := by rw [hAHigh] at hWidth0; omega
  have hmRange : m = 1 ∨ m = 2 := by omega
  exact ⟨J,m,hJ,hLoc,hChain,hmRange,hARetain,hCRetain,hWidth⟩

open Classical in
theorem thirteen_ten_mle2_no_selected_two_mark_second_terminal_or_bare_seven_marks
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hNoSel : ∀ x ∈ K ∩ H, spokes G H x ≠ 7)
    (hm : (H.filter (fun x => spokes G H x = 7)).card = 2) :
    (∀ z ∈ H.filter (fun x => spokes G H x = 7), bareDegree G z = 7) ∨
    ∃ z ∈ H.filter (fun x => spokes G H x = 7),
      ∃ J : Finset (Fin 67), ∃ m : ℕ,
        G.IsIndepSet J ∧ OrdinaryLocal G J ∧
        EnlargementChain (bareRow G z) J m ∧
        ((m = 1 ∨ m = 2) ∧ 8 - m ≤ bareContacts G J z ∧
          7 - m ≤ bareContacts G (J \ H) z ∧ (J ∩ H).card ≤ 1 + 2 * m ∧
          bareContacts G (K ∩ H) z ≤ 1) := by
  let M := H.filter (fun x => spokes G H x = 7)
  obtain ⟨w,hw,hwb,hOther,hSpokeFiveSix,hWContact,hOtherContact,hMarkContacts,
      hTotalLo,hTotalHi,hResidual⟩ :=
    thirteen_ten_mle2_no_selected_two_mark_row_totals
      hG hNo14 hAlpha hLow hB hH hSpokes hK hK10 hv hv6 hWidth hKeep hSum hNoSel hm
  by_cases hAll : ∀ z ∈ M, bareDegree G z = 7
  · exact Or.inl (by simpa [M] using hAll)
  · push Not at hAll
    obtain ⟨z,hzM,hzNe7⟩ := hAll
    have hzH := (mem_filter.mp hzM).1
    have hz7 := (mem_filter.mp hzM).2
    have hzLe8 := thirteen_ten_seven_spoke_grade_le_eight
      hG hNo14 hAlpha hLow hB hzH hz7
    have hzGe7 : 7 ≤ bareDegree G z := by
      have hsplit := bare_grade_spoke_split (G := G) (H := H) z
      omega
    have hz8 : bareDegree G z = 8 := by omega
    obtain ⟨J,m,hJ,hLoc,hChain,hmCase,hARet,hCRet,hWidth⟩ :=
      thirteen_ten_seven_spoke_grade_eight_second_terminal
        hG hNo14 hAlpha hLow hzH hz7 hz8
    exact Or.inr ⟨z,by simpa [M] using hzM,J,m,hJ,hLoc,hChain,
      hmCase,hARet,hCRet,hWidth,hMarkContacts z hzM⟩

#print axioms thirteen_ten_seven_spoke_grade_eight_second_terminal
#print axioms thirteen_ten_mle2_no_selected_two_mark_second_terminal_or_bare_seven_marks

end

end Erdos151.Order67.ElevenHighThirteen
