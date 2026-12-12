import Order67ThirteenHighTwelveNoPSmallMarkCycle
import Order67ThirteenHighTwelveNoPAtMostFive

/-! A grade-nine cap forces the remaining marked highs to be ordinarily isolated. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_small_marks_isolated_rows_meet_highs_of_grade_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hCount : (H.filter (fun x => spokes G H x = 8)).card ≤ 5) :
    ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v ∧
      ∃ l ∈ (lows H).filter (Bare G u), G.Adj v l := by
  let U := H.filter (fun x => spokes G H x = 8)
  have hNoBare := rank_twelve_no_p_small_marks_no_bare_high_neighbour_of_grade_nine
    ctx hH hAlpha hP hGrade hCount
  have hMarkGrade (x : Fin 67) (hx : x ∈ U) : bareDegree G x = 8 := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
    have hNone : bareContacts G H x = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      exact hNoBare x hxH hx8 y hyH hxy
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    rw [he] at hc
    omega
  intro u hu hu8 v hv
  have hMeet : ∃ l ∈ (lows H).filter (Bare G u), G.Adj v l := by
    by_contra! hMiss
    obtain ⟨J,hJ,hLocal,hn,hw,_,hr,hLower⟩ := GradeNineCone.missed_row_terminal
      ctx hAlpha hGrade hu8 hv hMiss
    let k := (J ∩ U).card
    have hEach (x : Fin 67) (hx : x ∈ J ∩ H) : bareDegree G x + (if x ∈ U then 1 else 0) ≤ 9 := by
      by_cases hxU : x ∈ U
      · simp [hxU,hMarkGrade x hxU]
      · simpa [hxU] using hGrade x (mem_inter.mp hx).2
    have hSel : (J ∩ H).filter (fun x => x ∈ U) = J ∩ U := by
      ext x
      simp only [U,mem_inter,mem_filter]
      tauto
    have hSum := sum_le_sum hEach
    rw [sum_add_distrib,← sum_filter,hSel,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,hw] at hSum
    have hRaw := ctx.raw_partition_bound J
    have hPart := card_sdiff_add_card_inter J H
    have hUpper : (∑ x ∈ J, bareDegree G x) + k ≤ 88 := by
      change (∑ x ∈ J ∩ H, bareDegree G x) + k ≤ 7 * 9 at hSum
      omega
    obtain ⟨_,_,_,_,hInc⟩ := rank_twelve_no_p_small_mark_terminal_incidence
      ctx hH hAlpha hP hu hu8 hJ hLocal hn hw hr
    change 3 + _ + _ ≤ k at hInc
    omega
  obtain ⟨l,hl,hvl⟩ := hMeet
  exact ⟨fun huv => (mem_filter.mp hl).2.2 ⟨v,huv.symm,hvl⟩,⟨l,hl,hvl⟩⟩

open Classical in
theorem thirteen_high_rank_twelve_grade_ten_or_isolated_marked_rows
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    (∃ x ∈ H, 10 ≤ bareDegree G x) ∨
      (∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v ∧
        ∃ l ∈ (lows H).filter (Bare G u), G.Adj v l) := by
  intro H
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hSp (v : Fin 67) (_ : v ∈ H) : spokes G H v ≤ 8 :=
    bare_low_spokes_le_eight hG hNo14 hLow v
  have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSp⟩
  have hP : eightTenHighs G H = ∅ :=
    RankTwelveCrossing.thirteen_high_rank_twelve_eight_ten_empty hG hHigh hNo14 hAlpha
  have hCount : (H.filter (fun x => spokes G H x = 8)).card ≤ 5 :=
    thirteen_high_rank_twelve_eight_spoke_count_le_five hG hHigh hNo14 hAlpha
  by_cases hGrade : ∀ x ∈ H, bareDegree G x ≤ 9
  · exact Or.inr (rank_twelve_no_p_small_marks_isolated_rows_meet_highs_of_grade_nine
      ctx hH hAlpha hP hGrade hCount)
  · push_neg at hGrade
    exact Or.inl hGrade

#print axioms rank_twelve_no_p_small_marks_isolated_rows_meet_highs_of_grade_nine
#print axioms thirteen_high_rank_twelve_grade_ten_or_isolated_marked_rows
end Erdos151.Order67
