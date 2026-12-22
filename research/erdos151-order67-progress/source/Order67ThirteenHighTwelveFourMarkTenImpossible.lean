import Order67ThirteenHighTwelveFourMarkResidualProbe
import Order67ThirteenHighTwelveFourMarkThreeContacts
import Order67ThirteenHighTwelveFourMarkNearRow

/-! Exclude the order-ten endpoint reached from a narrow independent nine at four marks. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem four_marks_ten_tight_profile_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (h : Conclusion G H)
    (hGrade : ∀ z ∈ H, bareDegree G z ≤ 9 + (7 - spokes G H z))
    (e : Endpoint G H I) {u : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (huJ : u ∉ e.J) (hm : e.marks.card = 4) (hn : e.J.card = 10)
    (hw : e.width = 4) (hk : e.markCount = 1) (hr : e.retainedLow u = 6)
    (hd : e.deficit ≤ 4) (hRaw : e.raw = 67) : False := by
  have hM : 4 ≤ (H.filter (fun z => spokes G H z = 8)).card := hm.ge
  have hTop (z : Fin 67) (hz : z ∈ H) := (four_marks_grade_ten_pure ctx hH hAlpha h hM hz).1
  have hNo6 (z : Fin 67) (hz : z ∈ H) (hb : bareDegree G z = 10) : spokes G H z ≠ 6 := by
    have hh := (h.2 z hz).2 hb.ge
    omega
  let B := (e.J ∩ H).filter (fun z => bareDegree G z = 10)
  obtain ⟨hc,hd4,hSp⟩ := four_marks_ten_profile_two_grade_tens ctx h hGrade hTop hNo6 e hn hw hk hRaw hd
  have hBc : B.card = 2 := hc
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨y,hy,hyx⟩ := exists_mem_ne (show 1 < B.card by omega) x
  obtain ⟨p,hp,hp9,hp7,f,_,hw8,hk4,hpO,hNoTen,hCols⟩ :=
    four_marks_ten_residual_tight_probe ctx hH hAlpha h hGrade e huH hu8 huJ hm hn hw hk hr hd4 hRaw
  have hx10 := (mem_filter.mp hx).2
  have hy10 := (mem_filter.mp hy).2
  have hxp : x ≠ p := by rintro rfl; omega
  have hyp : y ≠ p := by rintro rfl; omega
  have hxO := hNoTen x (mem_inter.mp (mem_filter.mp hx).1).2 hx10
  have hyO := hNoTen y (mem_inter.mp (mem_filter.mp hy).1).2 hy10
  have hThree := four_marks_ten_p_root_terminal_other_high_three_contacts ctx hH h e huH hu8 huJ hm hn
    hw hk hr hd4 hRaw x y p (mem_filter.mp hx).1 (mem_filter.mp hy).1 hp hx10 (hSp x hx) (hSp y hy)
    hp7 hyx.symm hxp hyp f hw8 hk4 hxO hyO hpO
  have hTwo := hCols x hxO hxp
  omega

theorem four_marks_near_width_two_reaches_eleven
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (h : Conclusion G H)
    (hGrade : ∀ z ∈ H, bareDegree G z ≤ 9 + (7 - spokes G H z))
    (hm : (H.filter (fun y => spokes G H y = 8)).card = 4) {u : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hWidth : (I ∩ H).card ≤ 2) (hSeven : 7 ≤ bareContacts G (I \ H) u) :
    ∃ e : Endpoint G H I, 11 ≤ e.J.card ∧ e.J.card ≤ 12 ∧ 16 ≤ e.J.card + e.retainedLow u ∧
      e.width ≤ 2 + 2 * e.steps := by
  have hTop (z : Fin 67) (hz : z ∈ H) := (four_marks_grade_ten_pure ctx hH hAlpha h hm.ge hz).1
  obtain ⟨e,hN,hm4,hRet,hW,hTen⟩ := four_marks_near_width_two_terminal_profile ctx hH hAlpha h hTop
    hm huH hu8 hI hI9 hWidth hSeven
  have hMax := e.independent.card_le_indepNum.trans_eq hAlpha
  refine ⟨e,?_,hMax,hRet,hW⟩
  by_contra! hSmall
  have h10 : e.J.card = 10 := by omega
  obtain ⟨hk,hw,hr,_,hRaw,_,hd,_⟩ := hTen h10
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts e.independent (show 0 < e.retainedLow u by omega)
  exact four_marks_ten_tight_profile_impossible ctx hH hAlpha h hGrade e huH hu8 huJ hm4 h10 hw hk hr hd hRaw

theorem four_marks_original_near_width_two_reaches_eleven (hG : G.CliqueFree 4) (hCount : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun y => 6 ≤ bareDegree G y)
    (H.filter (fun y => spokes G H y = 8)).card = 4 → ∀ u ∈ H, spokes G H u = 8 →
      ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 → (I ∩ H).card ≤ 2 → 7 ≤ bareContacts G (I \ H) u →
        ∃ e : Endpoint G H I, 11 ≤ e.J.card ∧ e.J.card ≤ 12 ∧ 16 ≤ e.J.card + e.retainedLow u ∧
          e.width ≤ 2 + 2 * e.steps := by
  intro H hm u hu h8 I hI h9 hw h7
  have hH : H.card = 13 := hCount
  have hLow (y : Fin 67) (hy : y ∉ H) : bareDegree G y ≤ 5 := by
    by_contra! hb
    exact hy (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have hSp (y : Fin 67) (_ : y ∈ H) : spokes G H y ≤ 8 := bare_low_spokes_le_eight hG hNo14 hLow y
  have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSp⟩
  have h := original_graph_after_isolation hG hCount hNo14 hAlpha ((by decide : 1 ≤ 4).trans hm.ge)
  exact four_marks_near_width_two_reaches_eleven ctx hH hAlpha h
    (SevenSpokes.original_graph_pointwise_grade_spoke_cap hG hCount hNo14 hAlpha) hm hu h8 hI h9 hw h7

#print axioms four_marks_ten_tight_profile_impossible
#print axioms four_marks_near_width_two_reaches_eleven
#print axioms four_marks_original_near_width_two_reaches_eleven
end Erdos151.Order67.AfterIsolation
