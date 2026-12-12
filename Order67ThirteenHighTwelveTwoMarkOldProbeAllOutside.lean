import Order67ThirteenHighTwelveTwoMarkOldSelectsOutside
import Order67ThirteenHighTwelveTwoMarkOldTwoMarks
import Order67ThirteenHighTwelveTwoMarkSecondTen
import Order67ThirteenHighTwelveTwoMarkGradeCap

/-! Every old (9,7) high in a two-mark support has three private lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem two_mark_old_probe_selects_all_outside
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hm : (H.filter fun u => spokes G H u = 8).card = 2)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    (hTight : ∀ u ∈ H, spokes G H u ≠ 8 → bareDegree G u = 9 + (7 - spokes G H u) →
      spokes G H u = 6 ∨ spokes G H u = 7)
    {x : Fin 67} (e : LocalEndpoint.Endpoint G H (bareRow G x))
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6)
    (hxJ : x ∉ e.J) (hM : e.marks ⊆ e.J) (hWidth : e.width = 8)
    (hEx : e.lowExcess = 0) (hDef : e.deficit = 0)
    (hKeep : bareRow G x ∩ H ⊆ e.J)
    (hQ : ∀ y ∈ (e.J ∩ H) \ e.marks, bareDegree G y = 9 ∧ spokes G H y = 7)
    (hCols : ∀ y ∈ (H \ e.J).erase x, bareContacts G (e.J ∩ H) y = 2) :
    ∀ a ∈ bareRow G x ∩ H, ∃ f : LocalEndpoint.Endpoint G H (bareRow G a),
      a ∉ f.J ∧ x ∈ f.J ∧ f.J.card = 11 ∧ f.width = 6 ∧ f.markCount = 1 ∧
      f.deficit = 1 ∧ f.lowExcess = 0 ∧ f.raw = 79 ∧ (H \ e.J).erase x ⊆ f.J := by
  have hTypes : ∀ y ∈ (e.J ∩ H) \ e.marks,
      (bareDegree G y = 10 ∧ spokes G H y = 6) ∨ (bareDegree G y = 9 ∧ spokes G H y = 7) :=
    fun y hy => Or.inr (hQ y hy)
  obtain ⟨hTop,hTen⟩ := two_mark_global_ten_grade_cap ctx hH hAlpha hP hIso hm hGrade hTight
    e hxH hx10 hxJ hWidth hDef hKeep hCols hTypes
  have hSelected (z : Fin 67) (hz : z ∈ e.J ∩ H) : bareDegree G z ≤ 9 := by
    by_cases hzM : z ∈ e.marks
    · have hz8 := (mem_filter.mp hzM).2
      have hzH := (mem_inter.mp hz).2
      have hZero := hIso z hzH hz8
      obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) z
      rw [he] at hc
      omega
    · exact (hQ z (mem_sdiff.mpr ⟨hz,hzM⟩)).1.le
  have hOut := two_mark_outside_grade_ten_geometry ctx hH hAlpha hP hIso (by omega) hGrade hTight e hxH hxJ hWidth hKeep hCols
  obtain ⟨_,_,_,_,hOT,hOld,_,_⟩ :=
    two_mark_terminal_old_new_incidence hH hIso e hxH hx10 hx6 hxJ (by exact hm) hM hWidth hKeep hQ hCols
  intro a ha
  have haQ := hQ a (hOT ha)
  obtain ⟨y,hyY,hay,f,haF,hxF,hyF,hKeepF,hn,hw,hk1,hk2,hkt,hPriv⟩ :=
    two_mark_old_probe_eleven_with_grade_count ctx hH hAlpha hIso hm hGrade hTop hTen
      e hxH hx6 ha haQ.1 haQ.2 (hOld a ha)
  by_cases hk : f.markCount = 1
  · obtain ⟨hd,he,hr,hp⟩ := hPriv hk
    exact ⟨f,haF,hxF,hn,hw,hk,hd,he,hr,
      two_mark_old_one_mark_selects_all_outside ctx hH hAlpha hP hIso hm hGrade e f
        hxH hx10 hx6 hxJ hM hWidth hEx hKeep hQ hCols ha haQ.1 haQ.2 haF hxF hn hw hk⟩
  · have hk' : f.markCount = 2 := by omega
    have hCount : 2 ≤ ((f.J ∩ H).filter fun z => bareDegree G z = 10).card := by omega
    have hUniversal (z : Fin 67) (hzY : z ∈ (H \ e.J).erase x) (hz10 : bareDegree G z = 10) :
        ∀ t ∈ ((H \ e.J).erase x).erase z, Bare G z t := (hOut z hzY).2 hz10 |>.2
    have hy10 := two_mark_second_ten_is_retained_outside e f hxH hx10 hxF hyY hyF hSelected hCount hUniversal
    have hyAll := hUniversal y hyY hy10
    exact (two_mark_old_two_marks_impossible_if_outside_universal ctx hH hAlpha hP hIso hm hGrade
      e f hxH hx10 hx6 hxJ hM hWidth hEx hKeep hQ hCols ha haQ.1 haQ.2 haF hxF hyY hyF hyAll hn hw hk').elim

#print axioms two_mark_old_probe_selects_all_outside
end Erdos151.Order67.AfterIsolation
