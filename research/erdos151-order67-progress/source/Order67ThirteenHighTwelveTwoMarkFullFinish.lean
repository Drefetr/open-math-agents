import Order67ThirteenHighTwelveTwoMarkOutsideFourPrivate
import Order67ThirteenHighTwelveTwoMarkOldProbeAllOutside
import Order67ThirteenHighTwelveTwoMarkOldPrivate
import Order67ThirteenHighTwelveTwoMarkPoolFinish
import Order67ThirteenHighTwelveTenSixRootPrivate

namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

/-- The actual two-mark, isolated-mark profile excludes a (10,6) high. -/
theorem two_marks_no_ten_six
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hm : (H.filter fun u => spokes G H u = 8).card = 2)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    (hTight : ∀ u ∈ H, spokes G H u ≠ 8 → bareDegree G u = 9 + (7 - spokes G H u) →
      spokes G H u = 6 ∨ spokes G H u = 7)
    {x : Fin 67} (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6) : False := by
  obtain ⟨e,hxE,hM,hKeep,hEx,hRet,hCols,hOnly,hQ,hOldQ,hn,hw,hr,hd,hTop,hTen,hY4⟩ :=
    two_mark_ten_six_terminal_with_global_cap ctx hH hAlpha hP hIso hm hGrade hTight hxH hx10 hx6
  let O := bareRow G x ∩ H
  let Y := (H \ e.J).erase x
  let P := insert x Y
  obtain ⟨hO4,_,_,_,_,_,_,_⟩ :=
    two_mark_terminal_old_new_incidence hH hIso e hxH hx10 hx6 hxE hm hM hw hKeep hQ hCols
  change O.card = 4 at hO4
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < O.card)
  obtain ⟨f,haF,hxF,hfn,hfw,hfk,hfd,hfe,hfr,hFY⟩ :=
    two_mark_old_probe_selects_all_outside ctx hH hAlpha hP hIso hm hGrade hTight
      e hxH hx10 hx6 hxE hM hw hEx hd hKeep hQ hCols a ha
  have hYQ := two_mark_selected_outside_all_nine_seven ctx hH hAlpha hP hm hIso hGrade
    e f hxH hx6 hxF hM hFY hfn hfw hfk hfr hfd
  have hYPriv := two_mark_outside_four_private_lows ctx hH hAlpha hP hIso hm hGrade hTop hTen
    e f hxH hx10 hx6 hxE hM hw hKeep hQ hCols hYQ hxF hFY hfe
  have hOPriv := two_mark_every_old_high_three_private_lows ctx hH hAlpha hP hIso hm hGrade hTight
    e hxH hx10 hx6 hxE hM hw hEx hd hKeep hQ hCols
  have hxPriv := ten_six_root_four_private_lows e hxH hn hw hRet hOnly
  have hP5 : P.card = 5 := by
    change (insert x Y).card = 5
    rw [card_insert_of_notMem (by simp [Y])]
    change Y.card = 4 at hY4
    omega
  have hQsub : O ⊆ e.J ∩ H := fun z hz => mem_inter.mpr ⟨hKeep hz,(mem_inter.mp hz).2⟩
  have hPdis : Disjoint P (e.J ∩ H) := by
    apply Finset.disjoint_left.mpr
    intro z hz hzs
    rcases mem_insert.mp hz with rfl | hzY
    · exact hxE (mem_inter.mp hzs).1
    · exact (mem_sdiff.mp (mem_erase.mp hzY).2).2 (mem_inter.mp hzs).1
  have hPQ : Disjoint P O := Finset.disjoint_left.mpr fun z hzP hzO =>
    (Finset.disjoint_left.mp hPdis) hzP (hQsub hzO)
  have hPrivP : ∀ z ∈ P, 4 ≤ (privateHighLows G H z).card := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hzY
    · exact hxPriv
    · exact hYPriv z hzY
  have hk : e.markCount = 2 := by
    change (e.J ∩ e.marks).card = 2
    rw [inter_eq_right.mpr hM]
    exact hm
  have hSpokes := two_mark_support_spoke_demand e hw hk (fun z hz => (hQ z hz).2)
  exact two_mark_five_four_private_impossible e hH hEx hPdis hQsub hPQ hP5 hO4 hPrivP hOPriv (by omega)

#print axioms two_marks_no_ten_six
end Erdos151.Order67.AfterIsolation
