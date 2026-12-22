import Order67FourMarkedRanksFoundation
import Order67FiveMarkedRanksBudget
import Order67FourMarkedRanksExceptionNoTen
import Order67FourMarkedRanksNineSevenClosed
import Order67PEmptyFourMaximum


/-! At most one high at a near-spoke terminal can have a nonbare low edge. -/

namespace Erdos151.Order67.FourMarkedRanks

open ThirteenHighThirteen FiveMarkedRanks
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

set_option maxHeartbeats 1000000 in
open Classical in
theorem four_isolated_near_at_most_one_impure
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (huJ : u ∉ J)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hn : 9 ≤ J.card)
    (ht : (J ∩ H).card + 16 ≤ 2 * J.card)
    (hr : 16 ≤ J.card + bareContacts G (J \ H) u)
    {x y : Fin 67} (hx : x ∈ J ∩ H) (hy : y ∈ J ∩ H) (hxy : x ≠ y)
    (hBadX : ∃ z ∉ H, G.Adj x z ∧ ¬ Bare G x z)
    (hBadY : ∃ z ∉ H, G.Adj y z ∧ ¬ Bare G y z) :
    False := by
  obtain ⟨h12,_,p,hp,q,hq,hpq,hp7,hq8,hOther⟩ :=
    four_isolated_near_two_impure_profile hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
      hu hu8 huJ hJ hLocal hn ht hr hx hy hxy hBadX hBadY
  obtain ⟨_,hRows,hp0⟩ :=
    four_isolated_exception_cut hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
      hu hu8 huJ hJ hLocal hn ht hr h12 hp hq hpq hp7 hq8 hOther
  obtain ⟨hGrade,hNbr⟩ :=
    four_isolated_exception_grade_cap hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
      hu hu8 huJ hJ hLocal hn ht hr h12 hp hq hpq hp7 hq8 hOther
  let U := H.filter fun a => spokes G H a = 8
  let X := H \ U
  let Y := X \ J
  have hh : (Y.filter (Bare G q)).card = 2 := hRows q hq hpq.symm
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Y.filter (Bare G q)).card by omega)
  obtain ⟨hzY,hqz⟩ := mem_filter.mp hz
  obtain ⟨a,haT,ha9,ha7,haz⟩ := hNbr z hzY
  have hpH := (mem_sdiff.mp (mem_inter.mp hp).2).1
  have hqH := (mem_sdiff.mp (mem_inter.mp hq).2).1
  have haH := (mem_sdiff.mp (mem_inter.mp haT).2).1
  have hzH := (mem_sdiff.mp (mem_sdiff.mp hzY).1).1
  obtain ⟨hz9,hz7⟩ :=
    four_isolated_nine_seven_closed hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hGrade
      hpH hp7.1 hp0 haH ha9 ha7 z hzH haz
  have hzq : Bare G z q := ⟨hqz.1.symm,fun ⟨w,hwz,hwq⟩ => hqz.2 ⟨w,hwq,hwz⟩⟩
  have he := (four_isolated_nine_seven_closed hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hGrade
      hpH hp7.1 hp0 hzH hz9 hz7 q hqH hzq).1
  have h8 := hq8.1
  omega

#print axioms four_isolated_near_at_most_one_impure
end Erdos151.Order67.FourMarkedRanks