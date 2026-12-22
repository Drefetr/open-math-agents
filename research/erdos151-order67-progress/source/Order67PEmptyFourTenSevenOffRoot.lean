import Order67PEmptyFourTenSevenTerminal
import Order67PEmptyFourNoTwelve
import Order67PEmptyRawGradeBudget

/-! A grade-ten seven-spoke terminal permits at most one excess away from its root. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_four_ten_seven_offroot
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) (hb : bareDegree G u = 10) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧
      U ⊆ J ∧ bareRow G u ∩ H ⊆ J ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 1 ∧
      (90 ≤ ∑ x ∈ J, bareDegree G x) ∧
      (∀ x, x ≠ u → bareContacts G J x ≤ 3 ∧
        (3 ≤ bareContacts G J x → 91 ≤ ∑ z ∈ J, bareDegree G z)) := by
  intro U
  obtain ⟨J,m,hJ,hChain,hn,ht,hUJ,hr,hB,hKeep,hd,hf⟩ :=
    noP_four_ten_seven_terminal_with_floor hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu7 hb
  let A := bareRow G u
  have hA10 : A.card = 10 := (bare_row_card u).trans hb
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  change J.card = A.card + m at hSize
  change (A \ J).card ≤ m at hLost
  have hRoot : 8 ≤ bareContacts G J u := by
    have hPart := card_sdiff_add_card_inter A J
    have hsub : A ∩ J ⊆ J.filter (Bare G u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
    have hh : (A ∩ J).card ≤ bareContacts G J u := card_le_card hsub
    omega
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hk : (J ∩ U).card = 4 := (congrArg card (inter_eq_right.mpr hUJ)).trans hCount
  have hGrade (x : Fin 67) (hx : x ∈ J ∩ H) : bareDegree G x ≤ 10 := by
    have hxH := (mem_inter.mp hx).2
    have h12 := noP_four_bare_grade_ne_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
    have h13 := noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hxH
    have hLe := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have h17 := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hxH
    have hDef := single_le_sum (s := J ∩ H) (f := fun y => 7 - spokes G H y)
      (fun _ _ => Nat.zero_le _) hx
    have h11 : bareDegree G x ≠ 11 := fun h =>
      noP_four_no_eleven_six hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH (by omega) h
    omega
  have hSoft := noP_double_raw_grade_budget_of_selected_caps hG hNo14 hH hLow hSpokes hAlpha hP
    (fun x hx => (hGrade x hx).trans (by decide)) (fun x hx _ => hGrade x hx)
  change 2 * (∑ z ∈ J, bareDegree G z) + 2 * (J ∩ U).card ≤ _ at hSoft
  have hB91 : (∑ z ∈ J, bareDegree G z) ≤ 91 := by omega
  refine ⟨J,hJ,hn,ht,hUJ,hKeep,hd,hB,?_⟩
  intro x hx
  by_cases hxJ : x ∈ J
  · have he : J.filter (Bare G x) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      hJ hxJ (mem_filter.mp hy).1 (mem_filter.mp hy).2.1.ne (mem_filter.mp hy).2.1
    change (J.filter (Bare G x)).card ≤ 3 ∧ (3 ≤ (J.filter (Bare G x)).card → _)
    simp [he]
  · have hh := effective_sum_add_two_excess_le_bare_sum hJ huJ hxJ hx.symm
    change effective G J + (bareContacts G J u - 2) + (bareContacts G J x - 2) ≤ _ at hh
    omega

#print axioms noP_four_ten_seven_offroot
end Erdos151.Order67.ThirteenHighThirteen
