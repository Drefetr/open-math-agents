import Order67FourMarkedRanksFoundation
import Order67FiveMarkedRanksBudget
import Order67FourMarkedRanksNearAtMostOne
import Order67PEmptyIsolatedNearOneImpureHolder

/-! Ordinarily isolated four-hub configurations contradict the private-holder count. -/

namespace Erdos151.Order67.FourMarkedRanks

open ThirteenHighThirteen FiveMarkedRanks
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem four_no_mixed_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v)
    : False := by
  let U := H.filter fun y => spokes G H y = 8
  have hU4 : U.card = 4 := hCount
  have hIso := four_no_mixed_isolation hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed
  have hGrade (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 10 := by
    have h11 := four_no_mixed_no_eleven hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed hx
    have h12 := four_bare_grade_ne_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hx
    have h13 := bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hx
    have hh := (bare_degree_le_independence_number G x).trans (show G.indepNum ≤ 13 by rcases hAlpha with h | h <;> omega)
    omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  have hNoNine {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
      (hI2 : (I ∩ H).card = 2) (hR : 7 ≤ bareContacts G (I \ H) u) : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hf : 52 ≤ effective G I := effective_floor_at_local_nine hG hNo14 hI hLocal hI9
    have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
    have hc := effective_add_center_excess_le_raw (H := H) hI huI
    change effective G I + (bareContacts G (I \ H) u - 2) ≤ _ at hc
    have hS := sum_le_sum (s := I ∩ H) fun x hx => hGrade x (mem_inter.mp hx).2
    have hL := sum_le_sum (s := I \ H) fun x hx => hLow x (mem_sdiff.mp hx).2
    rw [sum_const,smul_eq_mul] at hS hL
    have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
    rw [sdiff_inter_self_left] at hSplit
    have hPart := card_sdiff_add_card_inter I H
    omega
  apply ThirteenHighThirteen.noP_near_one_impure_holder_impossible hG hNo14 hNoNine hH huH hu8
  intro I hI hn ht hr
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  let A := (I \ H).filter (Bare G u)
  have hAsub : A ⊆ I := (filter_subset _ _).trans sdiff_subset
  have hKeep : 16 ≤ J.card + bareContacts G (J \ H) u := by
    have hALost := (card_le_card (sdiff_subset_sdiff_left J hAsub)).trans hLost
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxIL,hux⟩ := mem_filter.mp hxA
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxIL).2⟩,hux⟩
    have hLe : (A ∩ J).card ≤ bareContacts G (J \ H) u := card_le_card hSub
    have hAcard : A.card = bareContacts G (I \ H) u := rfl
    omega
  have hTop := hJ.card_le_indepNum.trans (show G.indepNum ≤ 13 by rcases hAlpha with h | h <;> omega)
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hNearWidth : (J ∩ H).card + 16 ≤ 2 * J.card := by omega
  have hJ9 : 9 ≤ J.card := by omega
  have hJWidth := (four_isolated_near_terminal hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hIso huH hu8 huJ hJ hLocal hJ9 hNearWidth hKeep).1
  have hStay : I ∩ H ⊆ J := by
    apply sdiff_eq_empty_iff_subset.mp
    apply card_eq_zero.mp
    omega
  refine ⟨by omega,?_⟩
  intro x hx y hy hxy
  by_contra! hBad
  exact four_isolated_near_at_most_one_impure hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
    huH hu8 huJ hJ hLocal hJ9 hNearWidth hKeep
    (mem_inter.mpr ⟨hStay hx,(mem_inter.mp hx).2⟩)
    (mem_inter.mpr ⟨hStay hy,(mem_inter.mp hy).2⟩) hxy hBad.1 hBad.2

#print axioms four_no_mixed_impossible
end Erdos151.Order67.FourMarkedRanks
