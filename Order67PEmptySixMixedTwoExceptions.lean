import Order67PEmptySixMixedFive
import Order67PEmptySixMixedFiveGeometry

/-! Exact mixed terminals when two hubs have bare degree eight. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_bare_mixed_two_exception_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (U.filter (fun y => bareDegree G y = 8)).card = 2 →
    ∃ (J : Finset (Fin 67)) (q : Fin 67), G.IsIndepSet J ∧
      J ∩ X = {v,q} ∧ v ≠ q ∧ U \ J = {u} ∧ G.IsIndepSet U ∧
      U.filter (Bare G v) = {u} ∧ bareContacts G U q = 0 ∧
      bareDegree G v = 10 ∧ spokes G H v = 6 ∧ bareDegree G q = 10 ∧ spokes G H q = 6 ∧
      (∀ y ∈ X, y ∉ J → 2 ≤ bareContacts G (J ∩ H) y) := by
  intro U X hE
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hn,ht,hr,hk,hBudget⟩ :=
    noP_six_bare_high_edge_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv huv
  have hvS : v ∈ J ∩ H := mem_inter.mpr ⟨hvJ,hv⟩
  have hk5 : (J ∩ U).card = 5 := by
    rcases hk with h4 | h5
    · have hAll := noP_six_bare_mixed_four_all_hubs_grade_nine hG hNo14 hH hLow hSpokes hAlpha hP
        hCount hu8 hJ hLocal huJ hvS huv hn ht hr h4 hBudget
      have hEmpty : U.filter (fun y => bareDegree G y = 8) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hxU,hx8⟩ := mem_filter.mp hx
        have hx9 := hAll x hxU
        omega
      rw [hEmpty,card_empty] at hE
      omega
    · exact h5
  let δ := ∑ y ∈ J ∩ H, (7 - spokes G H y)
  let O := (H \ J).erase u
  let sh (y : Fin 67) := 2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0)
  change δ + bareRemainingExcess G H J u + (∑ y ∈ O, sh y) + 8 ≤ 2 * (J ∩ U).card at hBudget
  have hδ : δ ≤ 2 := by omega
  have hProfile := noP_six_bare_mixed_five_exception_bound hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hu hu8 hJ hLocal huJ hvS huv hn ht hr hk5
  have hRaw := cone_terminal_raw_ge_floor_add_retained hJ huJ hvS huv
    (show 84 ≤ ElevenHighThirteen.effective G J from effective_floor_at_local_twelve hG hNo14 hJ hLocal hn)
  have hSat : (∑ x ∈ J, bareDegree G x) + (U.filter (fun y => bareDegree G y = 8)).card = 90 := by
    have hh := hProfile.2.1
    change (∑ x ∈ J, bareDegree G x) + (U.filter (fun y => bareDegree G y = 8)).card ≤ 90 at hh
    omega
  have hGrades := hProfile.2.2 hSat hδ
  obtain ⟨hO,hUI,hvL,hInactive⟩ := noP_six_bare_mixed_five_geometry hG hNo14 hH hLow hSpokes
    hAlpha hP hCount hu hu8 hJ huJ hvS hv8 huv hk5
  have hT2 : (J ∩ X).card = 2 := by
    have hPart := card_sdiff_add_card_inter (J ∩ H) U
    have hEq : J ∩ H ∩ U = J ∩ U := by
      ext z
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
    have hDiff : (J ∩ H) \ U = J ∩ X := by ext z; simp [X,and_assoc]
    rw [hEq,hDiff,hk5,ht] at hPart
    omega
  have hvT : v ∈ J ∩ X := mem_inter.mpr
    ⟨hvJ,mem_sdiff.mpr ⟨hv,fun h => hv8 (mem_filter.mp h).2⟩⟩
  have hEr : ((J ∩ X).erase v).card = 1 := by rw [card_erase_of_mem hvT,hT2]
  obtain ⟨q,hq⟩ := card_eq_one.mp hEr
  have hqE : q ∈ (J ∩ X).erase v := hq.symm ▸ mem_singleton_self q
  obtain ⟨hqv,hqT⟩ := mem_erase.mp hqE
  have hqS : q ∈ J ∩ H := mem_inter.mpr ⟨(mem_inter.mp hqT).1,(mem_sdiff.mp (mem_inter.mp hqT).2).1⟩
  have hPair : J ∩ X = {v,q} := by rw [← hq,insert_erase hvT]
  obtain ⟨hv10,hv6⟩ := hGrades v hvT
  obtain ⟨hq10,hq6⟩ := hGrades q hqT
  have hTwo := sum_le_sum_of_subset_of_nonneg
    (insert_subset hvS (singleton_subset_iff.mpr hqS))
    (fun _ _ _ => Nat.zero_le _) (f := fun z => 7 - spokes G H z)
  rw [sum_insert (by simp [hqv.symm]),sum_singleton,hv6,hq6] at hTwo
  change (7 - 6) + (7 - 6) ≤ δ at hTwo
  refine ⟨J,q,hJ,hPair,hqv.symm,hO,hUI,hvL,hInactive q hqS hqv,hv10,hv6,hq10,hq6,?_⟩
  intro y hy hyJ
  obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hy
  have hyu : y ≠ u := fun he => hyU (he ▸ mem_filter.mpr ⟨hu,hu8⟩)
  have hyO : y ∈ O := mem_erase.mpr ⟨hyu,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
  have hShort := single_le_sum (s := O) (f := sh) (fun _ _ => Nat.zero_le _) hyO
  have hz : sh y = 0 := by omega
  change 2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0) = 0 at hz
  simp only [if_neg hyU,Nat.sub_zero] at hz
  omega

#print axioms noP_six_bare_mixed_two_exception_profile
end Erdos151.Order67.ThirteenHighThirteen
