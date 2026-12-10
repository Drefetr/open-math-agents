import Order67PEmptyEightOnePairSingleGrade
import Order67PEmptyEightMixedPurity
import Order67PEmptySevenMixedPair

/-! All thirteen highs are pure and of grade nine in the remaining one-pair profile. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_one_pair_all_highs_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    2 + (∑ x ∈ X, bareContacts G U x) = 8 →
    (X.filter (fun p => bareContacts G U p = 1)).card = 2 →
    (∃ p ∈ X, bareContacts G U p = 2) →
    (∀ p ∈ H, bareDegree G p = 9 ∧ ∀ x, G.Adj p x → Bare G p x) ∧
      ∀ x ∈ X, spokes G H x = 7 := by
  intro U X hInc hTwoSingles hDouble
  obtain ⟨z,hzX,hzEq,hz9,hz7,hD,hSingle⟩ :=
    noP_eight_one_pair_inactive_attachment hG hNo14 hH hLow hSpokes hAlpha hP hCount hInc hDouble
  let F := X.filter fun p => bareContacts G U p = 0
  let S := X.filter fun p => bareContacts G U p = 1
  change F = {z} at hzEq
  change S.card = 2 at hTwoSingles
  have hz0 := (mem_filter.mp (show z ∈ F from hzEq.symm ▸ mem_singleton_self _)).2
  have hType (p : Fin 67) (hp : p ∈ X) : bareDegree G p = 9 ∧ spokes G H p = 7 := by
    have hUpper := noP_eight_mixed_leaf_center_bound hG hNo14 hH hLow hSpokes hAlpha hP hCount hp
    change bareContacts G U p ≤ 2 at hUpper
    have hcases : bareContacts G U p = 0 ∨ bareContacts G U p = 1 ∨ bareContacts G U p = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have h : p ∈ F := mem_filter.mpr ⟨hp,h0⟩
      rw [hzEq] at h
      exact (mem_singleton.mp h).symm ▸ ⟨hz9,hz7⟩
    · have hpS : p ∈ S := mem_filter.mpr ⟨hp,h1⟩
      obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (S.erase p).card by rw [card_erase_of_mem hpS,hTwoSingles]; decide)
      obtain ⟨hqp,hqS⟩ := mem_erase.mp hq
      obtain ⟨hqX,hq1⟩ := mem_filter.mp hqS
      exact noP_eight_one_pair_single_grade hG hNo14 hH hLow hSpokes hAlpha hP hCount hp hqX hzX hqp.symm
        h1 hq1 hz0 (hSingle p hp h1) (hSingle q hqX hq1)
    · exact ⟨(hD p hp h2).1,(hD p hp h2).2.1⟩
  have hGrade (p : Fin 67) (hp : p ∈ H) : bareDegree G p = 9 := by
    by_cases hpU : p ∈ U
    · have hp8 := (mem_filter.mp hpU).2
      have hp1 := noP_eight_all_hubs_have_one_bare_high_contact hG hNo14 hH hLow hSpokes hAlpha hP hCount
        p hp hp8
      obtain ⟨hh,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
      rw [he] at hh
      omega
    · exact (hType p (mem_sdiff.mpr ⟨hp,hpU⟩)).1
  obtain ⟨u,hu,p,hp,hup⟩ := (noP_eight_forced_mixed_configuration hG hNo14 hH hLow hSpokes hAlpha hP hCount).1
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
  have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
  have hTriple := noP_eight_mixed_edge_forces_low_triple hG hNo14 hH hLow hSpokes hAlpha hP hCount
    huH hu8 hpH hp8 hup.1
  refine ⟨?_,fun x hx => (hType x hx).2⟩
  intro a ha
  refine ⟨hGrade a ha,?_⟩
  intro x hax
  by_cases haU : a ∈ U
  · have ha8 := (mem_filter.mp haU).2
    by_cases hxH : x ∈ H
    · have hc := noP_eight_all_hubs_have_one_bare_high_contact hG hNo14 hH hLow hSpokes hAlpha hP hCount a ha ha8
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (H.filter (Bare G a)).card by
        change 0 < bareContacts G H a
        omega)
      have ⟨hyH,hay⟩ := mem_filter.mp hy
      have he := noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP ha ha8 hyH hay
        x hxH hax
      exact he.symm ▸ hay
    · exact noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes hAlpha hP a ha ha8 x hxH hax
  · exact noP_eight_mixed_nine_seven_pure_of_low_triple hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (fun v hv => (hGrade v hv).le) hTriple ha (hGrade a ha) (hType a (mem_sdiff.mpr ⟨ha,haU⟩)).2 x hax

#print axioms noP_eight_one_pair_all_highs_pure
end Erdos151.Order67.ThirteenHighThirteen
