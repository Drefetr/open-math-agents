import Order67PEmptyEightMixedZeroPairTerminalShape
import Order67PEmptyEightMixedFiveTerminal
import Order67PEmptyEightMixedGrade
import Order67BarePacking

/-! Connect a five-hub terminal row to the 2,2,2,1,1 topology. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem zero_pair_k5_terminal_row_forces_single_centers_bare
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    {u v A D E e a₁ a₂ : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun x => spokes G H x = 8).card = 8)
    (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v)
    (hVJ : v ∈ J) (huJ : u ∉ J) (hJ12 : J.card = 12)
    (hS7 : (J ∩ H).card = 7) (hRaw : 88 ≤ ∑ x ∈ J, bareDegree G x)
    (hSlack : (∑ x ∈ J ∩ H, (7 - spokes G H x)) +
        bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u,
          (2 - bareContacts G (J ∩ H) y -
            (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 10 ≤
        2 * (J ∩ H.filter (fun z => spokes G H z = 8)).card)
    (hk5 : (J ∩ H.filter (fun z => spokes G H z = 8)).card = 5)
    (hScenters : J ∩ H ⊆ H.filter (fun z => spokes G H z = 8) ∪ {A, D})
    (hAOutside : A ∉ H.filter (fun z => spokes G H z = 8))
    (hEH : E ∈ H) (hEU : E ∉ H.filter (fun z => spokes G H z = 8))
    (hEneA : E ≠ A) (hEneD : E ≠ D)
    (hEone : (H.filter (fun z => spokes G H z = 8)).filter (Bare G E) = {e})
    (heS : e ∈ J ∩ H) (heBare : Bare G E e)
    (hA : A ∈ J ∩ H)
    (ha₁ : a₁ ∈ H.filter (Bare G A))
    (ha₂ : a₂ ∈ H.filter (Bare G A))
    (haNe : a₁ ≠ a₂) (heNe₁ : E ≠ a₁) (heNe₂ : E ≠ a₂) :
    Bare G D E := by
  let U := H.filter fun z => spokes G H z = 8
  let S := J ∩ H
  let W := (H \ J).erase u
  have hGrade := noP_eight_mixed_grade_caps hG hNo14 hH hLow hSpokes
    hAlpha hP hCount hu hu8 hv hv8 huv.1
  obtain ⟨hDef, hSat⟩ := noP_eight_mixed_five_saturates hk5 hSlack
  have hFiveGrade := noP_eight_mixed_five_selected_high_grades
    hLow hSpokes hGrade.2 hJ12 hS7 hRaw hDef
  obtain ⟨hAbare, hAseven⟩ := hFiveGrade A hA
  have hA8 : spokes G H A ≠ 8 := by
    intro h
    exact hAOutside (mem_filter.mpr ⟨(mem_inter.mp hA).2, h⟩)
  have hA7 : spokes G H A = 7 := hAseven hA8
  have hPartition : bareDegree G A = spokes G H A + bareContacts G H A := by
    have h := bareContacts_partition (G := G) (I := (univ : Finset (Fin 67)))
      (H := H) A
    rw [univ_inter] at h
    exact h.symm
  have hAcontacts : bareContacts G H A = 2 := by omega
  have hEJ : E ∉ J := by
    intro hEJ
    have hES : E ∈ S := mem_inter.mpr ⟨hEJ, hEH⟩
    have hESu := hScenters hES
    simp only [mem_union, mem_insert, mem_singleton] at hESu
    rcases hESu with hEU' | hEA | hED
    · exact hEU hEU'
    · exact hEneA hEA
    · exact hEneD hED
  have hEu : E ≠ u := by
    intro heq
    subst E
    exact hEU (mem_filter.mpr ⟨hu, hu8⟩)
  have hEW : E ∈ W := mem_erase.mpr ⟨hEu, mem_sdiff.mpr ⟨hEH, hEJ⟩⟩
  have hE8 : spokes G H E ≠ 8 := by
    intro he
    exact hEU (mem_filter.mpr ⟨hEH, he⟩)
  have hEsat0 := hSat E hEW
  rw [if_neg hE8] at hEsat0
  have hSsub : S ⊆ U ∪ {A, D} := by simpa [S, U] using hScenters
  exact zero_pair_k5_saturation_forces_single_centers_bare
    hSsub hEH heS heBare (by simpa [U] using hEone) hEsat0 hAcontacts
    ha₁ ha₂ haNe heNe₁ heNe₂

#print axioms zero_pair_k5_terminal_row_forces_single_centers_bare

end Erdos151.Order67.ThirteenHighThirteen
