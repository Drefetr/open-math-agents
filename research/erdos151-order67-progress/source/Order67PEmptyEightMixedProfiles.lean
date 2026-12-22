import Order67PEmptyEightMixedFiveTerminal
import Order67PEmptyEightMixedNoIsolates

/-! Transfer the mixed terminal to exact isolate-free leaf profiles. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

private theorem matching_endpoints_le_two_omitted
    {α : Type} [DecidableEq α] (P J : Finset α) (mate : α → α)
    (hP : ∀ x ∈ P, mate x ∈ P)
    (hInv : ∀ x ∈ P, mate (mate x) = x)
    (hOutside : ∀ x ∈ P, x ∈ J → mate x ∉ J) :
    P.card ≤ 2 * (P \ J).card := by
  let M := P ∩ J
  let N := P \ J
  have hMN : M.card ≤ N.card := by
    apply card_le_card_of_injOn mate
    · intro x hx
      have hxP := (mem_inter.mp hx).1
      have hxJ := (mem_inter.mp hx).2
      exact mem_sdiff.mpr ⟨hP x hxP,hOutside x hxP hxJ⟩
    · intro x hx y hy heq
      have hxP := (mem_inter.mp hx).1
      have hyP := (mem_inter.mp hy).1
      have h1 := hInv x hxP
      have h2 := hInv y hyP
      calc
        x = mate (mate x) := h1.symm
        _ = mate (mate y) := congrArg mate heq
        _ = y := h2
  have hPart := card_sdiff_add_card_inter P J
  change (P \ J).card + (P ∩ J).card = P.card at hPart
  change (P ∩ J).card ≤ (P \ J).card at hMN
  change P.card ≤ 2 * (P \ J).card
  omega

open Classical in
theorem noP_eight_mixed_leaf_center_bound
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    {x : Fin 67} (hx : x ∈ H \ H.filter (fun y => spokes G H y = 8)) :
    bareContacts G (H.filter (fun y => spokes G H y = 8)) x ≤ 2 := by
  let U := H.filter (fun y => spokes G H y = 8)
  let X := H \ U
  have hxX : x ∈ X := hx
  have hxH : x ∈ H := (mem_sdiff.mp hxX).1
  have hx8 : spokes G H x ≠ 8 := by
    intro h
    exact (mem_sdiff.mp hxX).2 (mem_filter.mpr ⟨hxH,h⟩)
  by_contra hLarge
  change ¬ bareContacts G U x ≤ 2 at hLarge
  have hThree : 3 ≤ bareContacts G U x := by omega
  have hPos : 0 < bareContacts G U x := lt_of_lt_of_le (by norm_num) hThree
  have hPos' : 0 < (U.filter (Bare G x)).card := by
    simpa [bareContacts] using hPos
  obtain ⟨u,hu⟩ := card_pos.mp hPos'
  have huU : u ∈ U := (mem_filter.mp hu).1
  have huu : Bare G x u := (mem_filter.mp hu).2
  have huv : Bare G u x := ⟨huu.1.symm,fun ⟨z,hzu,hux⟩ =>
    huu.2 ⟨z,hux,hzu⟩⟩
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  obtain ⟨J,hJ,hLocal,hxJ,huJ,hn,ht,hr,hSlack,hRaw,hCases⟩ :=
    noP_eight_bare_mixed_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha hP
      hCount huH hu8 hxH hx8 huv
  rcases hCases with ⟨hk5,hZempty⟩ | ⟨hk6,_,_,_⟩
  · have hSat := noP_eight_mixed_five_saturates hk5 hSlack
    have hDef : (∑ y ∈ J ∩ H, (7 - spokes G H y)) = 0 := hSat.1
    obtain ⟨_,hSeven⟩ := noP_eight_mixed_grade_caps hG hNo14 hH hLow
      hSpokes hAlpha hP hCount huH hu8 hxH hx8 huv.1
    have hGrades := noP_eight_mixed_five_selected_high_grades hLow hSpokes
      (fun y hy hy7 => hSeven y hy hy7) hn ht hRaw hDef
    have hxS : x ∈ J ∩ H := mem_inter.mpr ⟨hxJ,hxH⟩
    obtain ⟨hDeg,hNot8⟩ := hGrades x hxS
    have hx7 : spokes G H x = 7 := hNot8 hx8
    have hCut := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) x
    have hMono : bareContacts G U x ≤ bareContacts G H x :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have hLeafLe : bareContacts G U x ≤ 2 := by omega
    omega
  · have hUcard : U.card = 8 := hCount
    have hUomitted : (U \ J).card = 2 := by
      have hp := card_sdiff_add_card_inter U J
      rw [inter_comm U J,hk6,hUcard] at hp
      omega
    have hNbrSub : U.filter (Bare G x) ⊆ U \ J := by
      intro y hy
      have hyU := (mem_filter.mp hy).1
      have hyx := (mem_filter.mp hy).2
      have hyJ : y ∉ J := by
        intro hmem
        exact hJ hmem hxJ hyx.1.ne.symm hyx.1.symm
      exact mem_sdiff.mpr ⟨hyU,hyJ⟩
    have hle := card_le_card hNbrSub
    have hLeafLe : bareContacts G U x ≤ 2 := by
      rw [hUomitted] at hle
      exact hle
    omega

#print axioms noP_eight_mixed_leaf_center_bound

end Erdos151.Order67.ThirteenHighThirteen
