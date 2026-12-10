import Order67PEmptyNineNoGradeTen
import Order67PEmptyIsolatedComplete

/-! The first leaf count in the nine-hub mixed-terminal case. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (spokes)
open Erdos151.Order67.TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_nine_mixed_twelve_has_two_X_leaves
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun v => spokes G H v = 8)).card = 9)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v) :
    let U := H.filter (fun y => spokes G H y = 8)
    let X := H \ U
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧ (J ∩ U).card = 6 ∧
      bareContacts G (J \ H) u = 5 ∧
      ∃ T, T ⊆ X \ J ∧ 2 ≤ T.card ∧
        ∀ y ∈ T, ∃ w ∈ J ∩ U, Bare G y w := by
  let U := H.filter (fun y => spokes G H y = 8)
  let X := H \ U
  obtain ⟨J,hJ,hLocal,hvJ,huJ,h12,hWidth,hk,hr,hBudget⟩ :=
    noP_nine_mixed_terminal_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hu hu8 hv hv8 huv
  let S := J ∩ H
  have hUcard : U.card = 9 := hCount
  have hUsub : U ⊆ H := filter_subset _ _
  have hXsub : X ⊆ H := sdiff_subset
  have hXcard : X.card = 4 := by
    have h := card_sdiff_of_subset hUsub
    rw [hH,hUcard] at h
    exact h
  have hSU : S ∩ U = J ∩ U := by
    ext z
    simp only [S,U,mem_inter,mem_filter]
    tauto
  have hSX : S ∩ X = {v} := by
    have hPart := card_sdiff_add_card_inter S U
    have hXpart : S \ U = S ∩ X := by
      ext z
      simp only [S,X,mem_sdiff,mem_inter]
      tauto
    rw [hXpart,hSU,hWidth,hk] at hPart
    have hvX : v ∈ X := mem_sdiff.mpr ⟨hv,fun h => hv8 (mem_filter.mp h).2⟩
    have hvS : v ∈ S := mem_inter.mpr ⟨hvJ,hv⟩
    have hvSX : v ∈ S ∩ X := mem_inter.mpr ⟨hvS,hvX⟩
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hvSX)
      (by simp only [card_singleton]; omega)).symm
  have hY : X \ J ⊆ (H \ J).erase u := by
    intro y hy
    obtain ⟨hyX,hyJ⟩ := mem_sdiff.mp hy
    apply mem_erase.mpr
    refine ⟨?_,mem_sdiff.mpr ⟨hXsub hyX,hyJ⟩⟩
    intro heq
    subst y
    exact (mem_sdiff.mp hyX).2 (mem_filter.mpr ⟨hu,hu8⟩)
  have hShortLe :
      (∑ y ∈ (H \ J).erase u,
        (2 - bareContacts G (J ∩ H) y -
          (if y ∈ H.filter (fun y => spokes G H y = 8) then 1 else 0))) ≤ 1 := by
    have hDef : 0 ≤ ∑ x ∈ J ∩ H, (7 - spokes G H x) := Nat.zero_le _
    have hExcess : 0 ≤ bareRemainingExcess G H J u := Nat.zero_le _
    omega
  let Bad := (X \ J).filter (fun y => bareContacts G S y < 2)
  let Good := (X \ J) \ Bad
  have hBadCard : Bad.card ≤ 1 := by
    by_contra h
    have hTwo : 2 ≤ Bad.card := by omega
    have hBadSub : Bad ⊆ (H \ J).erase u := fun y hy => hY ((mem_filter.mp hy).1)
    have hBadSum : 2 ≤ (∑ y ∈ Bad, (2 - bareContacts G S y)) := by
      calc
        2 ≤ Bad.card := hTwo
        _ = ∑ y ∈ Bad, (1 : ℕ) := by simp
        _ ≤ ∑ y ∈ Bad, (2 - bareContacts G S y) := by
          apply sum_le_sum
          intro y hy
          have hlt := (mem_filter.mp hy).2
          omega
    have hSumLe := sum_le_sum_of_subset_of_nonneg hBadSub
      (f := fun y => 2 - bareContacts G S y -
        (if y ∈ H.filter (fun y => spokes G H y = 8) then 1 else 0))
      (fun _ _ _ => Nat.zero_le _)
    have hBadAdjusted :
        (∑ y ∈ Bad, (2 - bareContacts G S y)) ≤
          ∑ y ∈ Bad, (2 - bareContacts G S y -
            (if y ∈ H.filter (fun y => spokes G H y = 8) then 1 else 0)) := by
      apply sum_le_sum
      intro y hy
      have hyX : y ∈ X := (mem_sdiff.mp (mem_filter.mp hy).1).1
      have hyU : y ∉ U := (mem_sdiff.mp hyX).2
      simp [U,hyU]
    simp only [S] at hSumLe hBadAdjusted hBadSum hShortLe
    omega
  have hGoodCard : 2 ≤ Good.card := by
    have hJX : (J ∩ X).card = 1 := by
      have hEq : J ∩ X = S ∩ X := by
        ext z
        simp [S,X]
      rw [hEq,hSX]
      simp
    have hBase : (X \ J).card = 3 := by
      have hPart := card_sdiff_add_card_inter X J
      rw [inter_comm X J] at hPart
      omega
    have hBadSub : Bad ⊆ X \ J := filter_subset _ _
    have hPart := card_sdiff_add_card_inter (X \ J) Bad
    rw [inter_eq_right.mpr hBadSub] at hPart
    rw [show (X \ J) \ Bad = Good from rfl] at hPart
    rw [hBase] at hPart
    omega
  refine ⟨J,hJ,hLocal,hvJ,huJ,h12,hWidth,hk,hr,Good,?_,hGoodCard,?_⟩
  · exact sdiff_subset
  · intro y hy
    have hyXJ : y ∈ X \ J := (mem_sdiff.mp hy).1
    have hyNotBad : y ∉ Bad := (mem_sdiff.mp hy).2
    have hyContact : 2 ≤ bareContacts G S y := by
      by_contra h
      have hyBad : y ∈ Bad := mem_filter.mpr ⟨hyXJ,by omega⟩
      exact hyNotBad hyBad
    have hNoOnlyV : ¬ (S.filter (Bare G y) ⊆ {v}) := by
      intro hSub
      have hCard := card_le_card hSub
      rw [card_singleton] at hCard
      change bareContacts G S y ≤ 1 at hCard
      omega
    have hHasU : ∃ w ∈ J ∩ U, Bare G y w := by
      by_contra hNone
      have hSub : S.filter (Bare G y) ⊆ {v} := by
        intro z hz
        have hzS := (mem_filter.mp hz).1
        have hzBare := (mem_filter.mp hz).2
        by_cases hzU : z ∈ U
        · exact False.elim (hNone ⟨z,mem_inter.mpr ⟨(mem_inter.mp hzS).1,hzU⟩,hzBare⟩)
        · have hzX : z ∈ X := mem_sdiff.mpr ⟨(mem_inter.mp hzS).2,hzU⟩
          have hzSX : z ∈ S ∩ X := mem_inter.mpr ⟨hzS,hzX⟩
          rw [hSX] at hzSX
          exact hzSX
      exact hNoOnlyV hSub
    obtain ⟨w,hw,hBare⟩ := hHasU
    exact ⟨w,hw,hBare⟩

#print axioms noP_nine_mixed_twelve_has_two_X_leaves

end Erdos151.Order67.ThirteenHighThirteen
