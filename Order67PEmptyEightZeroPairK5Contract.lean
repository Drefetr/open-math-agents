import Order67PEmptyEightZeroPairTerminalRows
import Order67PEmptyConeTerminal

/-! Explicit K5 exclusion contract for the nonbare single-center branch. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem zero_pair_nonbare_single_centers_k5_row_excluded
    {G : SimpleGraph (Fin 67)} {H J U : Finset (Fin 67)}
    {x A D E e a₁ a₂ : Fin 67}
    (hDE : ¬ Bare G D E)
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ y ∉ H, bareDegree G y ≤ 5)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun z => spokes G H z = 8)).card = 8)
    (hU : U = H.filter (fun z => spokes G H z = 8)) (hUcard : U.card = 8)
    (hx : x ∈ H) (hx8 : spokes G H x = 8)
    (hA : A ∈ J ∩ H) (hxOmit : x ∉ J) (hJ12 : J.card = 12)
    (hAx : Bare G A x)
    (hJ : G.IsIndepSet J)
    (hLocal : OrdinaryLocal G J)
    (hSelected : bareContacts G (J \ H) x = 5)
    (hS7 : (J ∩ H).card = 7)
    (hSlack : (∑ y ∈ J ∩ H, (7 - spokes G H y)) +
        bareRemainingExcess G H J x +
        (∑ y ∈ (H \ J).erase x,
          (2 - bareContacts G (J ∩ H) y -
            (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 10 ≤
        2 * (J ∩ U).card)
    (hScenters : J ∩ H ⊆ U ∪ {A, D})
    (hAOutside : A ∉ U)
    (hEH : E ∈ H) (hEU : E ∉ U)
    (hEneA : E ≠ A) (hEneD : E ≠ D)
    (hEone : U.filter (Bare G E) = {e})
    (heS : e ∈ J ∩ H) (heBare : Bare G E e)
    (ha₁ : a₁ ∈ H.filter (Bare G A))
    (ha₂ : a₂ ∈ H.filter (Bare G A))
    (haNe : a₁ ≠ a₂) (heNe₁ : E ≠ a₁) (heNe₂ : E ≠ a₂) :
    (J ∩ U).card ≠ 5 := by
  intro hk5
  have hv8 : spokes G H A ≠ 8 := by
    intro hA8
    exact hAOutside (by rw [hU]; exact mem_filter.mpr ⟨(mem_inter.mp hA).2, hA8⟩)
  have hU5 : (J ∩ H.filter (fun z => spokes G H z = 8)).card = 5 := by
    rw [← hU]
    exact hk5
  have hParent : Bare G x A := by
    exact ⟨hAx.1.symm, by
      rintro ⟨w, hwx, hwA⟩
      exact hAx.2 ⟨w, hwA, hwx⟩⟩
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve
    hG hNo14 hJ hLocal hJ12
  have hRaw : 88 ≤ ∑ y ∈ J, bareDegree G y := by
    have hBound := cone_terminal_raw_ge_floor_add_retained hJ
      hxOmit (show A ∈ J ∩ H from hA) hParent hFloor
    change 84 + (bareContacts G (J \ H) x - 1) ≤ ∑ y ∈ J, bareDegree G y at hBound
    rw [hSelected] at hBound
    omega
  have hSlack' := hSlack
  rw [hU] at hSlack'
  exact False.elim (hDE (zero_pair_k5_terminal_row_forces_single_centers_bare
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hx hx8 (mem_inter.mp hA).2 hv8 hParent
    (mem_inter.mp hA).1 hxOmit hJ12 hS7 hRaw hSlack' hU5
    (by simpa [hU] using hScenters) (by simpa [hU] using hAOutside)
    hEH (by simpa [hU] using hEU) hEneA hEneD (by simpa [hU] using hEone)
    heS heBare hA
    ha₁ ha₂ haNe heNe₁ heNe₂))

#print axioms zero_pair_nonbare_single_centers_k5_row_excluded

open Classical in
theorem zero_pair_k5_omitted_hub_has_selected_nonhub_parent
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {x z : Fin 67}
    (hJ : G.IsIndepSet J) (hxOmit : x ∉ J)
    (hNoPair : ∀ u ∈ H.filter (fun y => spokes G H y = 8),
      ∀ v ∈ H.filter (fun y => spokes G H y = 8), u ≠ v → ¬ Bare G u v)
    (hk5 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5)
    (hSlack : (∑ y ∈ J ∩ H, (7 - spokes G H y)) +
        bareRemainingExcess G H J x +
        (∑ y ∈ (H \ J).erase x,
          (2 - bareContacts G (J ∩ H) y -
            (if y ∈ H.filter (fun w => spokes G H w = 8) then 1 else 0))) + 10 ≤
        2 * (J ∩ H.filter (fun y => spokes G H y = 8)).card)
    (hzU : z ∈ H.filter (fun y => spokes G H y = 8))
    (hzOmit : z ∉ J) (hzNeX : z ≠ x) :
    ∃ c, c ∈ J ∩ H ∧ c ∉ H.filter (fun y => spokes G H y = 8) ∧ Bare G c z := by
  let U := H.filter fun y => spokes G H y = 8
  let S := J ∩ H
  let W := (H \ J).erase x
  let shortage (y : Fin 67) :=
    2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  have hSumZero : (∑ y ∈ W, shortage y) = 0 := by
    have hs := hSlack
    change (∑ y ∈ S, (7 - spokes G H y)) + bareRemainingExcess G H J x +
      (∑ y ∈ W, shortage y) + 10 ≤ 2 * (J ∩ U).card at hs
    rw [hk5] at hs
    omega
  have hzW : z ∈ W := by
    refine mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨(mem_filter.mp hzU).1, hzOmit⟩⟩
    intro heq
    exact hzNeX heq
  have hzShort : shortage z = 0 := by
    have hle := Finset.single_le_sum (fun y hy => Nat.zero_le (shortage y)) hzW
    omega
  have hzContactPos : 0 < bareContacts G S z := by
    by_contra hnot
    have hc0 : bareContacts G S z = 0 := Nat.eq_zero_of_not_pos hnot
    have hzU' : z ∈ U := by simpa [U] using hzU
    have h := hzShort
    simp [shortage, hzU', hc0] at h
  have hContactSet : 0 < (S.filter (Bare G z)).card := by
    simpa [bareContacts] using hzContactPos
  obtain ⟨c, hcS⟩ := Finset.card_pos.mp hContactSet
  have hcJ : c ∈ J := (mem_inter.mp (mem_filter.mp hcS).1).1
  have hcH : c ∈ H := (mem_inter.mp (mem_filter.mp hcS).1).2
  have hczBare : Bare G c z := by
    exact ⟨(mem_filter.mp hcS).2.1.symm, by
      rintro ⟨w, hwc, hwz⟩
      exact (mem_filter.mp hcS).2.2 ⟨w, hwz, hwc⟩⟩
  have hcNotU : c ∉ U := by
    intro hcU
    have hczNe : c ≠ z := by
      intro heq
      exact hzOmit (heq ▸ hcJ)
    exact hNoPair c hcU z hzU hczNe hczBare
  exact ⟨c, mem_inter.mpr ⟨hcJ, hcH⟩, hcNotU, hczBare⟩

#print axioms zero_pair_k5_omitted_hub_has_selected_nonhub_parent

open Classical in
theorem zero_pair_k5_omitted_hub_forces_its_parent_selected
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {x z p : Fin 67}
    (hJ : G.IsIndepSet J) (hxOmit : x ∉ J)
    (hNoPair : ∀ u ∈ H.filter (fun y => spokes G H y = 8),
      ∀ v ∈ H.filter (fun y => spokes G H y = 8), u ≠ v → ¬ Bare G u v)
    (hOne : bareContacts G H z = 1)
    (hk5 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5)
    (hSlack : (∑ y ∈ J ∩ H, (7 - spokes G H y)) +
        bareRemainingExcess G H J x +
        (∑ y ∈ (H \ J).erase x,
          (2 - bareContacts G (J ∩ H) y -
            (if y ∈ H.filter (fun w => spokes G H w = 8) then 1 else 0))) + 10 ≤
        2 * (J ∩ H.filter (fun y => spokes G H y = 8)).card)
    (hzU : z ∈ H.filter (fun y => spokes G H y = 8))
    (hzOmit : z ∉ J) (hzNeX : z ≠ x)
    (hpH : p ∈ H) (hpNotU : p ∉ H.filter (fun y => spokes G H y = 8))
    (hpz : Bare G p z) : p ∈ J := by
  obtain ⟨c, hcS, hcNotU, hcz⟩ := zero_pair_k5_omitted_hub_has_selected_nonhub_parent
    hJ hxOmit hNoPair hk5 hSlack hzU hzOmit hzNeX
  have hUnique : c = p := by
    by_contra hcp
    have hBareSymm {u v : Fin 67} (h : Bare G u v) : Bare G v u :=
      ⟨h.1.symm, by rintro ⟨w, hwv, hwu⟩; exact h.2 ⟨w, hwu, hwv⟩⟩
    have hpBare : Bare G z p := hBareSymm hpz
    have hcBare : Bare G z c := hBareSymm hcz
    have hpH' : p ∈ H := hpH
    have hcH : c ∈ H := (mem_inter.mp hcS).2
    have hSub : ({p, c} : Finset (Fin 67)) ⊆ H.filter (Bare G z) := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_filter.mpr ⟨hpH', hpBare⟩
      · exact mem_filter.mpr ⟨hcH, hcBare⟩
    have hPair : ({p, c} : Finset (Fin 67)).card = 2 := by simp [Ne.symm hcp]
    have hLe := card_le_card hSub
    change ({p, c} : Finset (Fin 67)).card ≤ bareContacts G H z at hLe
    rw [hOne, hPair] at hLe
    omega
  exact hUnique ▸ (mem_inter.mp hcS).1

#print axioms zero_pair_k5_omitted_hub_forces_its_parent_selected

end Erdos151.Order67.ThirteenHighThirteen
