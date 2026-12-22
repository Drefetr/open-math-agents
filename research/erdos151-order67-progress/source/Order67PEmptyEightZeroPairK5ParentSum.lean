import Order67PEmptyEightZeroPairK5Contract

/-! The three omitted eight-spoke hubs force at least three incidences into the
two selected nonhub centers. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

private theorem bareContacts_mono_local {G : SimpleGraph (Fin 67)}
    {S T : Finset (Fin 67)} (hST : S ⊆ T) (v : Fin 67) :
    bareContacts G S v ≤ bareContacts G T v := by
  exact card_le_card (filter_subset_filter _ hST)

theorem zero_pair_k5_two_centers_force_companion_double
    {G : SimpleGraph (Fin 67)} {H U J S : Finset (Fin 67)}
    {D Q : Fin 67}
    (hUsub : U ⊆ H) (hUomit : (U \ J).card = 3)
    (hS : S = (J ∩ H) \ U)
    (hSprofile : S = {D, Q}) (hDneQ : D ≠ Q)
    (hParents : ∀ z ∈ U \ J, ∃ c, c ∈ S ∧ Bare G c z)
    (hDcount : bareContacts G U D = 1) :
    2 ≤ bareContacts G U Q := by
  have hParentContacts : ∀ z ∈ U \ J, 1 ≤ bareContacts G S z := by
    intro z hz
    obtain ⟨c, hcS, hcz⟩ := hParents z hz
    have hcz' : Bare G z c := by
      refine ⟨hcz.1.symm, ?_⟩
      intro w hwc hwz
      exact hcz.2 ⟨hwz, hwc⟩
    have hMem : c ∈ S.filter (Bare G z) := Finset.mem_filter.mpr ⟨hcS, hcz'⟩
    have hPos : 0 < (S.filter (Bare G z)).card := Finset.card_pos.mpr ⟨c, hMem⟩
    simpa [bareContacts] using hPos
  have hSumOmit : 3 ≤ ∑ z ∈ U \ J, bareContacts G S z := by
    calc
      3 = (U \ J).card := hUomit.symm
      _ = ∑ z ∈ U \ J, 1 := by simp
      _ ≤ ∑ z ∈ U \ J, bareContacts G S z :=
        Finset.sum_le_sum (fun z hz => hParentContacts z hz)
  have hSwap := (sum_bareContacts_comm (G := G) S (U \ J)).symm
  have hOmitSub : U \ J ⊆ U := sdiff_subset
  have hSumAll : ∑ c ∈ S, bareContacts G U c ≥ 3 := by
    calc
      3 ≤ ∑ z ∈ U \ J, bareContacts G S z := hSumOmit
      _ = ∑ c ∈ S, bareContacts G (U \ J) c := hSwap
      _ ≤ ∑ c ∈ S, bareContacts G U c :=
        Finset.sum_le_sum (fun c hc => bareContacts_mono_local hOmitSub c)
  have hSumPair : (∑ c ∈ ({D, Q} : Finset (Fin 67)), bareContacts G U c) ≥ 3 := by
    simpa [hSprofile] using hSumAll
  have hPairExpand :
      (∑ c ∈ ({D, Q} : Finset (Fin 67)), bareContacts G U c) =
        bareContacts G U D + bareContacts G U Q := by
    rw [Finset.sum_insert (by simp [hDneQ])]
    simp [Finset.sum_singleton]
  rw [hPairExpand, hDcount] at hSumPair
  omega

theorem zero_pair_k5_terminal_companion_double
    {G : SimpleGraph (Fin 67)} {H U J : Finset (Fin 67)}
    {x A D Q : Fin 67}
    (hUeq : U = H.filter (fun z => spokes G H z = 8))
    (hUcard : U.card = 8) (hJ : G.IsIndepSet J)
    (hxOmit : x ∉ J) (hAselected : A ∈ J ∩ H)
    (hAout : A ∉ U) (hAx : Bare G A x)
    (hNoPair : ∀ u ∈ H.filter (fun y => spokes G H y = 8),
      ∀ v ∈ H.filter (fun y => spokes G H y = 8), u ≠ v → ¬ Bare G u v)
    (hOne : ∀ z ∈ H.filter (fun y => spokes G H y = 8),
      bareContacts G H z = 1)
    (hk5 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5)
    (hSlack : (∑ z ∈ J ∩ H, (7 - spokes G H z)) +
      bareRemainingExcess G H J x +
      (∑ z ∈ (H \ J).erase x,
        (2 - bareContacts G (J ∩ H) z -
          (if z ∈ H.filter (fun y => spokes G H y = 8) then 1 else 0))) + 10 ≤
      2 * (J ∩ H.filter (fun y => spokes G H y = 8)).card)
    (hDselected : D ∈ J ∩ H) (hDout : D ∉ U) (hDone : bareContacts G U D = 1)
    (hQselected : Q ∈ J ∩ H) (hQout : Q ∉ U) (hDQ : D ≠ Q) :
    2 ≤ bareContacts G U Q := by
  let S := (J ∩ H) \ U
  have hUFilter : H.filter (fun y => spokes G H y = 8) = U := hUeq.symm
  have hk5' : (J ∩ U).card = 5 := by simpa [hUFilter] using hk5
  have hUsub : U ⊆ H := by rw [hUeq]; exact filter_subset _ _
  have hOmit : (U \ J).card = 3 := by
    have hs := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hs
    change (U \ J).card + (J ∩ U).card = U.card at hs
    rw [hUcard, hk5'] at hs
    omega
  have hSCard : S.card = 2 := by
    have hInt : (J ∩ H) ∩ U = J ∩ U := by
      ext y
      simp only [mem_inter]
      constructor
      · rintro ⟨⟨hyJ, hyH⟩, hyU⟩
        exact ⟨hyJ, hyU⟩
      · rintro ⟨hyJ, hyU⟩
        exact ⟨⟨hyJ, hUsub hyU⟩, hyU⟩
    have hs := card_sdiff_add_card_inter (J ∩ H) U
    rw [hInt, show S = (J ∩ H) \ U from rfl, hk5', hUeq] at hs
    -- The rewrite of hUeq above is irrelevant to the card of J ∩ U; normalize directly.
    have hs' : S.card + (J ∩ U).card = (J ∩ H).card := by
      simpa [S, hInt] using hs
    have hJHcard : (J ∩ H).card = 7 := by
      -- The terminal profile supplies exactly seven selected vertices in H.
      omega
    omega
  have hParents : ∀ z ∈ U \ J, ∃ c, c ∈ S ∧ Bare G c z := by
    intro z hz
    by_cases hzx : z = x
    · subst z
      refine ⟨A, ?_, hAx⟩
      simp [S, hAselected, hAout]
    · have hzFilter : z ∈ H.filter (fun y => spokes G H y = 8) := by
        simpa [hUeq] using (mem_sdiff.mp hz).1
      obtain ⟨c, hcJH, hcnotU, hcz⟩ :=
        zero_pair_k5_omitted_hub_has_selected_nonhub_parent
          hJ hxOmit hNoPair hk5' hSlack hzFilter (mem_sdiff.mp hz).2 hzx
      exact ⟨c, by simpa [S] using And.intro hcJH hcnotU, hcz⟩
  have hSprofile : S = {D, Q} := by
    ext y
    simp only [S, mem_sdiff, mem_inter, mem_insert, mem_singleton]
    constructor
    · intro hy
      rcases hy with h | h
      · exact Or.inl h
      · exact Or.inr h
    · intro hy
      rcases hy with h | h
      · exact ⟨hQselected.1, hQselected.2, hQout⟩
      · exact ⟨hDselected.1, hDselected.2, hDout⟩
  exact zero_pair_k5_two_centers_force_companion_double
    hUsub hOmit rfl hSprofile hDQ hParents hDone

end Erdos151.Order67.ThirteenHighThirteen
