import Order67PEmptyEightZeroPairK5ParentSumCore
import Order67PEmptyEightMixedFiveTerminal

/-! The D-plus-double K5 row forces a forbidden E shortage when DE is nonbare. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem zero_pair_k5_D_double_nonbare_DE_impossible
    {G : SimpleGraph (Fin 67)} {H U J : Finset (Fin 67)}
    {d D A E e : Fin 67}
    (hUeq : U = H.filter (fun z => spokes G H z = 8))
    (hUcard : U.card = 8) (hdU : d ∈ U)
    (hJ : G.IsIndepSet J) (hJcard : J.card = 12) (hJH : (J ∩ H).card = 7)
    (hRaw : 88 ≤ ∑ x ∈ J, bareDegree G x)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 8)
    (hGrade : ∀ x ∈ H, 7 ≤ spokes G H x → bareDegree G x ≤ 9)
    (hdOmit : d ∉ J) (hNoPair : ∀ u ∈ H.filter (fun y => spokes G H y = 8),
      ∀ v ∈ H.filter (fun y => spokes G H y = 8), u ≠ v → ¬ Bare G u v)
    (hk5 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5)
    (hSlack : (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J d +
      (∑ y ∈ (H \ J).erase d,
        (2 - bareContacts G (J ∩ H) y -
          (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 10 ≤
      2 * (J ∩ H.filter (fun y => spokes G H y = 8)).card)
    (hCenters : (J ∩ H) \ U = {D, A}) (hDA : D ≠ A)
    (hDselected : D ∈ J ∩ H) (hDout : D ∉ U) (hDd : Bare G D d)
    (hDfiber : U.filter (Bare G D) = {d})
    (hAselected : A ∈ J ∩ H) (hAout : A ∉ U)
    (hAcount : bareContacts G U A = 2)
    (hEH : E ∈ H) (hEout : E ∉ U) (hEomit : E ∉ J)
    (hEfiber : U.filter (Bare G E) = {e})
    (hDE : ¬ Bare G D E) : False := by
  let S := (J ∩ H) \ U
  have hUsub : U ⊆ H := by rw [hUeq]; exact filter_subset _ _
  have hParent : ∀ z ∈ U \ J, ∃ c, c ∈ S ∧ Bare G c z := by
    intro z hz
    by_cases hzd : z = d
    · subst z
      exact ⟨D, by simpa [S] using And.intro hDselected hDout, hDd⟩
    · have hzFilter : z ∈ H.filter (fun y => spokes G H y = 8) := by
        simpa [hUeq] using (mem_sdiff.mp hz).1
      obtain ⟨c, hcJH, hcNotFilter, hcz⟩ :=
        zero_pair_k5_omitted_hub_has_selected_nonhub_parent
          hJ hdOmit hNoPair hk5 hSlack hzFilter (mem_sdiff.mp hz).2 hzd
      have hcNotU : c ∉ U := by simpa [hUeq] using hcNotFilter
      exact ⟨c, by simpa [S] using And.intro hcJH hcNotU, hcz⟩
  have hDcount : bareContacts G U D = 1 := by
    change (U.filter (Bare G D)).card = 1
    rw [hDfiber]
    simp
  have hCompanion := zero_pair_k5_selected_parent_sum_forces_double
    (U := U) (Z := U \ J) (S := S) (D := D) (Q := A)
    sdiff_subset (by
      have hs := card_sdiff_add_card_inter U J
      rw [inter_comm U J] at hs
      have hk5U : (J ∩ U).card = 5 := by simpa [hUeq] using hk5
      change (U \ J).card + (J ∩ U).card = U.card at hs
      rw [hUcard, hk5U] at hs
      omega)
    (by simpa [S] using hCenters) hDA hParent hDcount
  have hDefSat := noP_eight_mixed_five_saturates hk5 hSlack
  have hFiveGrade := noP_eight_mixed_five_selected_high_grades
    hLow hSpokes hGrade hJcard hJH hRaw hDefSat.1
  have hAgrade := hFiveGrade A hAselected
  have hAseven : spokes G H A = 7 := by
    have hAnot8 : spokes G H A ≠ 8 := by
      intro h
      have hAU : A ∈ U := by
        rw [hUeq]
        exact mem_filter.mpr ⟨(mem_inter.mp hAselected).2, h⟩
      exact hAout hAU
    exact hAgrade.2 hAnot8
  have hAcontacts : bareContacts G H A = 2 := by
    have hPartition : bareDegree G A = spokes G H A + bareContacts G H A := by
      have h := bareContacts_partition (G := G) (I := (univ : Finset (Fin 67)))
        (H := H) A
      rw [univ_inter] at h
      exact h.symm
    omega
  have hAE : ¬ Bare G A E := by
    intro hEdge
    have hSymm {u v : Fin 67} (h : Bare G u v) : Bare G v u := by
      refine ⟨h.1.symm, ?_⟩
      intro hCommon
      rcases hCommon with ⟨w, hwv, hwu⟩
      exact h.2 ⟨w, hwu, hwv⟩
    have hUEsubset : U.filter (Bare G A) ⊆ H.filter (Bare G A) :=
      filter_subset_filter (Bare G A) hUsub
    have hEfilter : E ∈ H.filter (Bare G A) :=
      mem_filter.mpr ⟨hEH, hEdge⟩
    have hEnotT : E ∉ U.filter (Bare G A) := by
      intro h
      exact hEout (mem_filter.mp h).1
    have hTcard : (U.filter (Bare G A)).card = 2 := by
      simpa [bareContacts] using hAcount
    have hInsert : insert E (U.filter (Bare G A)) ⊆ H.filter (Bare G A) := by
      intro y hy
      simp only [mem_insert] at hy
      rcases hy with rfl | hy
      · exact hEfilter
      · exact hUEsubset hy
    have hInsertCard : (insert E (U.filter (Bare G A))).card = 3 := by
      rw [card_insert_of_notMem hEnotT, hTcard]
    have hle := card_le_card hInsert
    change (insert E (U.filter (Bare G A))).card ≤ bareContacts G H A at hle
    rw [hInsertCard, hAcontacts] at hle
    omega
  have hSymm {u v : Fin 67} (h : Bare G u v) : Bare G v u := by
    refine ⟨h.1.symm, ?_⟩
    intro hCommon
    rcases hCommon with ⟨w, hwv, hwu⟩
    exact h.2 ⟨w, hwu, hwv⟩
  have hEcontactSub : (J ∩ H).filter (Bare G E) ⊆ {e} := by
    intro y hy
    have hyJH := (mem_filter.mp hy).1
    have hyBare := (mem_filter.mp hy).2
    by_cases hyU : y ∈ U
    · have hyEq : y = e := by
        have hyEf : y ∈ U.filter (Bare G E) := mem_filter.mpr ⟨hyU, hyBare⟩
        rw [hEfiber] at hyEf
        simpa using hyEf
      simpa [hyEq]
    · have hyS : y ∈ S := by simpa [S] using And.intro hyJH hyU
      change y ∈ (J ∩ H) \ U at hyS
      rw [hCenters] at hyS
      simp only [mem_insert, mem_singleton] at hyS
      rcases hyS with hyD | hyA
      · subst y
        exact False.elim (hDE (hSymm hyBare))
      · subst y
        exact False.elim (hAE (hSymm hyBare))
  have hEcontacts : bareContacts G (J ∩ H) E ≤ 1 := by
    have hle := card_le_card hEcontactSub
    change bareContacts G (J ∩ H) E ≤ ({e} : Finset (Fin 67)).card at hle
    simpa using hle
  have hEneD : E ≠ d := by
    intro h
    subst E
    exact hEout hdU
  have hEW : E ∈ (H \ J).erase d :=
    mem_erase.mpr ⟨hEneD, mem_sdiff.mpr ⟨hEH, hEomit⟩⟩
  have hE8 : spokes G H E ≠ 8 := by
    intro h
    have hEU : E ∈ U := by
      rw [hUeq]
      exact mem_filter.mpr ⟨hEH, h⟩
    exact hEout hEU
  have hESat := hDefSat.2 E hEW
  rw [if_neg hE8] at hESat
  omega

open Classical in
theorem zero_pair_k5_d_root_any_companion_nonbare_DE_impossible
    {G : SimpleGraph (Fin 67)} {H U J : Finset (Fin 67)}
    {d D E e : Fin 67}
    (hUeq : U = H.filter (fun z => spokes G H z = 8))
    (hUcard : U.card = 8) (hdU : d ∈ U) (hJ : G.IsIndepSet J)
    (hJcard : J.card = 12) (hJH : (J ∩ H).card = 7)
    (hRaw : 88 ≤ ∑ x ∈ J, bareDegree G x)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 8)
    (hGrade : ∀ x ∈ H, 7 ≤ spokes G H x → bareDegree G x ≤ 9)
    (hdOmit : d ∉ J)
    (hNoPair : ∀ u ∈ H.filter (fun y => spokes G H y = 8),
      ∀ v ∈ H.filter (fun y => spokes G H y = 8), u ≠ v → ¬ Bare G u v)
    (hk5 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5)
    (hSlack : (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J d +
      (∑ y ∈ (H \ J).erase d,
        (2 - bareContacts G (J ∩ H) y -
          (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 10 ≤
      2 * (J ∩ H.filter (fun y => spokes G H y = 8)).card)
    (hDselected : D ∈ J ∩ H) (hDout : D ∉ U) (hDd : Bare G D d)
    (hDfiber : U.filter (Bare G D) = {d})
    (hEH : E ∈ H) (hEout : E ∉ U) (hEomit : E ∉ J)
    (hEfiber : U.filter (Bare G E) = {e})
    (hDE : ¬ Bare G D E)
    (hOtherCentersDouble : ∀ A ∈ H \ U, A ≠ D → A ≠ E → bareContacts G U A = 2) :
    False := by
  let S := (J ∩ H) \ U
  have hUsub : U ⊆ H := by rw [hUeq]; exact filter_subset _ _
  have hk5U : (J ∩ U).card = 5 := by simpa [hUeq] using hk5
  have hSCard : S.card = 2 := by
    have hInter : (J ∩ H) ∩ U = J ∩ U := by
      ext z
      simp only [mem_inter]
      constructor
      · rintro ⟨⟨hzJ, hzH⟩, hzU⟩
        exact ⟨hzJ, hzU⟩
      · rintro ⟨hzJ, hzU⟩
        exact ⟨⟨hzJ, hUsub hzU⟩, hzU⟩
    have hs := card_sdiff_add_card_inter (J ∩ H) U
    change S.card + ((J ∩ H) ∩ U).card = (J ∩ H).card at hs
    rw [hInter, hJH, hk5U] at hs
    omega
  have hDmem : D ∈ S := mem_sdiff.mpr ⟨hDselected, hDout⟩
  have hNotSub : ¬ S ⊆ {D} := by
    intro hsub
    have hle := card_le_card hsub
    rw [hSCard] at hle
    simp at hle
  obtain ⟨A, hAmem, hAnotD⟩ := Finset.not_subset.mp hNotSub
  have hAselected : A ∈ J ∩ H := (mem_sdiff.mp hAmem).1
  have hAout : A ∉ U := (mem_sdiff.mp hAmem).2
  have hDA : D ≠ A := by
    intro h
    apply hAnotD
    simp [h]
  have hSprofile : S = {D, A} := by
    symm
    apply eq_of_subset_of_card_le (by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hDmem
      · exact hAmem)
    rw [hSCard]
    simp [hDA]
  have hOmit : (U \ J).card = 3 := by
    have hs := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hs
    change (U \ J).card + (J ∩ U).card = U.card at hs
    rw [hUcard, hk5U] at hs
    omega
  have hParents : ∀ z ∈ U \ J, ∃ c, c ∈ S ∧ Bare G c z := by
    intro z hz
    by_cases hzd : z = d
    · subst z
      exact ⟨D, hDmem, hDd⟩
    · have hzFilter : z ∈ H.filter (fun y => spokes G H y = 8) := by
        simpa [hUeq] using (mem_sdiff.mp hz).1
      obtain ⟨c, hcJH, hcNotFilter, hcz⟩ :=
        zero_pair_k5_omitted_hub_has_selected_nonhub_parent
          hJ hdOmit hNoPair hk5 hSlack hzFilter (mem_sdiff.mp hz).2 hzd
      have hcNotU : c ∉ U := by simpa [hUeq] using hcNotFilter
      exact ⟨c, by simpa [S] using And.intro hcJH hcNotU, hcz⟩
  have hDcount : bareContacts G U D = 1 := by
    change (U.filter (Bare G D)).card = 1
    rw [hDfiber]
    simp
  have hCompanion := zero_pair_k5_selected_parent_sum_forces_double
    (U := U) (Z := U \ J) (S := S) (D := D) (Q := A)
    sdiff_subset hOmit hSprofile hDA hParents hDcount
  have hEcount : bareContacts G U E = 1 := by
    change (U.filter (Bare G E)).card = 1
    rw [hEfiber]
    simp
  have hAEne : A ≠ E := by
    intro h
    subst A
    rw [hEcount] at hCompanion
    omega
  have hAH : A ∈ H := (mem_inter.mp (mem_sdiff.mp hAmem).1).2
  have hAcount : bareContacts G U A = 2 :=
    hOtherCentersDouble A (mem_sdiff.mpr ⟨hAH, hAout⟩) (Ne.symm hDA) hAEne
  exact zero_pair_k5_D_double_nonbare_DE_impossible
    hUeq hUcard hdU hJ hJcard hJH hRaw hLow hSpokes hGrade hdOmit hNoPair hk5 hSlack
    hSprofile hDA hDselected hDout hDd hDfiber hAselected hAout hAcount
    hEH hEout hEomit hEfiber hDE

#print axioms zero_pair_k5_D_double_nonbare_DE_impossible
#print axioms zero_pair_k5_d_root_any_companion_nonbare_DE_impossible

end Erdos151.Order67.ThirteenHighThirteen
