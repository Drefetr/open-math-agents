import Order67PEmptyEightZeroPairK5DoubleNonbare
import Order67PEmptyEightZeroPairK6AfterK5

/-! The nonbare-DE D-plus-double branch excludes k=5 and immediately feeds
the first d-root k=6 row. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem zero_pair_nonbare_DE_d_root_first_k6_rows
    {G : SimpleGraph (Fin 67)} {H U J : Finset (Fin 67)}
    {d D A E e : Fin 67}
    (hUeq : U = H.filter (fun z => spokes G H z = 8))
    (hUcard : U.card = 8) (hUsub : U ⊆ H) (hdU : d ∈ U)
    (hJ : G.IsIndepSet J) (hJcard : J.card = 12) (hJH : (J ∩ H).card = 7)
    (hRaw : 88 ≤ ∑ x ∈ J, bareDegree G x)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 8)
    (hGrade : ∀ x ∈ H, 7 ≤ spokes G H x → bareDegree G x ≤ 9)
    (hdOmit : d ∉ J)
    (hNoPair : ∀ u ∈ H.filter (fun y => spokes G H y = 8),
      ∀ v ∈ H.filter (fun y => spokes G H y = 8), u ≠ v → ¬ Bare G u v)
    (hSlack : (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J d +
      (∑ y ∈ (H \ J).erase d,
        (2 - bareContacts G (J ∩ H) y -
          (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 10 ≤
      2 * (J ∩ H.filter (fun y => spokes G H y = 8)).card)
    (hDA : D ≠ A)
    (hDselected : D ∈ J ∩ H) (hDout : D ∉ U) (hDd : Bare G D d)
    (hDfiber : U.filter (Bare G D) = {d})
    (hAselected : A ∈ J ∩ H) (hAout : A ∉ U)
    (hAcount : bareContacts G U A = 2)
    (hEH : E ∈ H) (hEout : E ∉ U) (hEomit : E ∉ J)
    (hEneD : E ≠ D) (hEneA : E ≠ A)
    (hEfiber : U.filter (Bare G E) = {e})
    (hLeafFiber : H.filter (Bare G e) = {E})
    (hDE : ¬ Bare G D E) :
    (J ∩ H) \ U = {D} ∧
      bareContacts G (J ∩ H) E = (if e ∈ J then 1 else 0) ∧
      (e ∉ J → bareContacts G (J ∩ H) e = 0) := by
  have hJUNot5 : (J ∩ U).card ≠ 5 := by
    intro hk5U
    have hk5 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5 := by
      simpa [hUeq] using hk5U
    have hSCards : ((J ∩ H) \ U).card = 2 := by
      have hInter : (J ∩ H) ∩ U = J ∩ U := by
        ext z
        simp only [mem_inter]
        constructor
        · rintro ⟨⟨hzJ, hzH⟩, hzU⟩
          exact ⟨hzJ, hzU⟩
        · rintro ⟨hzJ, hzU⟩
          exact ⟨⟨hzJ, hUsub hzU⟩, hzU⟩
      have hs := card_sdiff_add_card_inter (J ∩ H) U
      rw [hInter, hJH, hk5U] at hs
      omega
    have hPairSub : ({D, A} : Finset (Fin 67)) ⊆ (J ∩ H) \ U := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_sdiff.mpr ⟨hDselected, hDout⟩
      · exact mem_sdiff.mpr ⟨hAselected, hAout⟩
    have hCenters : (J ∩ H) \ U = {D, A} := by
      symm
      apply eq_of_subset_of_card_le hPairSub
      rw [hSCards]
      simp [hDA]
    exact zero_pair_k5_D_double_nonbare_DE_impossible
      hUeq hUcard hdU hJ hJcard hJH hRaw hLow hSpokes hGrade hdOmit hNoPair hk5 hSlack
      hCenters hDA hDselected hDout hDd hDfiber hAselected hAout hAcount
      hEH hEout hEomit hEfiber hDE
  have hSlackU := hSlack
  rw [← hUeq] at hSlackU
  exact zero_pair_k6_first_d_rows_after_k5_exclusion
    hUeq hUcard hUsub hJH hJUNot5 hDselected hDout hEH hEout hEomit hEneD
    hDE hEfiber hLeafFiber hSlackU

#print axioms zero_pair_nonbare_DE_d_root_first_k6_rows

end Erdos151.Order67.ThirteenHighThirteen
