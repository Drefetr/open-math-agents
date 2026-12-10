import Order67PEmptyEightZeroPairK5DoubleNonbare
import Order67PEmptyEightZeroPairK6AfterK5

/-! The nonbare-DE d-root terminal excludes k=5 and feeds the first k=6 row. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem zero_pair_nonbare_DE_d_root_first_k6_rows
    {G : SimpleGraph (Fin 67)} {H U J : Finset (Fin 67)}
    {d D E e : Fin 67}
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
    (hDselected : D ∈ J ∩ H) (hDout : D ∉ U) (hDd : Bare G D d)
    (hDfiber : U.filter (Bare G D) = {d})
    (hEH : E ∈ H) (hEout : E ∉ U) (hEomit : E ∉ J)
    (hEneD : E ≠ D) (hEfiber : U.filter (Bare G E) = {e})
    (hLeafFiber : H.filter (Bare G e) = {E}) (hDE : ¬ Bare G D E)
    (hOtherCentersDouble : ∀ A ∈ H \ U, A ≠ D → A ≠ E → bareContacts G U A = 2) :
    (J ∩ U).card = 6 ∧
      (J ∩ H) \ U = {D} ∧
      bareContacts G (J ∩ H) E = (if e ∈ J then 1 else 0) ∧
      (e ∉ J → bareContacts G (J ∩ H) e = 0) := by
  have hJUNot5 : (J ∩ U).card ≠ 5 := by
    intro hk5U
    have hk5 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5 := by
      simpa [hUeq] using hk5U
    exact zero_pair_k5_d_root_any_companion_nonbare_DE_impossible
      hUeq hUcard hdU hJ hJcard hJH hRaw hLow hSpokes hGrade hdOmit hNoPair hk5 hSlack
      hDselected hDout hDd hDfiber hEH hEout hEomit hEfiber hDE hOtherCentersDouble
  have hJU6 := zero_pair_d_terminal_selected_hub_count_eq_six
    hUsub hJH hJUNot5 hDselected hDout (by
      have hs := hSlack
      rw [← hUeq] at hs
      exact hs)
  have hSlackU := hSlack
  rw [← hUeq] at hSlackU
  have hRows := zero_pair_k6_first_d_rows_after_k5_exclusion
    hUeq hUcard hUsub hJH hJUNot5 hDselected hDout hEH hEout hEomit hEneD
    hDE hEfiber hLeafFiber hSlackU
  exact ⟨hJU6, hRows.1, hRows.2.1, hRows.2.2⟩

open Classical in
theorem zero_pair_nonbare_DE_d_root_exact_terminal_shape
    {G : SimpleGraph (Fin 67)} {H U J : Finset (Fin 67)} {L : Finset (Fin 67)}
    {d a e x D A E : Fin 67}
    (hUeq : U = H.filter (fun z => spokes G H z = 8))
    (hUcard : U.card = 8) (hUsub : U ⊆ H) (hdU : d ∈ U)
    (hJ : G.IsIndepSet J) (hJcard : J.card = 12) (hJH : (J ∩ H).card = 7)
    (hRaw : 88 ≤ ∑ z ∈ J, bareDegree G z)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 8)
    (hGrade : ∀ z ∈ H, 7 ≤ spokes G H z → bareDegree G z ≤ 9)
    (hdOmit : d ∉ J)
    (hNoPair : ∀ u ∈ H.filter (fun z => spokes G H z = 8),
      ∀ v ∈ H.filter (fun z => spokes G H z = 8), u ≠ v → ¬ Bare G u v)
    (hSlack : (∑ z ∈ J ∩ H, (7 - spokes G H z)) + bareRemainingExcess G H J d +
      (∑ z ∈ (H \ J).erase d,
        (2 - bareContacts G (J ∩ H) z -
          (if z ∈ H.filter (fun y => spokes G H y = 8) then 1 else 0))) + 10 ≤
      2 * (J ∩ H.filter (fun y => spokes G H y = 8)).card)
    (hDselected : D ∈ J ∩ H) (hDout : D ∉ U) (hDd : Bare G D d)
    (hDfiber : U.filter (Bare G D) = {d})
    (hEH : E ∈ H) (hEout : E ∉ U) (hEomit : E ∉ J)
    (hEneD : E ≠ D) (hEfiber : U.filter (Bare G E) = {e})
    (hLeafEFiber : H.filter (Bare G e) = {E}) (hDE : ¬ Bare G D E)
    (hOtherCentersDouble : ∀ c ∈ H \ U, c ≠ D → c ≠ E → bareContacts G U c = 2)
    (hUdecomp : H.filter (fun z => spokes G H z = 8) = {d, a, e, x} ∪ L)
    (hdNeA : d ≠ a) (hdNeE : d ≠ e) (hdNeX : d ≠ x)
    (haNeE : a ≠ e) (haNeX : a ≠ x) (heNeX : e ≠ x)
    (hLavoid : ∀ z ∈ L, z ≠ d ∧ z ≠ a ∧ z ≠ e ∧ z ≠ x)
    (haOmit : a ∉ J) (hA : A ∈ H) (hAomit : A ∉ J)
    (hLeafAFiber : H.filter (Bare G a) = {A}) :
    bareRemainingExcess G H J d = 0 ∧ e ∈ J ∧ x ∈ J ∧ L ⊆ J := by
  have hFirst := zero_pair_nonbare_DE_d_root_first_k6_rows
    hUeq hUcard hUsub hdU hJ hJcard hJH hRaw hLow hSpokes hGrade hdOmit hNoPair hSlack
    hDselected hDout hDd hDfiber hEH hEout hEomit hEneD hEfiber hLeafEFiber hDE
    hOtherCentersDouble
  have hk6 : (J ∩ H.filter (fun z => spokes G H z = 8)).card = 6 := by
    simpa [hUeq] using hFirst.1
  have hUcardFilter : (H.filter (fun z => spokes G H z = 8)).card = 8 := by
    simpa [hUeq] using hUcard
  have hDoutFilter : D ∉ H.filter (fun z => spokes G H z = 8) := by
    simpa [hUeq] using hDout
  have hEoutFilter : E ∉ H.filter (fun z => spokes G H z = 8) := by
    simpa [hUeq] using hEout
  have hEfiberFilter :
      (H.filter (fun z => spokes G H z = 8)).filter (Bare G E) = {e} := by
    simpa [hUeq] using hEfiber
  exact zero_pair_k6_first_d_terminal_shape_from_named_profile
    hUdecomp hdNeA hdNeE hdNeX haNeE haNeX heNeX hLavoid hUcardFilter hdOmit haOmit
    hDselected hDoutFilter hEH hEoutFilter hEomit hEneD hDE hEfiberFilter hLeafEFiber
    hA hAomit hLeafAFiber hk6 hJH hSlack

#print axioms zero_pair_nonbare_DE_d_root_first_k6_rows
#print axioms zero_pair_nonbare_DE_d_root_exact_terminal_shape

end Erdos151.Order67.ThirteenHighThirteen
