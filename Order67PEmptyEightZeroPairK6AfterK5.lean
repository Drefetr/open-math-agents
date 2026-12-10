import Order67PEmptyEightZeroPairK6FirstRows

/-! A d-root with a selected nonhub center has exactly six selected hubs once
the K5 row has been excluded. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

theorem zero_pair_d_terminal_selected_hub_count_eq_six
    {G : SimpleGraph (Fin 67)} {H U J : Finset (Fin 67)} {d D : Fin 67}
    (hUsub : U ⊆ H) (hJH : (J ∩ H).card = 7)
    (hJUNot5 : (J ∩ U).card ≠ 5)
    (hDsel : D ∈ J ∩ H) (hDout : D ∉ U)
    (hSlack : (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J d +
      (∑ y ∈ (H \ J).erase d,
        (2 - bareContacts G (J ∩ H) y -
          (if y ∈ U then 1 else 0))) + 10 ≤ 2 * (J ∩ U).card) :
    (J ∩ U).card = 6 := by
  have hLower : 5 ≤ (J ∩ U).card := by omega
  have hSub : J ∩ U ⊆ (J ∩ H) \ {D} := by
    intro y hy
    have hyJ := (mem_inter.mp hy).1
    have hyU := (mem_inter.mp hy).2
    have hyH := hUsub hyU
    have hyNe : y ≠ D := by
      intro h
      exact hDout (h ▸ hyU)
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hyJ, hyH⟩, by simpa using hyNe⟩
  have hRest : ((J ∩ H) \ {D}).card = 6 := by
    have hs := card_sdiff_add_card_inter (J ∩ H) ({D} : Finset (Fin 67))
    have hInter : (J ∩ H) ∩ {D} = {D} := by
      ext y
      simp [hDsel]
    rw [hInter, hJH] at hs
    simp at hs
    omega
  have hUpper : (J ∩ U).card ≤ 6 := (card_le_card hSub).trans_eq hRest
  omega

open Classical in
theorem zero_pair_k6_first_d_rows_after_k5_exclusion
    {G : SimpleGraph (Fin 67)} {H J U : Finset (Fin 67)}
    {d D E e : Fin 67}
    (hU : U = H.filter (fun z => spokes G H z = 8))
    (hUcard : U.card = 8) (hUsub : U ⊆ H)
    (hJH : (J ∩ H).card = 7) (hJUNot5 : (J ∩ U).card ≠ 5)
    (hDsel : D ∈ J ∩ H) (hDout : D ∉ U)
    (hE : E ∈ H) (hEout : E ∉ U) (hEJ : E ∉ J) (hEneD : E ≠ D)
    (hDE : ¬ Bare G D E)
    (hEfiber : U.filter (Bare G E) = {e})
    (hLeafFiber : H.filter (Bare G e) = {E})
    (hSlack : (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J d +
      (∑ y ∈ (H \ J).erase d,
        (2 - bareContacts G (J ∩ H) y -
          (if y ∈ U then 1 else 0))) + 10 ≤ 2 * (J ∩ U).card) :
    (J ∩ H) \ U = {D} ∧
      bareContacts G (J ∩ H) E = (if e ∈ J then 1 else 0) ∧
      (e ∉ J → bareContacts G (J ∩ H) e = 0) := by
  have hk6 : (J ∩ U).card = 6 :=
    zero_pair_d_terminal_selected_hub_count_eq_six hUsub hJH hJUNot5 hDsel hDout hSlack
  exact zero_pair_k6_first_d_center_and_E_rows
    hU hUcard hUsub hJH hk6 hDsel hDout hE hEout hEJ hEneD hDE
    hEfiber hLeafFiber

#print axioms zero_pair_d_terminal_selected_hub_count_eq_six
#print axioms zero_pair_k6_first_d_rows_after_k5_exclusion

end Erdos151.Order67.ThirteenHighThirteen
