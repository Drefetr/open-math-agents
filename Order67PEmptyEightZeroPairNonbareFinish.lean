import Order67PEmptyEightZeroPairCentres
import Order67PEmptyEightZeroPairK6NonbareDE
import Order67PEmptyEightZeroPairK6ParentExtract
import Order67PEmptyEightZeroPairK5FullTerminal

/-! Final composition for the nonbare singleton-center case. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem zero_pair_nonbare_22211_second_root_k5_excluded
    {G : SimpleGraph (Fin 67)} {H U J : Finset (Fin 67)}
    {x a d e b1 b2 c1 c2 A B C D E a1 a2 : Fin 67}
    (hDE : ¬ Bare G D E)
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ y ∉ H, bareDegree G y ≤ 5)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun z => spokes G H z = 8)).card = 8)
    (hU : U = H.filter (fun z => spokes G H z = 8))
    (hX : H \ H.filter (fun z => spokes G H z = 8) = {A, B, C, D, E})
    (hUProfile : U = {x, a, d, e, b1, b2, c1, c2})
    (hxa : x ≠ a)
    (hCoreB : ({x, a, b1, b2} : Finset (Fin 67)).card = 4)
    (hCoreC : ({x, a, c1, c2} : Finset (Fin 67)).card = 4)
    (hCoreD : ({x, a, d, e} : Finset (Fin 67)).card = 4)
    (hCenterNodup : ([A, B, C, D, E] : List (Fin 67)).Nodup)
    (hOne : ∀ z ∈ H.filter (fun y => spokes G H y = 8), bareContacts G H z = 1)
    (hNoPair : ∀ u ∈ H.filter (fun y => spokes G H y = 8),
      ∀ v ∈ H.filter (fun y => spokes G H y = 8), u ≠ v → ¬ Bare G u v)
    (hAx : Bare G A x) (hAa : Bare G A a)
    (hBb1 : Bare G B b1) (hBb2 : Bare G B b2)
    (hCc1 : Bare G C c1) (hCc2 : Bare G C c2)
    (hDd : Bare G D d) (hEe : Bare G E e)
    (hDOne : (H.filter (fun z => spokes G H z = 8)).filter (Bare G D) = {d})
    (hEOne : (H.filter (fun z => spokes G H z = 8)).filter (Bare G E) = {e})
    (hAout : A ∉ U)
    (hDH : D ∈ H) (hDU : D ∉ U) (hDneA : D ≠ A) (hDneE : D ≠ E)
    (hEH : E ∈ H) (hEU : E ∉ U) (hEneA : E ≠ A) (hEneD : E ≠ D)
    (ha1 : a1 ∈ H.filter (Bare G A)) (ha2 : a2 ∈ H.filter (Bare G A))
    (haNe : a1 ≠ a2)
    (hdNe1 : D ≠ a1) (hdNe2 : D ≠ a2)
    (heNe1 : E ≠ a1) (heNe2 : E ≠ a2)
    (hTerminal : G.IsIndepSet J ∧ OrdinaryLocal G J ∧ A ∈ J ∧ x ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) x = 5 ∧
      (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J x +
        (∑ y ∈ (H \ J).erase x,
          (2 - bareContacts G (J ∩ H) y -
            (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 10 ≤
        2 * (J ∩ U).card) : (J ∩ U).card ≠ 5 := by
  rcases hTerminal with ⟨hJ, hLocal, hA, hx, hJ12, hS7, hSelected, hSlack⟩
  intro hk5
  have hAH : A ∈ H := by
    have hAX : A ∈ H \ H.filter (fun z => spokes G H z = 8) := by
      rw [hX]
      simp
    exact (mem_sdiff.mp hAX).1
  exact False.elim (zero_pair_nonbare_22211_k5_ambient_terminal_impossible
    hDE hG hNo14 hH hLow hSpokes hAlpha hP hCount hU hX hUProfile hxa hCoreB hCoreC
    hCoreD hCenterNodup hOne hNoPair hAx hAa hBb1 hBb2 hCc1 hCc2 hDd hEe hDOne hEOne
    hAout (mem_inter.mpr ⟨hA, hAH⟩) hx hJ12 hAx hJ hLocal hSelected hS7
    (by simpa [hU] using hk5) (by simpa [hU] using hSlack)
    hDH hDU hDneA hDneE hEH hEU hEneA hEneD ha1 ha2 haNe
    hdNe1 hdNe2 heNe1 heNe2)

#print axioms zero_pair_nonbare_22211_second_root_k5_excluded

open Classical in
theorem zero_pair_nonbare_single_centers_finish
    {G : SimpleGraph (Fin 67)} {H Jd L : Finset (Fin 67)}
    {d a e x A : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hU : H.filter (fun z => spokes G H z = 8) = {d, a, e, x} ∪ L)
    (hUcard : (H.filter (fun z => spokes G H z = 8)).card = 8)
    (hdNeA : d ≠ a) (hdNeE : d ≠ e) (hdNeX : d ≠ x)
    (haNeE : a ≠ e) (haNeX : a ≠ x) (heNeX : e ≠ x)
    (hLavoid : ∀ z ∈ L, z ≠ d ∧ z ≠ a ∧ z ≠ e ∧ z ≠ x)
    (hShape : bareRemainingExcess G H Jd d = 0 ∧ e ∈ Jd ∧ x ∈ Jd ∧
      L ⊆ Jd)
    (hdH : d ∈ H) (hdOmit : d ∉ Jd) (hJd : G.IsIndepSet Jd)
    (hAx : Bare G A x) (hAa : Bare G A a) (hAH : A ∈ H)
    (hAoutside : A ∉ H.filter (fun z => spokes G H z = 8))
    (hNoK5 : ∀ J : Finset (Fin 67), G.IsIndepSet J → OrdinaryLocal G J →
      A ∈ J → x ∉ J → J.card = 12 → (J ∩ H).card = 7 →
      bareContacts G (J \ H) x = 5 →
      (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J x +
        (∑ y ∈ (H \ J).erase x,
          (2 - bareContacts G (J ∩ H) y -
            (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 10 ≤
        2 * (J ∩ H.filter (fun z => spokes G H z = 8)).card →
      (J ∩ H.filter (fun z => spokes G H z = 8)).card ≠ 5) : False := by
  have hxa : x ≠ a := Ne.symm haNeX
  exact zero_pair_nonbare_single_centers_second_terminal_contradiction
    hG hNo14 hH hLow hSpokes hAlpha hP hU hUcard
    hdNeA hdNeE hdNeX haNeE haNeX heNeX
    hLavoid
    hShape hdH hdOmit hJd hAx hAa hxa hAH hAoutside hNoK5

#print axioms zero_pair_nonbare_single_centers_finish
end Erdos151.Order67.ThirteenHighThirteen
