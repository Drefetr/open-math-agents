import Order67PEmptySixTwoDoublesGrade
import Order67PEmptySixDoubleCompanionsDistinct

/-! Two double and two single centers are incompatible with the companion incidence bound. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_two_double_centers_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (X.filter (fun x => bareContacts G U x = 1)).card = 2 →
    (X.filter (fun x => bareContacts G U x = 2)).card ≠ 2 := by
  intro U X hS2 hA2
  let A := X.filter fun x => bareContacts G U x = 2
  let D := X.filter fun x => bareContacts G U x = 0
  let L (x : Fin 67) := U.filter (Bare G x)
  have hA := show A.card = 2 from hA2
  obtain ⟨hGrade,R,_,_,hCommon⟩ :=
    noP_six_two_double_centers_grade_cap hG hNo14 hH hLow hSpokes hAlpha hP hCount hS2 hA2
  have hAX : A ⊆ X := filter_subset _ _
  have hAH : A ⊆ H := hAX.trans sdiff_subset
  have hSymm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hyz,hxz⟩ => h.2 ⟨z,hxz,hyz⟩⟩
  have hGet (p : Fin 67) (hp : p ∈ A) :
      ∃ (u : Fin 67) (J : Finset (Fin 67)), u ∈ L p ∧ G.IsIndepSet J ∧ p ∈ J ∩ X ∧
        u ∉ J ∧ U \ J = L p ∧ (J ∩ D).card = 2 ∧ J ∩ X = insert p (J ∩ D) ∧
        bareContacts G (J \ H) u = 5 ∧ bareRemainingExcess G H J u = 0 ∧
        (∀ x ∈ J ∩ X, bareDegree G x = 9 ∧ spokes G H x = 7) ∧
        (∀ x ∈ X, x ∉ J → 2 ≤ bareContacts G (J ∩ H) x) := by
    have hp2 : (L p).card = 2 := (mem_filter.mp hp).2
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (L p).card by omega)
    obtain ⟨huU,hpu⟩ := mem_filter.mp hu
    obtain ⟨huH,hu8⟩ := mem_filter.mp huU
    have hp8 : spokes G H p ≠ 8 := fun h => (mem_sdiff.mp (hAX hp)).2 (mem_filter.mpr ⟨hAH hp,h⟩)
    obtain ⟨J,hRest⟩ := noP_six_double_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      huH hu8 (hAH hp) hp8 (hSymm hpu) hp2
    exact ⟨u,J,hu,hRest⟩
  obtain ⟨p,q,hpq,hEq⟩ := card_eq_two.mp hA
  have hp : p ∈ A := hEq.symm ▸ (by simp)
  have hq : q ∈ A := hEq.symm ▸ (by simp)
  obtain ⟨u,J,hu,hJ,hpJ,huJ,hLJ,hJC,hJX,hJret,hJR,hJG,hJQ⟩ := hGet p hp
  obtain ⟨v,K,hv,hK,hqK,hvK,hLK,hKC,hKX,hKret,hKR,hKG,hKQ⟩ := hGet q hq
  have hDiff := noP_six_double_terminals_different_companions hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hGrade p q u J K hp hq hpq hu hJ hpJ huJ hLJ hJC hJX hJret hJR hJG hJQ
    v hv hK hqK hvK hLK hKR
  exact hDiff ((hCommon J hJ hJC).trans (hCommon K hK hKC).symm)

#print axioms noP_six_two_double_centers_impossible
end Erdos151.Order67.ThirteenHighThirteen