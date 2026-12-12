import Order67ThirteenHighTwelveNoPSixZeroThreeDoublesGrade
import Order67ThirteenHighTwelveNoPSixZeroDoubleCompanionsDistinct
import Order67PEmptyEightFourStarIncidence

/-! Three double centers cannot choose distinct companion pairs from two parity classes. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_zero_three_double_centers_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hNoException : ∀ x ∈ H, spokes G H x = 8 → bareContacts G H x = 1) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (X.filter (fun x => bareContacts G U x = 1)).card = 0 →
    (X.filter (fun x => bareContacts G U x = 2)).card ≠ 3 := by
  intro U X hNo1 hA3
  let A := X.filter fun x => bareContacts G U x = 2
  let D := X.filter fun x => bareContacts G U x = 0
  let L (x : Fin 67) := U.filter (Bare G x)
  have hAeq : A.card = 3 := hA3
  obtain ⟨hGrade,R,hRD,hR2,hO2,hrSide,hoSide⟩ :=
    rank_twelve_no_p_six_zero_three_double_centers_grade_cap ctx hH hAlpha hP hCount hNoException hNo1 hA3
  let O := D \ R
  change O.card = 2 at hO2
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
    obtain ⟨J,hRest⟩ := rank_twelve_no_p_six_zero_double_leaf_terminal ctx hH hAlpha hP hCount hNoException
      huH hu8 (hAH hp) hp8 (hSymm hpu) hp2
    exact ⟨u,J,hu,hRest⟩
  have hParity (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) (h2 : (J ∩ D).card = 2) :
      J ∩ D = R ∨ J ∩ D = O := by
    by_cases he : J ∩ D ⊆ R
    · exact Or.inl (eq_of_subset_of_card_le he (by omega))
    · obtain ⟨x,hx,hxR⟩ := not_subset.mp he
      have hxO : x ∈ O := mem_sdiff.mpr ⟨(mem_inter.mp hx).2,hxR⟩
      right
      apply eq_of_subset_of_card_le _ (by omega)
      intro y hy
      refine mem_sdiff.mpr ⟨(mem_inter.mp hy).2,fun hyR => ?_⟩
      have hh : y ∈ H.filter (Bare G x) := (hoSide x hxO).symm ▸ hyR
      have hxy := (mem_filter.mp hh).2.1
      exact hJ (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy.ne hxy
  have hCompare := rank_twelve_no_p_six_zero_double_terminals_different_companions ctx hH hAlpha hP hCount hNoException hGrade
  obtain ⟨p,q,r,hpq,hpr,hqr,hA⟩ := card_eq_three.mp hAeq
  have hp : p ∈ A := hA.symm ▸ (by simp)
  have hq : q ∈ A := hA.symm ▸ (by simp)
  have hr : r ∈ A := hA.symm ▸ (by simp)
  obtain ⟨u,J,hu,hJ,hpJ,huJ,hLJ,hJC,hJX,hJret,hJR,hJG,hJQ⟩ := hGet p hp
  obtain ⟨v,K,hv,hK,hqK,hvK,hLK,hKC,hKX,hKret,hKR,hKG,hKQ⟩ := hGet q hq
  obtain ⟨w,M,hw,hM,hrM,hwM,hLM,hMC,hMX,hMret,hMR,hMG,hMQ⟩ := hGet r hr
  have hpq' := hCompare p q u J K hp hq hpq hu hJ hpJ huJ hLJ hJC hJX hJret hJR hJG hJQ
    v hv hK hqK hvK hLK hKR
  have hpr' := hCompare p r u J M hp hr hpr hu hJ hpJ huJ hLJ hJC hJX hJret hJR hJG hJQ
    w hw hM hrM hwM hLM hMR
  have hqr' := hCompare q r v K M hq hr hqr hv hK hqK hvK hLK hKC hKX hKret hKR hKG hKQ
    w hw hM hrM hwM hLM hMR
  rcases hParity J hJ hJC with hj | hj <;>
    rcases hParity K hK hKC with hk | hk <;>
    rcases hParity M hM hMC with hm | hm
  all_goals first | exact hpq' (hj.trans hk.symm) | exact hpr' (hj.trans hm.symm) | exact hqr' (hk.trans hm.symm)

#print axioms rank_twelve_no_p_six_zero_three_double_centers_impossible
end Erdos151.Order67
