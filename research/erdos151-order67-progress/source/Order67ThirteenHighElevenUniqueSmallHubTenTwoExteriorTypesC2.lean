import Order67ThirteenHighElevenUniqueSmallHubTwoSpokePairNoD
/-! Both exterior tens of a marked ten have at most five low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open Classical in
theorem rank_eleven_unique_small_hub_two_spoke_marked_ten_exterior_types
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p = 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hvp : Bare G p v)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10) (hWidth : (J ∩ H).card ≤ 4)
    (hLow : 5 ≤ bareContacts G (J \ H) v) (hpJ : p ∉ J)
    (hTwo : (J ∩ (H \ insert p (H.filter (Bare G p)))).card = 2) :
    let V := J ∩ (H \ insert p (H.filter (Bare G p)))
    ∀ x ∈ V, bareDegree G x = 10 ∧ spokes G H x ≤ 5 := by
  intro V
  have hV2 : V.card = 2 := hTwo
  obtain ⟨_,hGrades,_⟩ := rank_eleven_unique_small_hub_leaf_ten_two_exterior_profile
    c hH hAlpha hpH hp11 (by omega) hUnique hvH hvp hJ hJ10 hWidth hLow hpJ hTwo
  obtain ⟨q,r,hqr,hVeq⟩ := card_eq_two.mp hV2
  have hqV : q ∈ V := by rw [hVeq]; simp
  have hrV : r ∈ V := by rw [hVeq]; simp
  have hqW := (mem_inter.mp hqV).2
  have hrW := (mem_inter.mp hrV).2
  have hqJ := (mem_inter.mp hqV).1
  have hrJ := (mem_inter.mp hrV).1
  have hNotAdj : ¬ G.Adj q r := hJ hqJ hrJ hqr
  have hq10 := hGrades q hqV
  have hr10 := hGrades r hrV
  have hqNo := rank_eleven_unique_small_hub_two_spoke_exterior_pair_no_D
    c hH hAlpha hpH hp11 hp2 hUnique hqW hrW hqr hNotAdj hq10
  have hrNo := rank_eleven_unique_small_hub_two_spoke_exterior_pair_no_D
    c hH hAlpha hpH hp11 hp2 hUnique hrW hqW hqr.symm (fun h => hNotAdj h.symm) hr10
  have hqCap := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha (mem_sdiff.mp hqW).1 hq10
  have hrCap := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha (mem_sdiff.mp hrW).1 hr10
  intro x hx
  have hxV : x ∈ V := hx
  have : x = q ∨ x = r := by rw [hVeq] at hxV; simpa using hxV
  rcases this with rfl | rfl <;> omega
#print axioms rank_eleven_unique_small_hub_two_spoke_marked_ten_exterior_types
end Erdos151.Order67
