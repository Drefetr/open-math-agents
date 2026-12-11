import Order67ThirteenHighElevenUniqueSmallHubExteriorNoA
/-! Grade caps for the independent exterior of a small hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open Classical in
theorem rank_eleven_unique_small_hub_independent_exterior_grade_caps
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p = 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hWind : G.IsIndepSet (H \ insert p (H.filter (Bare G p)) : Finset (Fin 67))) :
    ∀ w ∈ H \ insert p (H.filter (Bare G p)),
      bareDegree G w ≤ 9 ∧ (spokes G H w = 7 → bareDegree G w ≤ 8) := by
  intro w hw
  have hwH := (mem_sdiff.mp hw).1
  have hwp : w ≠ p := fun he => (mem_sdiff.mp hw).2 (he ▸ mem_insert_self _ _)
  have hwMax := hUnique w hwH hwp
  have hwNo10 : bareDegree G w ≠ 10 := fun he =>
    rank_eleven_unique_small_hub_independent_exterior_no_ten c hH hAlpha hpH hp11 hp2 hUnique hWind hw he
  have hwNoA : bareDegree G w = 9 → spokes G H w ≠ 7 := fun h9 h7 =>
    rank_eleven_unique_small_hub_independent_exterior_no_A c hH hAlpha hpH hp11 hp2 hUnique hWind hw h9 h7
  constructor
  · omega
  · intro h7
    by_contra hn
    have h9 : bareDegree G w = 9 := by omega
    exact hwNoA h9 h7
#print axioms rank_eleven_unique_small_hub_independent_exterior_grade_caps
end Erdos151.Order67
