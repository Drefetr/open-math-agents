import Order67ThirteenHighElevenFourNearSpokeCapacity
import Order67ThirteenHighElevenFourNearSpokeRows
import Order67ThirteenHighElevenFourNearSpokeNoSuccessor

/-! The width-six, five-retained-low near-terminal at size eleven is impossible. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_four_near_terminal_eleven_false
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (isolates G H).card = 4)
    (hTenCap : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 4)
    (hu : u ∈ isolates G H \ J)
    (hJ : G.IsIndepSet J) (hSize : J.card = 11)
    (hWidth : (J ∩ H).card ≤ 6)
    (hRet : 5 ≤ bareContacts G (J \ H) u) : False := by
  let T := (H \ J).filter (fun x => x ∉ isolates G H)
  have hCapacity := rank_eleven_four_near_spoke_capacity
    c hH hAlpha hMany hTenCap hu hJ hSize hWidth hRet
  obtain ⟨p,hpS,hp10,hp4,hEveryP,hCross,hTspokes,hTcard,hAllInT⟩ :=
    rank_eleven_four_near_spoke_rows
      c hH hAlpha hMany hTenCap hu hJ hSize hWidth hRet hCapacity
  have hpH : p ∈ H := (mem_inter.mp hpS).2
  have hTsub : T ⊆ H := by
    intro x hx
    exact (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hTbare : ∀ x ∈ T, Bare G p x := by
    intro x hx
    exact hEveryP x hx
  exact rank_eleven_four_near_spoke_bare_ten_contradiction
    c hH hAlpha hMany hTenCap hpH hp10 hp4 hTcard hTsub hTbare hAllInT hTspokes

#print axioms rank_eleven_four_near_terminal_eleven_false

end Erdos151.Order67
