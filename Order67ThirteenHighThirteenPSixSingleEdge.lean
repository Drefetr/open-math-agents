import Order67SevenPDisjointCapacityAudit
import Order67SixPTwoEdgesAudit
import Order67ThirteenHighThirteenPSevenSupport
import Order67SixPIsolateTerminalLowCap

/-! Uniform capacity contradiction used in the six-P internal-edge case. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Classical
open ElevenHighThirteen (spokes)
open ManyHigh (spokeDeficit)
open TwelveHighUpper (eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

/-- Three selected P-hubs with exterior pairs disjoint from the root's pair
cannot fit in an isolate terminal. -/
theorem six_P_common_selected_capacity_false
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {u v : Fin 67} {Iu Iv A : Finset (Fin 67)}
    (huP : u ∈ eightTenHighs G H)
    (hIsoU : ∀ w ∈ eightTenHighs G H, ¬ Bare G u w)
    (T : EightTenThirteenTerminal G H u Iu)
    (hvP : v ∈ eightTenHighs G H)
    (hIsoV : ∀ w ∈ eightTenHighs G H, ¬ Bare G v w)
    (Tv : EightTenThirteenTerminal G H v Iv)
    (hvIu : v ∈ Iu)
    (hA : A ⊆ (Iu ∩ Iv) ∩ eightTenHighs G H)
    (hUne : ∀ x ∈ A, x ≠ v)
    (hA3 : 3 ≤ A.card) : False := by
  classical
  have hProfile := isolated_terminal_pair_profile
    hG hNo14 hH hLow hSpokes hAlpha hQ hvP hIsoV Tv
  have hSpokeDeficit : spokeDeficit G H Iv = 2 := hProfile.2
  have hSix : 6 ≤ (exclusiveLows G H v).card := by
    have hCount := Tv.exclusiveCount
    omega
  have hCap : ∀ y ∉ H, y ∉ Iu → bareContacts G Iu y ≤ 2 := by
    intro y hyH hyI
    exact six_P_isolate_terminal_low_cap hG hNo14 hH hLow hSpokes hAlpha hQ
      huP hIsoU T hyI hyH
  have hPairs : ∀ x ∈ A,
      Disjoint (H.filter (Bare G v)) (H.filter (Bare G x)) := by
    intro x hx
    apply Finset.disjoint_left.mpr
    intro z hzV hzX
    have hzVI : z ∈ Iv := (mem_inter.mp (Tv.oldHighs hzV)).1
    have hxI : x ∈ Iv := (mem_inter.mp (mem_inter.mp (hA hx)).1).2
    have hzx : Bare G x z := (mem_filter.mp hzX).2
    exact Tv.independent hxI hzVI hzx.1.ne hzx.1
  have hAcard := disjoint_high_pairs_capacity hG hNo14 hH hLow hSpokes
    hAlpha.le T.independent hvIu hvP (by
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp (hA hx)).1).1,
        (mem_inter.mp (hA hx)).2⟩) hUne hPairs hSix hCap
  omega

#print axioms six_P_common_selected_capacity_false

end Erdos151.Order67.ThirteenHighThirteen
