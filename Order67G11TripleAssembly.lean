import Order67G11DoubleSmall
import Order67G11TripleColourPhysical
import Order67G11FrontierReduction

/-! One population bound for each of the five bands, and one for
the good-colouring case. Both use the same chosen links. -/
namespace Erdos151.Order67.G11.Triple
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open TwentyFive (reqM0 reqN0 reqL0 reqE0)
open scoped Classical

def requirements := [reqSmall,reqM0,reqN0,reqL0,reqE0]

def Covered (x : Nat) (r : TwentyFive.Requirement) : Prop :=
  ∃ T rho, Valid 26 T rho r ∧ population 26 T r x < 0

def ColourCovered (x : Nat) : Prop :=
  ∃ T rho, Colour.Valid 26 T rho ∧ T.square = 0 ∧ Colour.population 26 T x 326 78 < 0

theorem exclude_of_coverage {m : Fin 67 → Nat} (G : SimpleGraph (Fin 67))
    (X : ∀ v, SharedRoot G v 13) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (C : Double.Conditions G X 26 m)
    (few : 26 + 6*(Band.heavySet G).card ≤ 60)
    (colour : ColourCovered (Band.heavySet G).card)
    (cover : ∀ r ∈ requirements, Covered (Band.heavySet G).card r) : False := by
  obtain ⟨T,_,ok,free,neg⟩ := colour
  have no := Colour.exclude G X h4 cap hc C ok free neg
  obtain ⟨Q,c⟩ := exists_critical G h4 no
  obtain ⟨v,hv,_⟩ := c.large
  have ne : (live G univ).Nonempty := ⟨v,c.live (subset_univ _) hv⟩
  have use (r) (hr : r ∈ requirements) (req : TwentyFive.Satisfied G X r) : False := by
    obtain ⟨S,_,valid,bad⟩ := cover r hr
    exact exclude G X h4 cap hc C ne valid req bad
  by_cases tiny : poolExcess G ≤ 15
  · exact use reqSmall (by simp [requirements]) (Double.small_requirement h4 cap X ne tiny)
  have hd (y : Fin 67) : G.degree y ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)
  have odd := Frontier.total_le_of_max G .odd 6 (fun y => by
    have := Surge.bare_bound hd y
    simp only [Pair.Shape.weight]
    omega)
  obtain ⟨r,hr,req⟩ := Frontier.large_requirement G X h4 cap (by omega) ne (by omega) (by omega)
  exact use r (List.mem_cons_of_mem _ hr) req

#print axioms exclude_of_coverage
end Erdos151.Order67.G11.Triple
