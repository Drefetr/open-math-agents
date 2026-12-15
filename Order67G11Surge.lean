import Order67G11SurgeBounds
import Order67G11SurgeSmall
import Order67G11SurgeCover
import Order67G11TideCover

/-! Original graph bounds in the medium and large excess ranges. -/
namespace Erdos151.Order67.G11Core.Surge
open Finset SimpleGraph G11 G12 Generalisation12.Luna
open scoped Classical

variable {G : SimpleGraph (Fin 67)}

theorem middle (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 25)
    (X : ∀ z, SharedRoot G z 13) (ne : (live G univ).Nonempty)
    (lo : 16 ≤ poolExcess G) (hi : poolExcess G ≤ 49) :
    ∃ v, 3*v ≤ Flow.afterLeaves X ∧
      (61 ≤ Pair.total G .odd → 3*(v+4) ≤ Flow.afterLeaves X) ∧
      (poolExcess G ≤ 27 → 131604 ≤ 100*v + 42*poolEnergy G + 55*poolExcess G +
        48*(densePool G univ).card + 82*poolShortfall G) ∧
      (28 ≤ poolExcess G → 134020 ≤ 100*v + 62*poolEnergy G +
        90*poolExcess G + 83*(densePool G univ).card + 63*poolShortfall G) := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have pop := population hd hc
  have := pool_add G
  obtain ⟨v,paid,odd,a,b,_⟩ := reach all_covered Tide.all_covered h4 cap hc X ne lo (by omega)
  exact ⟨v,paid,odd hi,a,fun h => b h hi⟩

theorem late (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 25)
    (X : ∀ z, SharedRoot G z 13) (ne : (live G univ).Nonempty)
    (lo : 50 ≤ poolExcess G) (hi : poolEnergy G ≤ 99) :
    122478 ≤ 30*Flow.afterLeaves X + 60*poolEnergy G + 108*poolExcess G +
      51*(densePool G univ).card + 66*poolShortfall G := by
  obtain ⟨v,paid,_,_,_,large⟩ := reach all_covered Tide.all_covered h4 cap hc X ne (by omega) hi
  have := large lo
  omega

#print axioms middle
#print axioms late
end Erdos151.Order67.G11Core.Surge
