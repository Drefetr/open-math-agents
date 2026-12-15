import Order67G11ZeroAtlasSound
import Order67G11ZeroAtlasData

/-! Isomorphism coverage for the zero-contact graph on six to eight vertices. -/
namespace Erdos151.Order67.G11.ZeroAtlas
open G11Core

theorem covers {n : Nat} (hn : 6 ≤ n) (hn' : n ≤ 8) (G : SimpleGraph (Fin n))
    (h4 : G.CliqueFree 4) (h3 : Gᶜ.CliqueFree 3) :
    ∃ p : Equiv.Perm (Fin n), ∃ c ∈ catalog n,
      Excess.rel (G.comap p) = fun i j => i != j && Nine.atBit c i j := by
  interval_cases n
  · exact covers_of_valid (by decide) G h4 h3 _ plan6 checked6
  · exact covers_of_valid (by decide) G h4 h3 _ plan7 checked7
  · exact covers_of_valid (by decide) G h4 h3 _ plan8 checked8

#print axioms covers
end Erdos151.Order67.G11.ZeroAtlas
