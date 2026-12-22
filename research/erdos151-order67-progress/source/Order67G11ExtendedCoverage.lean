import Order67G11ExtendedColourPhysical
import Order67G11FrontierReduction

/-! The local tests for one case share a physical graph and one
selection of retained sets, including when the numerical witness
depends on a bound on the low vertices. -/
namespace Erdos151.Order67.G11.Extended
open Finset SimpleGraph Generalisation12.Luna G11Core
open TwentyFive (reqM0 reqN0 reqL0 reqE0)
open scoped Classical

def large := [reqM0,reqN0,reqL0,reqE0]

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (m : Fin 67 → Nat) (x : Nat)

def Covered (r : TwentyFive.Requirement) (tax : Nat → Nat → Nat) : Prop :=
  ∃ (U : Terms) (T : TwentyFive.Offer) (rho zFloor : Nat),
    Valid 26 T rho U r ∧ U.tax = tax ∧ Triple.Funds G X m U.raw U.clip ∧
    (U.zRate ≠ 0 → zFloor ≤ zTotal G) ∧ population 26 T U.zRate r zFloor x < 0

def ColourCovered : Prop :=
  ∃ (U : Terms) (T : TwentyFive.Colour.Offer) (rho zFloor : Nat),
    Colour.Valid 26 T rho U ∧ T.square = 0 ∧ Triple.Funds G X m U.raw U.clip ∧
    (U.zRate ≠ 0 → zFloor ≤ zTotal G) ∧ Colour.population 26 T U.zRate zFloor x 326 78 < 0

theorem choose {U : Terms} {T : TwentyFive.Offer} {r : TwentyFive.Requirement} {rho zFloor : Nat}
    (ok : Valid 26 T rho U r) (neg : population 26 T U.zRate r zFloor x < 0)
    (F : Triple.Funds G X m U.raw U.clip) (z : U.zRate ≠ 0 → zFloor ≤ zTotal G) :
    Covered G X m x r U.tax :=
  ⟨U,T,rho,zFloor,ok,rfl,F,z,neg⟩

theorem colour {U : Terms} {T : TwentyFive.Colour.Offer} {rho zFloor : Nat}
    (ok : Colour.Valid 26 T rho U) (neg : Colour.population 26 T U.zRate zFloor x 326 78 < 0)
    (free : T.square = 0) (F : Triple.Funds G X m U.raw U.clip)
    (z : U.zRate ≠ 0 → zFloor ≤ zTotal G) : ColourCovered G X m x :=
  ⟨U,T,rho,zFloor,ok,free,F,z,neg⟩

theorem exclude_of_coverage (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    (he : (Band.heavySet G).card = x) (few : 26 + 6*x ≤ 60)
    (r : TwentyFive.Requirement) (tax : Nat → Nat → Nat)
    (small : (live G univ).Nonempty → poolExcess G ≤ 15 → TwentyFive.Satisfied G X (raised G r tax))
    (col : ColourCovered G X m x) (first : Covered G X m x r tax)
    (rest : ∀ s ∈ large, Covered G X m x s (fun _ _ => 0)) : False := by
  subst x
  obtain ⟨U,T,rho,z,ok,free,F,paid,neg⟩ := col
  have no := Colour.exclude G X h4 cap hc F ok free paid neg
  obtain ⟨Q,c⟩ := exists_critical G h4 no
  obtain ⟨v,hv,_⟩ := c.large
  have ne : (live G univ).Nonempty := ⟨v,c.live (subset_univ _) hv⟩
  have stop (s t) (h : Covered G X m (Band.heavySet G).card s t)
      (req : TwentyFive.Satisfied G X (raised G s t)) : False := by
    obtain ⟨W,S,_,_,valid,rfl,ready,due,bad⟩ := h
    exact exclude G X h4 cap hc ready ne valid req due bad
  by_cases tiny : poolExcess G ≤ 15
  · exact stop _ _ first (small ne tiny)
  have hd (y : Fin 67) : G.degree y ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)
  have odd := Frontier.total_le_of_max G .odd 6 (fun y => by
    have := Surge.bare_bound hd y
    simp only [Pair.Shape.weight]
    omega)
  obtain ⟨s,hs,req⟩ := Frontier.large_requirement G X h4 cap (by omega) ne (by omega) (by omega)
  exact stop _ _ (rest s hs) (by rw [raised_zero]; exact req)

#print axioms exclude_of_coverage
end Erdos151.Order67.G11.Extended
