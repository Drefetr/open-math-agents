import Order67G11ExtendedCoverage

/-! A finite certificate can use a fixed schedule and any nonnegative
price for the low-vertex sum. Supply the lower bound on that sum each
time the certificate is applied. -/
namespace Erdos151.Order67.G11.Extended
open SimpleGraph Generalisation12.Luna
open scoped Classical

def Fits (x z : Nat) (U : Terms) (r : TwentyFive.Requirement) : Prop :=
  ∃ (T : TwentyFive.Offer) (rho a : Nat),
    Valid 26 T rho {U with zRate := a} r ∧ population 26 T a r z x < 0

def ColourFits (x : Nat) (U : Terms) : Prop :=
  ∃ (T : TwentyFive.Colour.Offer) (rho : Nat), Colour.Valid 26 T rho U ∧
    T.square = 0 ∧ Colour.population 26 T U.zRate 0 x 326 78 < 0

variable {G : SimpleGraph (Fin 67)} {X : ∀ v, SharedRoot G v 13}
    {m : Fin 67 → Nat} {U : Terms} {x z : Nat} {r : TwentyFive.Requirement}

theorem Fits.use (ok : Fits x z U r)
    (F : Triple.Funds G X m U.raw U.clip) (low : z ≤ zTotal G) : Covered G X m x r U.tax := by
  obtain ⟨T,rho,a,valid,neg⟩ := ok
  exact ⟨{ U with zRate := a },T,rho,z,valid,rfl,F,fun _ => low,neg⟩

theorem ColourFits.use (ok : ColourFits x U)
    (F : Triple.Funds G X m U.raw U.clip) : ColourCovered G X m x := by
  obtain ⟨T,rho,valid,free,neg⟩ := ok
  exact ⟨U,T,rho,0,valid,free,F,fun _ => Nat.zero_le _,neg⟩

#print axioms Fits.use
#print axioms ColourFits.use
end Erdos151.Order67.G11.Extended
