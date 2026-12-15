import Order67G11FrontierReduction
import Order67G11FrontierContact
import Order67G11TwentyFiveColourPhysical

/-! A single family of retained sets supplies both the comparison
with a coloured graph and the bound in the absence of a colouring.
The counts are those of the original graph throughout. -/
namespace Erdos151.Order67.G11.Frontier
open Finset SimpleGraph RootedColoring Generalisation12.Luna G11Core
open TwentyFive (reqW0 reqNO0 reqM0 reqN0 reqL0 reqE0)
open scoped Classical

def requirements := [reqW0, reqNO0, reqM0, reqN0, reqL0, reqE0]

def Covered (K : TwentyFive.Budget) (x : Nat) (r : TwentyFive.Requirement) : Prop :=
  ∃ T, TwentyFive.Valid T r K ∧ TwentyFive.population T r x K < 0

def ColourCovered (K : TwentyFive.Budget) (x : Nat) : Prop :=
  ∃ T, TwentyFive.Colour.Valid T K ∧ T.square = 0 ∧
    TwentyFive.Colour.population T x 326 78 K < 0

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (K : TwentyFive.Budget) (hc : Erdos151.Order67.highCount G = K.highs)
    (lower : Meets G K) (limits : ∀ v, G.degree v + bareDegree G v ≤ K.width)
    (colour : ColourCovered K (Band.heavySet G).card)
include X h4 cap hc lower limits colour

theorem marked_noncolourable :
    ¬ ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c := by
  intro good
  obtain ⟨T,ok,free,neg⟩ := colour
  obtain ⟨E,fit⟩ := TwentyFive.Colour.comparison G X h4 cap good
  have lo := TwentyFive.Colour.lower (K:=K) G X T h4 cap hc lower ok good fit
  have hi := TwentyFive.Colour.upper (K:=K) G X T h4 cap hc lower ok limits
  have width := mul_le_mul_of_nonneg_left
    (show 12*(326 : Int) ≤ 12*(E : Int) by have := fit.lower; omega) (Int.natCast_nonneg T.width)
  unfold TwentyFive.Colour.population at neg
  rw [free] at lo neg
  omega

theorem exclude_of_coverage (hmin : 25 ≤ K.highs)
    (total : K.highs + 13 * (Band.heavySet G).card ≤ 53)
    (cover : ∀ r ∈ requirements, Covered K (Band.heavySet G).card r) : False := by
  have no := marked_noncolourable G X h4 cap K hc lower limits colour
  obtain ⟨Q,c⟩ := exists_critical G h4 no
  obtain ⟨v,hv,_⟩ := c.large
  have ne : (live G univ).Nonempty := ⟨v,c.live (subset_univ _) hv⟩
  obtain ⟨r,hr,req⟩ := one_requirement G X h4 cap (by omega) ne (by omega)
  obtain ⟨T,valid,neg⟩ := cover r hr
  exact TwentyFive.exclude (K:=K) G X h4 cap hc lower ne valid limits req neg

#print axioms marked_noncolourable
#print axioms exclude_of_coverage
end Erdos151.Order67.G11.Frontier
