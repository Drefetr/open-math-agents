import Order67G11SevenColourPhysical
import Order67G11SevenScan
import Order67G11ExtendedFits
import Order67G11FrontierReduction

/-! The large-excess bounds use the weight comparison alone. Setting
the odd cap to zero also demands a zero price in all local checks. -/
namespace Erdos151.Order67.G11.Seven
open SimpleGraph Finset G11Core Generalisation12.Luna RootedColoring
open Extended (Covered raised zTotal)
open Frontier.Transfer (psi)
open scoped Classical

def Fits (x z : Nat) (small : Bool) (a c : Nat) (r : TwentyFive.Requirement) : Prop :=
  Extended.Fits x z (terms 0 small a c) (unrestricted r)

def ColourFits (x : Nat) : Prop :=
  ∃ (T : TwentyFive.Colour.Offer) (rho zRate : Nat),
    Colour.Valid 26 T rho zRate 0 0 ∧ T.square = 0 ∧ T.width = 10 * Colour.unit T ∧
    Colour.population 26 T zRate 0 x < 0

variable {G : SimpleGraph (Fin 67)} {X : ∀ v, SharedRoot G v 13}
    {m : Fin 67 → Nat} {x z a c : Nat} {r : TwentyFive.Requirement}

theorem Fits.use {small : Bool} (ok : Fits x z small a c r)
    (F : Triple.Funds G X m Extended.rawPlus (clip a c)) (low : z ≤ zTotal G) :
    Covered G X m x (unrestricted r) (if small then levy else fun _ _ => 0) :=
  Extended.Fits.use ok F low

theorem ColourFits.use (ok : ColourFits x)
    (h4 : G.CliqueFree 4) (cap : ∀ S, Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (he : (Band.heavySet G).card = x)
    (F : Triple.Funds G X m Extended.rawPlus (clip 0 0))
    (bound : (∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) →
      3*(12895 + ∑ v, psi (G.degree v) (bareDegree G v)) ≤ 10*Flow.afterLeaves X) :
    ¬ ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c := by
  subst x
  obtain ⟨T,rho,zRate,valid,free,width,neg⟩ := ok
  exact Colour.exclude G X h4 cap hc F valid free width bound (fun _ => Nat.zero_le _) neg

theorem exclude (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    (he : (Band.heavySet G).card = x)
    (no : ¬ ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c)
    (r : TwentyFive.Requirement) (tax : Nat → Nat → Nat)
    (small : (live G univ).Nonempty → poolExcess G ≤ 15 → TwentyFive.Satisfied G X (raised G r tax))
    (first : Covered G X m x r tax)
    (rest : ∀ s ∈ Extended.large, Covered G X m x (unrestricted s) (fun _ _ => 0)) : False := by
  subst x
  obtain ⟨Q,c⟩ := exists_critical G h4 no
  obtain ⟨v,hv,_⟩ := c.large
  have ne : (live G univ).Nonempty := ⟨v,c.live (subset_univ _) hv⟩
  have stop (s t) (h : Covered G X m (Band.heavySet G).card s t)
      (req : TwentyFive.Satisfied G X (raised G s t)) : False := by
    obtain ⟨W,S,_,_,valid,rfl,ready,due,bad⟩ := h
    exact Extended.exclude G X h4 cap hc ready ne valid req due bad
  by_cases tiny : poolExcess G ≤ 15
  · exact stop _ _ first (small ne tiny)
  obtain ⟨s,hs,req⟩ := Frontier.large_requirement_rows G X h4 cap (by omega) ne (by omega)
  apply stop _ _ (rest s hs)
  rw [Extended.raised_zero]
  refine ⟨req,?_,?_,?_⟩ <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hs <;>
    rcases hs with rfl|rfl|rfl|rfl <;> simp [unrestricted,TwentyFive.reqM0,
      TwentyFive.reqN0,TwentyFive.reqL0,TwentyFive.reqE0]

#print axioms exclude
end Erdos151.Order67.G11.Seven
