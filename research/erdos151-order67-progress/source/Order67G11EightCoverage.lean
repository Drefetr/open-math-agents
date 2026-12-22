import Order67G11EightRanges
import Order67G11EightPhysical
import Order67G11SevenCoverage
import Order67G11ExtendedRaw

/-! The same physical choice of links suffices for any certificate
whose range contains the observed deficit sum. -/
namespace Erdos151.Order67.G11.Eight
open Finset SimpleGraph G12 G11Core Generalisation12.Luna RootedColoring
open Extended (zTotal raw_funds)
open Frontier.Transfer (psi)
open scoped Classical

def Fits (x z : Nat) (small : Bool) (a c : Nat) (u : Bool) (r : TwentyFive.Requirement) : Prop :=
  ∃ T rho zRate l h, Valid 26 T rho zRate r small a c u l h ∧ population 26 T zRate r z x < 0

def ColourFits (x z a c : Nat) : Prop :=
  ∃ (T : TwentyFive.Colour.Offer) (rho zRate : Nat),
    Seven.Colour.Valid 26 T rho zRate a c ∧ T.square = 0 ∧ T.width = 10 * Seven.Colour.unit T ∧
    Seven.Colour.population 26 T zRate z x < 0

def Covered (x Z : Nat) (s : Bool) (r : TwentyFive.Requirement) : Prop :=
  ∃ z a c u, Fits x z s a c u r ∧ z ≤ Z ∧ Ready Z a c u

def ColourCovered (x Z : Nat) : Prop :=
  ∃ z a c, ColourFits x z a c ∧ z ≤ Z ∧ Ready Z a c false

variable {x z Z a c : Nat} {s u : Bool} {r : TwentyFive.Requirement}

theorem Fits.use (ok : Fits x z s a c u r) (h : z ≤ Z) (ready : Ready Z a c u) :
    Covered x Z s r := ⟨_,_,_,_,ok,h,ready⟩

theorem ColourFits.use (ok : ColourFits x z a c) (h : z ≤ Z) (ready : Ready Z a c false) :
    ColourCovered x Z := ⟨_,_,_,ok,h,ready⟩

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (limit : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    (he : (Band.heavySet G).card = x)
    {m : Fin 67 → Nat} (C : Double.Conditions G X 26 m)
include h4 limit hc he C

theorem Covered.stop (ok : Covered x (zTotal G) s r) (ne : (live G univ).Nonempty)
    (req : TwentyFive.Satisfied G X (raised G (Seven.unrestricted r) s)) : False := by
  subst x
  obtain ⟨z,a,c,u,⟨T,rho,zRate,l,h,valid,neg⟩,le,ready⟩ := ok
  obtain ⟨first,more⟩ := ready.bounds h4 limit hc
  have F := raw_funds G X h4 limit C (clipped G h4 limit first more)
  let P : Schedule := ⟨s,a,c,u,l,h⟩
  refine exclude (P:=plan P) G X h4 limit hc F ne valid ?_ req le neg (by simp [Balanced,plan])
  exact settle (P:=P) G X _ _ h4 limit hc valid.pairsOk ready.2.2 rfl
    (fun v => Nat.le_add_right _ _)

theorem ColourCovered.stop (ok : ColourCovered x (zTotal G))
    (book : (∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) →
      3*(12895 + ∑ v, psi (G.degree v) (bareDegree G v)) ≤ 10*Flow.afterLeaves X) :
    ¬ ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c := by
  subst x
  obtain ⟨z,a,c,⟨T,rho,zRate,valid,free,width,neg⟩,le,ready⟩ := ok
  obtain ⟨first,more⟩ := ready.bounds h4 limit hc
  have F := raw_funds G X h4 limit C (Seven.clipped G h4 limit first more)
  exact Seven.Colour.exclude G X h4 limit hc F valid free width book (fun _ => le) neg

#print axioms Covered.stop
#print axioms ColourCovered.stop
end Erdos151.Order67.G11.Eight
