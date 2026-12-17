import Order67G11TenColourPhysical
import Order67G11TenBalance
import Order67G11TenReserve
import Order67G11NineCoverage

/-! One schedule supplies all the local estimates for each actual
graph, including the bound on the signed hit term. -/
namespace Erdos151.Order67.G11.Ten
open Finset SimpleGraph G12 G11Core Generalisation12.Luna RootedColoring
open Extended (zTotal raw_funds)
open Frontier.Transfer (psi)
open scoped Classical

def Allowed (Z a c j : Nat) : Prop :=
  Eight.Ready Z a c false ∧
  (j = 0 ∨ (j = 1 ∧ a = 6 ∧ (c = 5 ∨ c = 6) ∧ Z < 23) ∨
    (j = 2 ∧ a = 6 ∧ c = 4 ∧ Z < 29))

def Fits (x z : Nat) (small : Bool) (a c j : Nat) (r : TwentyFive.Requirement) : Prop :=
  ∃ T rho zRate l h k p, Valid 26 T rho zRate r small a c j l h k p ∧
    population 26 T zRate r z x < 0

def ColourFits (x z a c j : Nat) (early : Bool) : Prop :=
  ∃ T rho zRate l h k, Colour.Valid 26 T rho zRate a c j l h k early ∧
    T.square = 0 ∧ T.width = Colour.factor early * Colour.unit T early ∧
    Colour.population 26 T zRate z early x < 0

def Covered (x Z : Nat) (s : Bool) (r : TwentyFive.Requirement) : Prop :=
  ∃ z a c j, Fits x z s a c j r ∧ z ≤ Z ∧ Allowed Z a c j

def ColourCovered (x Z : Nat) (early : Bool) : Prop :=
  ∃ z a c j, ColourFits x z a c j early ∧ z ≤ Z ∧ Allowed Z a c j

variable {x z Z a c j : Nat} {s early : Bool} {r : TwentyFive.Requirement}

theorem Fits.use (ok : Fits x z s a c j r) (h : z ≤ Z) (ready : Allowed Z a c j) :
    Covered x Z s r := ⟨_,_,_,_,ok,h,ready⟩

theorem ColourFits.use (ok : ColourFits x z a c j early) (h : z ≤ Z) (ready : Allowed Z a c j) :
    ColourCovered x Z early := ⟨_,_,_,_,ok,h,ready⟩

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (limit : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    (he : (Band.heavySet G).card = x)
    {m : Fin 67 → Nat} (C : Double.Conditions G X 26 m)
include h4 limit hc he C

set_option maxHeartbeats 580000

theorem Covered.stop (ok : Covered x (zTotal G) s r) (ne : (live G univ).Nonempty)
    (req : TwentyFive.Satisfied G X (Eight.assessment G (Seven.unrestricted r) (Nine.tax s)))
    (enough : r.target = Nine.reqHit9.target → Within G) : False := by
  subst x
  obtain ⟨z,a,c,j,⟨T,rho,zRate,l,h,k,p,valid,neg⟩,le,ready⟩ := ok
  obtain ⟨first,more⟩ := ready.1.bounds h4 limit hc
  have F := raw_funds G X h4 limit C (Eight.clipped G h4 limit first more)
  let P : Schedule := ⟨a,c,j,l,h,k⟩
  have paid := balanced G P r s p valid.off enough
  refine Eight.exclude (P:=plan P r s p) G X h4 limit hc F ne valid ?_ req le neg paid
  apply settle (P:=P) G X _ _ h4 limit hc valid.pairsOk ready.2 rfl
  intro v A f d b t
  refine Nat.add_le_add_left ?_ _
  unfold active
  split
  · next hv =>
    exact Nine.difference_paid G X h4 limit hc
      (base (s:=j) (a:=l) (h:=h) (k6:=k) (R:=T.rebate) valid.pairsOk)
      v (of_decide_eq_true hv.1) hv.2
  exact Nat.zero_le _

theorem ColourCovered.stop (ok : ColourCovered x (zTotal G) early)
    (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c)
    (bound : 3*(Colour.lower early + ∑ v, psi (G.degree v) (bareDegree G v)) ≤
      Colour.factor early * Flow.afterLeaves X) : False := by
  subst x
  obtain ⟨z,a,c,j,⟨T,rho,zRate,l,h,k,valid,free,width,neg⟩,le,ready⟩ := ok
  obtain ⟨first,more⟩ := ready.1.bounds h4 limit hc
  have F := raw_funds G X h4 limit C (Eight.clipped G h4 limit first more)
  exact Colour.exclude (P:=⟨a,c,j,l,h,k⟩) G X h4 limit hc F valid free width bound
    ready.2 le neg good

#print axioms Covered.stop
#print axioms ColourCovered.stop
end Erdos151.Order67.G11.Ten
