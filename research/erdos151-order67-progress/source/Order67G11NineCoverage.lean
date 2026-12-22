import Order67G11NineScan
import Order67G11EightCoverage

/-! The live-set indicator in the arithmetic is evaluated at the
same set as the critical-core charge. -/
namespace Erdos151.Order67.G11.Nine
open Finset SimpleGraph G12 G11Core Generalisation12.Luna
open Extended (zTotal raw_funds)
open Eight (Ready)
open scoped Classical

def Fits (x z : Nat) (small : Bool) (a c : Nat) (u : Bool) (r : TwentyFive.Requirement) : Prop :=
  ∃ T rho zRate l h, Valid 26 T rho zRate r small a c u l h ∧ population 26 T zRate r z x < 0

def Covered (x Z : Nat) (s : Bool) (r : TwentyFive.Requirement) : Prop :=
  ∃ z a c u, Fits x z s a c u r ∧ z ≤ Z ∧ Ready Z a c u

variable {x z Z a c : Nat} {s u : Bool} {r : TwentyFive.Requirement}

theorem Fits.use (ok : Fits x z s a c u r) (h : z ≤ Z) (ready : Ready Z a c u) :
    Covered x Z s r := ⟨_,_,_,_,ok,h,ready⟩

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (limit : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
include h4 limit hc

theorem difference_paid {L : Band.System} {R : Pure.Rebate} {rho : Nat}
    (ok : Triple.checkPairs L R rho = true)
    (v) (av : v ∈ live G univ) (d : G.degree v = 13) :
    let p := Pure.paidRate G (live G univ) L v
    Triple.difference p rho ≤ Triple.lowReserve G X p rho v := by
  have hd (y : Fin 67) : G.degree y ≤ 13 := by
    simpa using limit _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)
  have b := live_low hd av
  have t := highBareContacts_le G v
  have fee := (Triple.caps ok (flag (live G univ) v) (hd v) (by omega) t).2.2.2 (by omega)
  exact Triple.low_paid G X h4 limit hc v b d _ _ fee

theorem Covered.stop (he : (Band.heavySet G).card = x)
    {m : Fin 67 → Nat} (C : Double.Conditions G X 26 m)
    (ok : Covered x (zTotal G) s r) (ne : (live G univ).Nonempty)
    (req : TwentyFive.Satisfied G X (Eight.assessment G (Seven.unrestricted r) (tax s))) : False := by
  subst x
  obtain ⟨z,a,c,u,⟨T,rho,zRate,l,h,valid,neg⟩,le,ready⟩ := ok
  obtain ⟨first,more⟩ := ready.bounds h4 limit hc
  have F := raw_funds G X h4 limit C (Eight.clipped G h4 limit first more)
  let P : Eight.Schedule := ⟨s,a,c,u,l,h⟩
  refine Eight.exclude (P:=plan P) G X h4 limit hc F ne valid ?_ req le neg (by simp [Eight.Balanced,plan,Eight.plan])
  apply Eight.settle (P:=P) G X _ _ h4 limit hc valid.pairsOk ready.2.2 rfl
  intro v A f d b t
  refine Nat.add_le_add_left ?_ _
  unfold active
  split
  · next hv =>
    exact difference_paid G X h4 limit hc (Eight.base (a:=l) (h:=h) (R:=T.rebate) valid.pairsOk)
      v (of_decide_eq_true hv.1) hv.2.1
  exact Nat.zero_le _

#print axioms Covered.stop
end Erdos151.Order67.G11.Nine
