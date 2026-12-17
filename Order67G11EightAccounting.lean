import Order67G11EightScan
import Order67G11EightPaired
import Order67G11ExtendedPhysical

/-! Include the actual live-set charge in the raised target
and use the same set in the sum of all local payments. -/
namespace Erdos151.Order67.G11.Eight
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open Extended (zTotal deficit)
open scoped Classical

variable (G : SimpleGraph (Fin 67))

noncomputable def assess (tax : Tax) : Nat :=
  ∑ v, tax (flag (live G univ) v) (G.degree v) (bareDegree G v) (highBareContacts G v)

noncomputable def assessment (r : TwentyFive.Requirement) (tax : Tax) : TwentyFive.Requirement :=
  {r with target := r.target + assess G tax}

noncomputable def amount (small : Bool) : Nat := assess G (levy small)

noncomputable def raised (r : TwentyFive.Requirement) (small : Bool) : TwentyFive.Requirement :=
  {r with target := r.target + amount G small}

theorem raised_zero (r : TwentyFive.Requirement) : raised G r false = r := by
  simp [raised,amount,assess,levy]

def net (T : TwentyFive.Offer) (rho : Nat) (P : Plan) (f : Bool) (d b t : Nat) :=
  Triple.net T.base.L T.rebate rho Extended.rawPlus P.boost f d b t -
    Int.ofNat (P.bonus T.base.L rho f d b t)

theorem adjust_eq (T : TwentyFive.Offer) (rho zRate : Nat) (P : Plan) (f : Bool) (d b t : Nat) :
    adjust 26 T rho zRate P f d b t = net T rho P f d b t +
      Int.ofNat (zRate * deficit d b t) - Int.ofNat (T.scale * P.tax f d b t) +
      P.transfer f d b t := rfl

def Balanced (P : Plan) : Prop :=
  0 ≤ ∑ v, P.transfer (flag (live G univ) v) (G.degree v) (bareDegree G v) (highBareContacts G v)

theorem total (T : TwentyFive.Offer) (rho zRate : Nat) (P : Plan)
    (base : Fin 67 → Int) (zFloor : Nat) (z : zFloor ≤ zTotal G) (balanced : Balanced G P) :
    let A := live G univ
    (∑ v, (base v + net T rho P (flag A v) (G.degree v)
      (bareDegree G v) (highBareContacts G v))) + Int.ofNat (zRate * zFloor) -
      (T.scale : Int) * (assess G P.tax : Int) ≤
    ∑ v, (base v + adjust 26 T rho zRate P (flag A v) (G.degree v)
      (bareDegree G v) (highBareContacts G v)) := by
  intro A
  have h : Int.ofNat (zRate * zFloor) ≤
      ∑ v, Int.ofNat (zRate * deficit (G.degree v) (bareDegree G v) (highBareContacts G v)) := by
    simp only [Int.ofNat_eq_natCast,← Nat.cast_sum,← mul_sum]
    exact Int.ofNat_le.mpr (Nat.mul_le_mul_left _ z)
  have tax : (∑ v, Int.ofNat (T.scale * P.tax (flag A v) (G.degree v)
      (bareDegree G v) (highBareContacts G v))) = (T.scale : Int) * (assess G P.tax : Int) := by
    simp only [Int.ofNat_eq_natCast,← Nat.cast_sum,← mul_sum,Nat.cast_mul,assess,A]
  change 0 ≤ ∑ v, P.transfer (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v) at balanced
  simp only [adjust_eq,sum_add_distrib,sum_sub_distrib,tax]
  omega

#print axioms total
end Erdos151.Order67.G11.Eight
