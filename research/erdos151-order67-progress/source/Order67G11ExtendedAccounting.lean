import Order67G11ExtendedScan
import Order67G11TripleSigned
import Order67G11DoublePhysical

/-! A deletion inequality can charge a nonnegative amount at each
bare degree. Increase its required total by exactly the sum charged
on this graph. The term for low vertices uses a separate lower bound. -/
namespace Erdos151.Order67.G11.Extended
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open scoped Classical

variable (G : SimpleGraph (Fin 67))

noncomputable def zTotal : Nat :=
  ∑ v, deficit (G.degree v) (bareDegree G v) (highBareContacts G v)

theorem zTotal_eq : zTotal G =
    ∑ v ∈ univ.filter (fun v => bareDegree G v < 6), (G.degree v - 10 - highBareContacts G v) := by
  simp only [zTotal,deficit,sum_filter]

noncomputable def raised (r : TwentyFive.Requirement) (tax : Nat → Nat → Nat) : TwentyFive.Requirement :=
  { r with target := r.target + ∑ v, tax (G.degree v) (bareDegree G v) }

theorem raised_zero (r : TwentyFive.Requirement) : raised G r (fun _ _ => 0) = r := by
  simp [raised]

theorem paid {U : Terms} {zFloor : Nat} (h : U.zRate ≠ 0 → zFloor ≤ zTotal G) :
    Int.ofNat (U.zRate * zFloor) ≤
      ∑ v, Int.ofNat (U.zRate * deficit (G.degree v) (bareDegree G v) (highBareContacts G v)) := by
  by_cases e : U.zRate = 0
  · simp [e]
  simp only [Int.ofNat_eq_natCast,← Nat.cast_sum,← mul_sum]
  exact Int.ofNat_le.mpr (Nat.mul_le_mul_left _ (h e))

theorem adjust_eq (L : Band.System) (R : Pure.Rebate) (rho : Nat) (U : Terms)
    (scale : Nat) (f : Bool) (d b t : Nat) :
    adjust 26 L R rho U scale f d b t =
      Triple.net L R rho U.raw U.clip f d b t +
      Int.ofNat (U.zRate * deficit d b t) - Int.ofNat (scale * U.tax d b) := rfl

theorem total (L : Band.System) (R : Pure.Rebate) (rho : Nat) (U : Terms)
    (scale : Nat) (A : Finset (Fin 67)) (base : Fin 67 → Int) (zFloor : Nat)
    (z : U.zRate ≠ 0 → zFloor ≤ zTotal G) :
    (∑ v, (base v + Triple.net L R rho U.raw U.clip (flag A v) (G.degree v)
      (bareDegree G v) (highBareContacts G v))) + Int.ofNat (U.zRate * zFloor) -
      (scale : Int) * ((∑ v, U.tax (G.degree v) (bareDegree G v) : Nat) : Int) ≤
    ∑ v, (base v + adjust 26 L R rho U scale (flag A v) (G.degree v)
      (bareDegree G v) (highBareContacts G v)) := by
  have h := paid G (U:=U) z
  have tax : (∑ v, Int.ofNat (scale * U.tax (G.degree v) (bareDegree G v))) =
      (scale : Int) * ((∑ v, U.tax (G.degree v) (bareDegree G v) : Nat) : Int) := by
    simp only [Int.ofNat_eq_natCast,← Nat.cast_sum,← mul_sum,Nat.cast_mul]
  simp only [adjust_eq,sum_add_distrib,sum_sub_distrib,tax]
  omega

#print axioms total
end Erdos151.Order67.G11.Extended
