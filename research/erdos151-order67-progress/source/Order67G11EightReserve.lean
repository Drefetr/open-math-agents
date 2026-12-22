import Order67G11EightAccounting

/-! After summation, pair prices and the unused contact margins
must together cover every additional local payment. -/
namespace Erdos151.Order67.G11.Eight
open Finset SimpleGraph G12 Generalisation12.Luna Erdos151.Order67.G11.Pure G11Core
open Triple (remainder rebate)
open scoped Classical

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (L : Band.System) (R : Rebate) {rho : Nat}

def Settled (U : Plan) (rho : Nat) : Prop :=
  let A := live G univ
  Triple.checkPairs L R rho = true ∧
    (∑ v, ∑ y ∈ univ.filter (Bare G v),
      Band.rateOwed L (flag A v) (paidRate G A L v) (bareDegree G v)
        (bareDegree G y) (highBareContacts G y)) +
    (∑ v, ∑ y ∈ univ.filter (Bare G v),
      Int.ofNat (2*rebate G R v*(G.degree y-highBareContacts G y))) +
    (∑ v, Int.ofNat (U.bonus L rho (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v))) ≤
    (∑ v, ∑ y ∈ univ.filter (Bare G v), Band.price (paidRate G A L v) (bareDegree G y)) +
    (∑ v, Int.ofNat ((paidRate G A L v).q.clipped * remainder G X U.boost v)) +
    ∑ v, Int.ofNat (Triple.lowReserve G X (paidRate G A L v) rho v)

theorem settle {P : Schedule} {U : Plan}
    (h4 : G.CliqueFree 4) (limit : ∀ S, Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    (ok : Eight.checkPairs L R rho P.lam4 P.lam5 = true)
    (short : P.use130 → Extended.zTotal G < 23)
    (boost : U.boost = clip P.cut126 P.cut128)
    (low : ∀ v, let A := live G univ
        let f := flag A v
        let d := G.degree v
        let b := bareDegree G v
        let t := highBareContacts G v
        U.bonus L rho f d b t ≤ P.bonus L f d b t + Triple.lowReserve G X (paidRate G A L v) rho v) :
    Settled G X L R U rho := by
  refine ⟨Eight.base ok,?_⟩
  have earned := paired_sum G X (live G univ) L R h4 limit hc ok short
  have gain := sum_le_sum (s:=univ) fun v _ => Int.ofNat_le.mpr (low v)
  simp only [boost,Int.ofNat_eq_natCast,Nat.cast_add,sum_add_distrib] at gain earned ⊢
  omega

#print axioms settle
end Erdos151.Order67.G11.Eight
