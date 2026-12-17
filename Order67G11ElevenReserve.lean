import Order67G11ElevenPaired
import Order67G11EightReserve

/-! The pure-root charge and the extra low-root margin are
paid from disjoint terms of the same comparison. -/
namespace Erdos151.Order67.G11.Eleven
open Finset SimpleGraph G12 Generalisation12.Luna Erdos151.Order67.G11.Pure G11Core
open Eight (Plan Settled clip)
open scoped Classical

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (L : Band.System) (R : Rebate) {rho : Nat}

theorem settle {P : Schedule} {U : Plan}
    (h4 : G.CliqueFree 4) (limit : ∀ S, Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    (ok : Eleven.checkPairs L R rho P.stage P.lam4 P.lam5 P.lam6 P.limitRate = true)
    (short : Ready G P)
    (allRich : P.limitRate ≠ 0 → ∀ v, flag (live G univ) v = true → G.degree v = 13 →
      bareDegree G v = 5 → highBareContacts G v = 3 →
      3 ≤ (univ.filter (Erdos151.Order67.G11.Frontier.Transfer.Third.rich G v)).card)
    (boost : U.boost = clip P.cut126 P.cut128)
    (low : ∀ v, let A := live G univ
        let f := flag A v
        let d := G.degree v
        let b := bareDegree G v
        let t := highBareContacts G v
        U.bonus L rho f d b t ≤ P.bonus L f d b t + Triple.lowReserve G X (paidRate G A L v) rho v) :
    Settled G X L R U rho := by
  refine ⟨Eleven.base ok,?_⟩
  have earned := paired_sum G X (live G univ) L R h4 limit hc ok short allRich
  have gain := sum_le_sum (s:=univ) fun v _ => Int.ofNat_le.mpr (low v)
  simp only [boost,Int.ofNat_eq_natCast,Nat.cast_add,sum_add_distrib] at gain earned ⊢
  omega

#print axioms settle
end Erdos151.Order67.G11.Eleven
