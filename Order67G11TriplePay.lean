import Order67G11TripleBounds
import Order67G11DoubleCorrection

/-! Pay the heavy correction, slack, reverse charges and the local
gain out of the two contact surpluses. A missed contact is charged
at its pure root before the global exchange. -/
namespace Erdos151.Order67.G11.Triple
open Finset SimpleGraph G12 Generalisation12.Luna
open Band
open Double (rates credit)
open scoped Classical

/-- An individual payment is available only after the clipped
floor, the marked deductions and any fixed improvement have been paid. -/
noncomputable def remainder (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (boost : Boost) (v : Fin 67) : Nat :=
  let d := G.degree v
  let b := bareDegree G v
  let t := highBareContacts G v
  if 9 ≤ b then clipped G X v - ((rates 26).raw d b t + boost d b t + debit G v) else 0

/-- The unspent raw, clipped and reverse payments at a low vertex. -/
noncomputable def lowReserve (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (p : Rate) (rho : Nat) (v : Fin 67) : Nat :=
  let ell := strongContactFloorAt 67 13 (G.degree v) (bareDegree G v)
  if 9 ≤ bareDegree G v then 0 else
    ((p.q.raw : Int)*((rawSupply G X v : Int)-ell) +
      (p.q.clipped : Int)*((clipped G X v : Int)-ell-debit G v) + Int.ofNat (rho * outgoing G v) -
      (Int.ofNat (p.q.clipped * lowSlack G v) + Int.ofNat (rho * incoming G v) +
        Int.ofNat (gain p rho (G.degree v) (bareDegree G v)))).toNat

theorem pay {rho : Nat} {m : Fin 67 → Nat} {extra boost : Boost}
    (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13) (L : Band.System)
    (F : Funds G X m extra boost) (hc : Erdos151.Order67.highCount G = 26)
    (v : Fin 67) (p : Rate) (hd : G.degree v ≤ 13)
    (fee : heavyFee L (bareDegree G v) ≤ p.q.raw)
    (hit : m v ≠ 0 → G.degree v = 10 ∧ bareDegree G v = 10 ∧ p.q.raw ≤ credit L)
    (price : 5 ≤ G.degree v - bareDegree G v → rho ≤ p.q.raw + p.q.clipped)
    (repair : CoversLow G X v) :
    let d := G.degree v
    let b := bareDegree G v
    let t := highBareContacts G v
    let ell := (rates 26).raw d b t
    (heavyFee L b : Int) * ((rawSupply G X v : Int) - strongContactFloorAt 67 13 d b) +
      saving L p d b + rawSaving L p b (extra d b t) + Int.ofNat (p.q.clipped * boost d b t) +
      Int.ofNat (p.q.clipped * lowSlack G v) + Int.ofNat (rho * incoming G v) +
      Int.ofNat (gain p rho d b) + Int.ofNat (p.q.clipped * remainder G X boost v) +
      Int.ofNat (lowReserve G X p rho v) ≤
      (p.q.raw : Int)*((rawSupply G X v : Int)-ell) +
        (p.q.clipped : Int)*((clipped G X v : Int)-ell-debit G v) +
        Int.ofNat (credit L * (4*m v)) + Int.ofNat (rho * outgoing G v) := by
  intro d b t ell
  change d ≤ 13 at hd
  by_cases hi : 9 ≤ b
  · have raw := pay_high L p d b t (m v) (rawSupply G X v) (extra d b t)
      fee (F.raw v hi) hit
    have bound := clip_paid G X F.base hc F.clip v
    have add : ell + boost d b t + debit G v + remainder G X boost v = clipped G X v := by
      unfold remainder
      dsimp only
      rw [if_pos hi]
      exact Nat.add_sub_of_le bound
    have clip := congrArg (fun n => (p.q.clipped : Int) * (n : Nat)) add
    have inc : incoming G v = 0 := if_neg (show ¬5 ≤ d-b by omega)
    have out : outgoing G v = 0 := if_neg (show ¬b < 6 by omega)
    have sl : lowSlack G v = 0 := if_neg (show ¬b < 6 by omega)
    have g : gain p rho d b = 0 := if_neg (by omega)
    rw [show lowReserve G X p rho v = 0 from if_pos hi]
    simp only [inc,out,sl,g,mul_zero,Int.ofNat_eq_natCast,Nat.cast_zero,Nat.cast_mul,Nat.cast_add,
      add_zero,ell,d,b,t] at raw clip ⊢
    linarith only [raw,clip]
  have zero : m v = 0 := by
    by_contra h
    exact hi (by rw [show b = 10 from (hit h).2.1]; decide)
  have z : boost d b t = 0 := by
    by_contra h
    exact hi (F.clip v h).1
  have g : gain p rho d b ≤ gainAt p.q.raw p.q.clipped rho := by
    unfold gain; split <;> omega
  have bound : incoming G v ≠ 0 ∨ gain p rho d b ≠ 0 → rho ≤ p.q.raw + p.q.clipped := by
    intro h
    apply price
    rcases h with i|a
    · by_contra no
      exact i (if_neg no)
    · have e : d = 13 ∧ b < 6 := by
        by_contra no
        exact a (if_neg no)
      change 5 ≤ d-b
      omega
  have paid := pay_low _ _ _ _ _ _ _ _ _ (outgoing G v) _
    repair.raw repair.clip bound g (fun h => by
      have e : d = 13 ∧ b < 6 := by
        by_contra no
        exact h (if_neg no)
      exact repair.choice e.1 e.2)
  have floor : ell = strongContactFloorAt 67 13 (G.degree v) (bareDegree G v) := by
    unfold ell rates TwentyFive.Budget.raw
    rw [if_neg (by decide),if_neg (by omega)]
  have free : heavyFee L b = 0 := if_neg (by omega)
  have save : saving L p d b = 0 := if_neg (by omega)
  have rest : remainder G X boost v = 0 := if_neg hi
  rw [zero,z,rest,show extra d b t = 0 from F.small v (by omega),save,floor,free]
  dsimp only [lowReserve]
  rw [if_neg hi]
  simp only [rawSaving,mul_zero,Int.ofNat_eq_natCast,Nat.cast_zero,zero_mul,zero_add,add_zero,d,b]
    at paid ⊢
  omega

#print axioms pay
end Erdos151.Order67.G11.Triple
