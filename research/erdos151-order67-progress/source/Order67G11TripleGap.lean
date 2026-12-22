import Order67G11TripleAccount

/-! Bound the physical cost without first dropping the slack from
the clipped estimate. -/
namespace Erdos151.Order67.G11.Triple
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical
open Band
open TwentyFour (shift)
open TwentyFive (supplement_le surplus)
open Double (rates)

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (A : Finset (Fin 67)) (L : Band.System)

theorem gap (hd : ∀ y, G.degree y ≤ 13)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (v : Fin 67) (p : Rate) (a : Nat) (ha : flag A v = true → a ≤ p.extra)
    (mark : ∀ (g : Bool) {z u : Nat}, z ≤ 26 → u ≤ 13 →
      p.q.raw*(z : Int) + p.q.clipped*((z : Int)-2*u) ≤
        allowance p (flag A v) g + Int.ofNat (L.prices g z u)) :
    let d := G.degree v
    let b := bareDegree G v
    let t := highBareContacts G v
    let ell := (rates 26).raw d b t
    let f := flag A v
    p.q.raw*((rawSupply G X v : Int)-ell) +
      ((t : Int)*p.q.upperH + Int.ofNat (b-t)*p.q.upperL) +
      p.q.clipped*((clipped G X v : Int)-ell-debit G v) + Int.ofNat (a * surplus G A v) ≤
      rootQuote p.q 26 d b t ell +
      Int.ofNat (if f then (d-b-8)*p.extra else 0) +
      (∑ y ∈ univ.filter (Bare G v), mixedOwed p.q b (bareDegree G y) (highBareContacts G y)) +
      ∑ y ∈ markedNbrs G v, Int.ofNat (L.prices (flag A y) (markedPrice G X y v)
        (shift (bareDegree G y) (highBareContacts G y))) := by
  intro d b t ell f
  have marks := sum_le_sum (s := markedNbrs G v) (fun y _ =>
    mark (flag A y)
      (flag_price_le G X hd v y) (show shift (bareDegree G y) (highBareContacts G y) ≤ 13 from Nat.min_le_left _ _))
  have eq : (markedNbrs G v).card = G.degree v - bareDegree G v := by
    rw [original_partition,Nat.add_sub_cancel_left]
  simp only [allowance] at marks
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,eq] at marks
  have extra := Int.ofNat_le.mpr (supplement_le G A hA v p.extra a ha)
  simp only [d,b,t,ell,f,rawSupply,clipped,debit,rootQuote,mixedOwed,Int.ofNat_eq_natCast,
    Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sum] at marks extra ⊢
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib] at marks ⊢
  linarith only [marks,extra]

#print axioms gap
end Erdos151.Order67.G11.Triple
