import Order67G11TriplePay

/-! Relate the raw fee to the global heavy-vertex bound, using the
actual number of heavy bare neighbours at this root. -/
namespace Erdos151.Order67.G11.Triple
open Finset SimpleGraph G12 Generalisation12.Luna
open Erdos151.Order67.G11.Pure Band
open Double (rates credit)
open scoped Classical

variable {m : Fin 67 → Nat} {extra boost : Boost} {rho : Nat}
    (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (A : Finset (Fin 67)) (L : Band.System)
    (F : Funds G X m extra boost) (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
include F hA

theorem correction (hc : Erdos151.Order67.highCount G = 26) (v : Fin 67) (hd : G.degree v ≤ 13)
    (fee : heavyFee L (bareDegree G v) ≤ (paidRate G A L v).q.raw)
    (price : 5 ≤ G.degree v - bareDegree G v →
      rho ≤ (paidRate G A L v).q.raw + (paidRate G A L v).q.clipped)
    (repair : CoversLow G X v) :
    let d := G.degree v
    let b := bareDegree G v
    let t := highBareContacts G v
    let r := bareInto G (heavySet G) v
    let p := paidRate G A L v
    let ell := (rates 26).raw d b t
    L.mu * Band.rawCorrection G X v + Int.ofNat r*(p.upperX-p.q.upperH) +
      Int.ofNat (p.q.clipped * lowSlack G v) + Int.ofNat (rho * incoming G v) +
      Int.ofNat (p.q.clipped * remainder G X boost v) +
      Int.ofNat (lowReserve G X p rho v) ≤
      p.q.raw*((rawSupply G X v : Int)-ell) + p.q.clipped*((clipped G X v : Int)-ell-debit G v) +
        coverChange L p b t + Int.ofNat (credit L * (4 * m v)) + Int.ofNat (rho * outgoing G v) -
        saving L p d b - Int.ofNat (gain p rho d b) -
        rawSaving L p b (extra d b t) - Int.ofNat (p.q.clipped * boost d b t) := by
  intro d b t r p ell
  have use := pay G X L F hc v p hd fee (Double.at_ten G X A L F.base hA v) price repair
  have ch := changeAt_le L p b (heavy_count_le G v)
  have hv : v ∈ heavySet G ↔ 11 ≤ b := by simp [heavySet,b]
  simp only [Band.rawCorrection,changeAt,heavyFee,hv] at ch use ⊢
  dsimp only [ell,d,b,t,r] at ch use ⊢
  by_cases h : 11 ≤ bareDegree G v <;>
    simp only [h,if_true,if_false,Int.ofNat_eq_natCast,Nat.cast_zero] at use ch ⊢ <;>
    linarith only [use,ch]

#print axioms correction
end Erdos151.Order67.G11.Triple
