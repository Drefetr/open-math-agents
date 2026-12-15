import Order67G11TwentyFiveLedgerSlack
import Order67G11TwentyFiveOutside
import Order67G11TwentyFourClip

/-! The clipped bound at a high vertex uses its unused allowance there.
At a low vertex the same allowance remains available for rebates. -/
namespace Erdos151.Order67.G11.TwentyFive.Clip
open Finset SimpleGraph G12 Generalisation12.Luna Erdos151.Order67.G11.Pure
open scoped Classical
open Band
open TwentyFour (shift)

variable {K : Budget} (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (A : Finset (Fin 67)) (L : Band.System)

theorem spend (v : Fin 67) (hL : K.raw (G.degree v) (bareDegree G v) (highBareContacts G v) ≤
      (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) ∧
      K.clip (G.degree v) (bareDegree G v) (highBareContacts G v) ≤
      (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) + clipSlack G v) :
    let d := G.degree v
    let b := bareDegree G v
    let t := highBareContacts G v
    K.raw d b t + (K.clip d b t - K.raw d b t) + lowSlack G v ≤
      (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) +
      ∑ x ∈ outsiderSet G v ∩ highSet G, (4 - contactLambda2 G v x) := by
  dsimp only
  change _ ≤ _ + clipSlack G v
  unfold lowSlack
  split
  · next lo =>
    rw [K.low_eq lo]
    omega
  · omega

theorem gap (hd : ∀ y, G.degree y ≤ 13) (hc : Erdos151.Order67.highCount G ≤ K.highs)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (v : Fin 67) (p : Rate) (a : Nat) (ha : flag A v = true → a ≤ p.extra)
    (mark : ∀ (g : Bool) {z u : Nat}, z ≤ 26 → u ≤ 13 →
      p.q.raw*(z : Int) + p.q.clipped*((z : Int)-2*u) ≤
        allowance p (flag A v) g + Int.ofNat (L.prices g z u))
    (hpay :
    let d := G.degree v
    let b := bareDegree G v
    let t := highBareContacts G v
    K.raw d b t + (K.clip d b t - K.raw d b t) + lowSlack G v ≤
      (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) +
      ∑ x ∈ outsiderSet G v ∩ highSet G, (4 - contactLambda2 G v x)) :
    let d := G.degree v
    let b := bareDegree G v
    let t := highBareContacts G v
    let ell := K.raw d b t
    let f := flag A v
    p.q.raw*((rawSupply G X v : Int)-ell) +
      ((t : Int)*p.q.upperH + Int.ofNat (b-t)*p.q.upperL) +
      Int.ofNat (p.q.clipped * lowSlack G v) + Int.ofNat (a * surplus G A v) ≤
      rootQuote p.q K.highs d b t ell - Int.ofNat (p.q.clipped * (K.clip d b t - ell)) +
      Int.ofNat (if f then (d-b-8)*p.extra else 0) +
      (∑ y ∈ univ.filter (Bare G v), mixedOwed p.q b (bareDegree G y) (highBareContacts G y)) +
      ∑ y ∈ markedNbrs G v, Int.ofNat (L.prices (flag A y) (markedPrice G X y v)
        (shift (bareDegree G y) (highBareContacts G y))) := by
  intro d b t ell f
  have clip := Int.ofNat_le.mpr (Nat.mul_le_mul_left p.q.clipped
    ((Nat.add_le_add_right hpay _).trans (TwentyFour.Clip.mixed_clipped_remaining G X hc v)))
  have marks := sum_le_sum (s := markedNbrs G v) (fun y _ =>
    mark (flag A y)
      (flag_price_le G X hd v y) (show shift (bareDegree G y) (highBareContacts G y) ≤ 13 from Nat.min_le_left _ _))
  have eq : (markedNbrs G v).card = G.degree v - bareDegree G v := by
    rw [original_partition,Nat.add_sub_cancel_left]
  simp only [allowance] at marks
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,eq] at marks
  have extra := Int.ofNat_le.mpr (supplement_le G A hA v p.extra a ha)
  simp only [d,b,t,ell,f,rawSupply,rootQuote,mixedOwed,Int.ofNat_eq_natCast,
    Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sum] at clip marks extra ⊢
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib] at clip marks ⊢
  linarith only [clip,marks,extra]


theorem correction (priced : K.priceGuard L = 0) (v : Fin 67) (p : Rate)
    (fee : heavyFee L (bareDegree G v) ≤ p.q.raw)
    (hL : K.raw (G.degree v) (bareDegree G v) (highBareContacts G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x) :
    let d := G.degree v
    let b := bareDegree G v
    let t := highBareContacts G v
    let r := bareInto G (heavySet G) v
    let ell := K.raw d b t
    L.mu * TwentyFour.rawCorrection G X v + Int.ofNat r*(p.upperX-p.q.upperH) ≤
      p.q.raw*((rawSupply G X v : Int)-ell) + coverChange L p b t := by
  intro d b t r ell
  change heavyFee L b ≤ p.q.raw at fee
  have gap : (0 : Int) ≤ (rawSupply G X v : Int)-ell :=
    sub_nonneg.mpr (Int.ofNat_le.mpr (hL.trans (mixed_raw G X v)))
  have use := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr fee) gap
  have ch := changeAt_le L p b (heavy_count_le G v)
  by_cases zero : L.mu = 0
  · have nonneg := mul_nonneg (Int.natCast_nonneg p.q.raw) gap
    simp only [changeAt,zero,Nat.cast_zero,zero_mul,add_zero,zero_add,Int.ofNat_eq_natCast,r] at ch ⊢
    exact ch.trans (le_add_of_nonneg_left nonneg)
  have full := K.full_of_price priced zero
  have hv : v ∈ heavySet G ↔ 11 ≤ b := by simp [heavySet,b]
  simp only [TwentyFour.rawCorrection,changeAt,heavyFee,hv] at ch use ⊢
  by_cases h : 11 ≤ b
  · have eq : ell = TwentyFour.floor (G.degree v) (bareDegree G v) := by
      unfold ell Budget.raw
      rw [if_pos full]
      unfold floor
      rw [if_neg (by omega)]
    simp only [h,eq,if_true,Int.ofNat_eq_natCast,Nat.cast_add] at use ch ⊢
    dsimp only [r] at use ch ⊢
    linarith only [use,ch]
  · simp only [h,if_false,Int.ofNat_eq_natCast,Nat.cast_zero,Nat.cast_add] at use ch ⊢
    dsimp only [r] at use ch ⊢
    linarith only [use,ch]

#print axioms gap
#print axioms correction
end Erdos151.Order67.G11.TwentyFive.Clip
