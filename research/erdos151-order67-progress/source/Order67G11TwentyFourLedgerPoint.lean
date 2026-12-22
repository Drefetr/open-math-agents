import Order67G11TwentyFourLedgerHeavy

/-! Compare a physical root with its numerical charge at the
strengthened floor. Active vertices retain their old correction. -/
namespace Erdos151.Order67.G11.TwentyFour
open Finset SimpleGraph G12 Generalisation12.Luna Erdos151.Order67.G11.Pure
open scoped Classical
open Band

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (A : Finset (Fin 67)) (L : Band.System)

noncomputable def rawCorrection (v : Fin 67) : Int :=
  let r := Int.ofNat (bareInto G (heavySet G) v)
  (if v ∈ heavySet G then (rawSupply G X v : Int) -
      (floor (G.degree v) (bareDegree G v) : Int) - 4*r else 0) +
    2*r*(1-r)

noncomputable def activeCorrection (v : Fin 67) : Int :=
  if v ∈ A then
    Int.ofNat (2 * (∑ y ∈ univ.filter (Bare G v), (bareDegree G y - 1)) +
      8 * (2 * bareDegree G v + (G.degree v - bareDegree G v) - 8) +
      22 * (G.degree v - bareDegree G v - 8)) -
    (floor (G.degree v) (bareDegree G v) : Int) else 0


theorem active_eq (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card) (v : Fin 67) :
    activeCorrection G A v = Band.activeCorrection G A 13 v := by
  by_cases hv : v ∈ A
  · have le := (hA v hv).trans (card_le_card (inter_subset_left (s₂:=A)))
    have ne : G.degree v ≠ bareDegree G v := by rw [original_partition]; omega
    unfold activeCorrection Band.activeCorrection
    rw [floor_marked ne]
  simp [activeCorrection,Band.activeCorrection,hv]

theorem raw_gap_with_remaining (hd : ∀ y, G.degree y ≤ 13) (hc : Erdos151.Order67.highCount G ≤ 24)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (v : Fin 67) (p : Rate)
    (mark : ∀ (g : Bool) {z u : Nat}, z ≤ 26 → u ≤ 13 →
      p.q.raw*(z : Int) + p.q.clipped*Int.ofNat (z-2*u) ≤
        allowance p (flag A v) g + Int.ofNat (L.prices g z u))
    (hL : floor (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x) :
    let d := G.degree v
    let b := bareDegree G v
    let t := highBareContacts G v
    let ell := floor d b
    let f := flag A v
    p.q.raw*((rawSupply G X v : Int)-ell) +
      ((t : Int)*p.q.upperH + Int.ofNat (b-t)*p.q.upperL) +
      Int.ofNat (p.q.clipped * ∑ x ∈ outsiderSet G v ∩ highSet G, (4 - contactLambda2 G v x)) ≤
      rootQuote p.q 24 d b t ell +
      Int.ofNat (if f then (d-b-8)*p.extra else 0) +
      (∑ y ∈ univ.filter (Bare G v), mixedOwed p.q b (bareDegree G y) (highBareContacts G y)) +
      ∑ y ∈ markedNbrs G v, Int.ofNat (L.prices (flag A y) (markedPrice G X y v)
        (highBareContacts G y)) := by
  intro d b t ell f
  have clip := Int.ofNat_le.mpr (Nat.mul_le_mul_left p.q.clipped
    ((Nat.add_le_add_right hL _).trans (mixed_clipped_remaining G X hc v)))
  have hb (y : Fin 67) : bareDegree G y ≤ G.degree y := by rw [original_partition]; omega
  have marks := sum_le_sum (s := markedNbrs G v) (fun y _ =>
    mark (flag A y)
      (flag_price_le G X hd v y) ((highBareContacts_le G y).trans ((hb y).trans (hd y))))
  have eq : (markedNbrs G v).card = G.degree v - bareDegree G v := by
    rw [original_partition,Nat.add_sub_cancel_left]
  simp only [allowance] at marks
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,eq] at marks
  have extra := Int.ofNat_le.mpr (flag_supplement_le G A hA v p.extra)
  simp only [d,b,t,ell,f,rawSupply,rootQuote,mixedOwed,Int.ofNat_eq_natCast,
    Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sum] at clip marks extra ⊢
  simp only [sum_add_distrib,← mul_sum] at marks ⊢
  linarith only [clip,marks,extra]


theorem corrections_le_of_fee (v : Fin 67) (p : Rate)
    (fee : heavyFee L (bareDegree G v) ≤ p.q.raw)
    (hL : floor (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x) :
    let d := G.degree v
    let b := bareDegree G v
    let t := highBareContacts G v
    let r := bareInto G (heavySet G) v
    let ell := floor d b
    let f := flag A v
    L.mu * rawCorrection G X v + L.nu * activeCorrection G A v +
      Int.ofNat r*(p.upperX-p.q.upperH) ≤
      p.q.raw*((rawSupply G X v : Int)-ell) + coverChange L p b t +
      (if f then (L.nu : Int)*(Int.ofNat (8*(2*b+(d-b)-8)+22*(d-b-8)) - ell) else 0) +
      (if f then (L.nu : Int) else 0)*Int.ofNat (2 * (∑ y ∈ univ.filter (Bare G v),
        (bareDegree G y - 1))) := by
  intro d b t r ell f
  change heavyFee L b ≤ p.q.raw at fee
  have gap : (0 : Int) ≤ (rawSupply G X v : Int)-ell :=
    sub_nonneg.mpr (Int.ofNat_le.mpr (hL.trans (mixed_raw G X v)))
  have use := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr fee) gap
  have ch := changeAt_le L p b (heavy_count_le G v)
  have hv : v ∈ heavySet G ↔ 11 ≤ b := by simp [heavySet,b]
  have ha : f = true ↔ v ∈ A := by simp [f,flag]
  simp only [rawCorrection,activeCorrection,changeAt,heavyFee,hv,ha] at ch use ⊢
  by_cases h : 11 ≤ b <;> by_cases u : v ∈ A <;>
    simp only [h,u,if_true,if_false,Int.ofNat_eq_natCast,Nat.cast_zero,Nat.cast_add] at use ch ⊢ <;>
    dsimp only [r,b,d,ell] at use ch ⊢ <;>
    linarith only [use,ch]



variable (R : Rebate)
theorem at_root (hd : ∀ y, G.degree y ≤ 13) (hc : Erdos151.Order67.highCount G = 24)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (ok : checkPairs L R = true) (mark : Band.marks L = true) (v : (Fin 67))
    (hL : floor (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x) :
    L.mu * rawCorrection G X v + L.nu * activeCorrection G A v +
      (∑ y ∈ univ.filter (Bare G v), Band.price (paidRate G A L v) (bareDegree G y)) +
      Int.ofNat ((paidRate G A L v).q.clipped * clipSlack G v) ≤
      charge L R (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v)
        (floor (G.degree v) (bareDegree G v)) +
      Int.ofNat (beta G A R v * (4*(43-(bareDegree G v-highBareContacts G v)))) +
      (∑ y ∈ univ.filter (Bare G v), Band.rateOwed L (flag A v) (paidRate G A L v)
        (bareDegree G v) (bareDegree G y) (highBareContacts G y)) +
      ∑ y ∈ markedNbrs G v, Int.ofNat (L.prices (flag A y) (markedPrice G X y v)
        (highBareContacts G y)) := by
  have hb : bareDegree G v ≤ G.degree v := by rw [original_partition]; omega
  have ht := highBareContacts_le G v
  have h := raw_gap_with_remaining G X A L hd hc.le hA v (paidRate G A L v)
    (fun g _ _ hz hu => mark_le mark (flag A v) g (hd v) hb ht hz hu) hL
  have c := corrections_le_of_fee G X A L v (paidRate G A L v)
    (caps ok (flag A v) (hd v) hb ht).1 hL
  rw [Band.sum_paid]
  simp only [Band.rateOwed,charge,paidRate,beta,clipSlack,Int.ofNat_eq_natCast,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_sum,sum_add_distrib,← mul_sum] at h c ⊢
  omega

#print axioms at_root
end Erdos151.Order67.G11.TwentyFour
