import Order67G11BandScan
import Order67G11FlagPoint
import Order67G11MixedBare
import Order67G11Heavy
import Order67G11Active

/-! Compare the two additional clipped contact estimates with the local
price of a root. Keep the actual number of bare neighbours of degree
at least eleven until both ends of an edge have been charged. -/
namespace Erdos151.Order67.G11.Band
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {n s K : Nat} (G : SimpleGraph (Fin n)) (X : ∀ v, SharedRoot G v s)
    (A : Finset (Fin n)) (L : System)

noncomputable def heavySet := univ.filter fun y => 11 ≤ bareDegree G y

theorem heavy_subset : heavySet G ⊆ highSet G := by
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,Nat.le_trans (by decide : 6 ≤ 11) (mem_filter.mp hv).2⟩

theorem heavy_count_le (v : Fin n) :
    bareInto G (heavySet G) v ≤ highBareContacts G v :=
  card_le_card (filter_subset_filter _ (heavy_subset G))

noncomputable def rate (v : Fin n) : Rate :=
  L.atRoot (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v)

noncomputable def rawCorrection (v : Fin n) : Int :=
  let r := Int.ofNat (bareInto G (heavySet G) v)
  (if v ∈ heavySet G then (rawSupply G X v : Int) -
      (strongContactFloorAt n s (G.degree v) (bareDegree G v) : Int) - 4*r else 0) +
    2*r*(1-r)

noncomputable def activeCorrection (s : Nat) (v : Fin n) : Int :=
  if v ∈ A then
    Int.ofNat (2 * (∑ y ∈ univ.filter (Bare G v), (bareDegree G y - 1)) +
      8 * (2 * bareDegree G v + (G.degree v - bareDegree G v) - 8) +
      22 * (G.degree v - bareDegree G v - 8)) -
    (strongContactFloorAt n s (G.degree v) (bareDegree G v) : Int) else 0

theorem sum_paid (p : Rate) (v : Fin n) :
    (∑ y ∈ univ.filter (Bare G v), price p (bareDegree G y)) =
      (highBareContacts G v : Int)*p.q.upperH +
        Int.ofNat (bareDegree G v-highBareContacts G v)*p.q.upperL +
        Int.ofNat (bareInto G (heavySet G) v)*(p.upperX - p.q.upperH) := by
  have e : (univ.filter (Bare G v)).filter (fun y => 11 ≤ bareDegree G y) =
      (heavySet G).filter (Bare G v) := by
    ext y
    simp [heavySet,and_comm]
  unfold price
  rw [sum_add_distrib,mixed_paid_sum,← sum_filter,e,sum_const,nsmul_eq_mul]
  rfl

theorem raw_gap (hd : ∀ y, G.degree y ≤ 13) (hc : Erdos151.Order67.highCount G ≤ K)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (mark : marks L = true) (v : Fin n)
    (hL : strongContactFloorAt n s (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x) :
    let d := G.degree v
    let b := bareDegree G v
    let t := highBareContacts G v
    let ell := strongContactFloorAt n s d b
    let f := flag A v
    let p := rate G A L v
    p.q.raw*((rawSupply G X v : Int)-ell) +
      ((t : Int)*p.q.upperH + Int.ofNat (b-t)*p.q.upperL) ≤
      rootQuote p.q K d b t ell +
      Int.ofNat (if f then (d-b-8)*p.extra else 0) +
      (∑ y ∈ univ.filter (Bare G v), mixedOwed p.q b (bareDegree G y) (highBareContacts G y)) +
      ∑ y ∈ markedNbrs G v, Int.ofNat (L.prices (flag A y) (markedPrice G X y v)
        (highBareContacts G y)) := by
  intro d b t ell f p
  have clip := Int.ofNat_le.mpr (Nat.mul_le_mul_left p.q.clipped (hL.trans (mixed_clipped G X hc v)))
  have hb (y : Fin n) : bareDegree G y ≤ G.degree y := by rw [original_partition]; omega
  have marks := sum_le_sum (s := markedNbrs G v) (fun y _ =>
    mark_bound mark (flag A v) (flag A y) (hd v) (hb v) (highBareContacts_le G v)
      (flag_price_le G X hd v y) ((highBareContacts_le G y).trans ((hb y).trans (hd y))))
  have eq : (markedNbrs G v).card = G.degree v - bareDegree G v := by
    rw [original_partition,Nat.add_sub_cancel_left]
  simp only [allowance] at marks
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,eq] at marks
  have extra := Int.ofNat_le.mpr (flag_supplement_le G A hA v p.extra)
  simp only [p,rate,d,b,t,ell,f,rawSupply,rootQuote,mixedOwed,Int.ofNat_eq_natCast,
    Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sum] at clip marks extra ⊢
  simp only [sum_add_distrib,← mul_sum] at marks ⊢
  linarith only [clip,marks,extra]

theorem corrections_le (v : Fin n) (ok : pairs L = true) (hd : G.degree v ≤ 13)
    (hL : strongContactFloorAt n s (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x) :
    let d := G.degree v
    let b := bareDegree G v
    let t := highBareContacts G v
    let r := bareInto G (heavySet G) v
    let ell := strongContactFloorAt n s d b
    let f := flag A v
    let p := rate G A L v
    L.mu * rawCorrection G X v + L.nu * activeCorrection G A s v +
      Int.ofNat r*(p.upperX-p.q.upperH) ≤
      p.q.raw*((rawSupply G X v : Int)-ell) + coverChange L p b t +
      (if f then (L.nu : Int)*(Int.ofNat (8*(2*b+(d-b)-8)+22*(d-b-8)) - ell) else 0) +
      (if f then (L.nu : Int) else 0)*Int.ofNat (2 * (∑ y ∈ univ.filter (Bare G v),
        (bareDegree G y - 1))) := by
  intro d b t r ell f p
  have hb : b ≤ d := by dsimp only [b,d]; rw [original_partition]; omega
  have fee : heavyFee L b ≤ p.q.raw := fee_bound ok f hd hb (highBareContacts_le G v)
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

theorem root_le (hd : ∀ y, G.degree y ≤ 13) (hc : Erdos151.Order67.highCount G ≤ K)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (ok : pairs L = true) (mark : marks L = true) (v : Fin n)
    (hL : strongContactFloorAt n s (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x) :
    L.mu * rawCorrection G X v + L.nu * activeCorrection G A s v +
      (∑ y ∈ univ.filter (Bare G v), price (rate G A L v) (bareDegree G y)) ≤
      rootCharge L K (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v)
        (strongContactFloorAt n s (G.degree v) (bareDegree G v)) +
      (∑ y ∈ univ.filter (Bare G v), rateOwed L (flag A v) (rate G A L v)
        (bareDegree G v) (bareDegree G y) (highBareContacts G y)) +
      ∑ y ∈ markedNbrs G v, Int.ofNat (L.prices (flag A y) (markedPrice G X y v)
        (highBareContacts G y)) := by
  have h := raw_gap G X A L hd hc hA mark v hL
  have c := corrections_le G X A L v ok (hd v) hL
  rw [sum_paid]
  simp only [rateOwed,rootCharge,adjustment,rate,Int.ofNat_eq_natCast,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_sum,sum_add_distrib,← mul_sum] at h c ⊢
  omega

#print axioms raw_gap
#print axioms corrections_le
#print axioms root_le
end Erdos151.Order67.G11.Band
