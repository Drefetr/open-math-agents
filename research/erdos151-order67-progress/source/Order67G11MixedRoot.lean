import Order67G11MixedPoint
import Order67G11MixedCheck
import Order67G11CoreCharge
import Order67G11Pointwise

/-! Charge the raw and clipped contact sums at each root. A bare edge is
paid for jointly by its two endpoints. A marked edge carries a price at
its source determined by the degree in the chosen saturated link. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {n s K : Nat} (G : SimpleGraph (Fin n)) (X : ∀ v, SharedRoot G v s)
  (Q : Quotes) (P : Nat → Nat → Nat)

private theorem mixed_price_le (hd : ∀ y, G.degree y ≤ 13) (v y : Fin n) :
    markedPrice G X y v ≤ 26 := by
  have part := original_partition G y
  have dy := hd y
  unfold markedPrice
  split <;> omega

theorem mixed_root_bound (hc : Erdos151.Order67.highCount G ≤ K)
    (hd : ∀ y, G.degree y ≤ 13) (v : Fin n)
    (hL : strongContactFloorAt n s (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x)
    (mark : ∀ {d b t z u : Nat}, d ≤ 13 → b ≤ d → t ≤ b → z ≤ 26 → u ≤ 13 →
      (Q d b t).raw*(z : Int) + (Q d b t).clipped*Int.ofNat (z-2*u) ≤
        (Q d b t).marked + Int.ofNat (P z u)) :
    let q := Q (G.degree v) (bareDegree G v) (highBareContacts G v)
    (highBareContacts G v : Int)*q.upperH +
        Int.ofNat (bareDegree G v-highBareContacts G v)*q.upperL ≤
      rootQuote q K (G.degree v) (bareDegree G v) (highBareContacts G v)
        (strongContactFloorAt n s (G.degree v) (bareDegree G v)) +
      (∑ y ∈ univ.filter (Bare G v),
        mixedOwed q (bareDegree G v) (bareDegree G y) (highBareContacts G y)) +
      ∑ y ∈ markedNbrs G v, Int.ofNat (P (markedPrice G X y v) (highBareContacts G y)) := by
  intro q
  have raw := Int.ofNat_le.mpr (Nat.mul_le_mul_left q.raw (hL.trans (mixed_raw G X v)))
  have clip := Int.ofNat_le.mpr (Nat.mul_le_mul_left q.clipped (hL.trans (mixed_clipped G X hc v)))
  have hb (y : Fin n) : bareDegree G y ≤ G.degree y := by
    rw [original_partition]
    omega
  have marks := sum_le_sum (s := markedNbrs G v) (fun y _ =>
    mark (hd v) (hb v) (highBareContacts_le G v) (mixed_price_le G X hd v y)
      ((highBareContacts_le G y).trans ((hb y).trans (hd y))))
  have eq : (markedNbrs G v).card = G.degree v - bareDegree G v := by
    rw [original_partition,Nat.add_sub_cancel_left]
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,eq] at marks
  simp only [q,rootQuote,mixedOwed,Int.ofNat_eq_natCast,Nat.cast_mul,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_sum] at raw clip marks ⊢
  simp only [sum_add_distrib,← mul_sum] at marks ⊢
  linarith only [raw,clip,marks]

theorem mixed_sum_nonneg {n s K : Nat} (G : SimpleGraph (Fin n))
    (X : ∀ v, SharedRoot G v s) (Q : Quotes) (P : Nat → Nat → Nat)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s) (hs : s ≤ 13)
    (hc : Erdos151.Order67.highCount G ≤ K)
    (bare : (∑ v, ∑ y ∈ univ.filter (Bare G v),
      mixedOwed (Q (G.degree v) (bareDegree G v) (highBareContacts G v))
        (bareDegree G v) (bareDegree G y) (highBareContacts G y)) ≤
      ∑ v, ((highBareContacts G v : Int)*(Q (G.degree v) (bareDegree G v)
        (highBareContacts G v)).upperH + Int.ofNat (bareDegree G v-highBareContacts G v)*
          (Q (G.degree v) (bareDegree G v) (highBareContacts G v)).upperL))
    (mark : ∀ {d b t z u : Nat}, d ≤ 13 → b ≤ d → t ≤ b → z ≤ 26 → u ≤ 13 →
      (Q d b t).raw*(z : Int) + (Q d b t).clipped*Int.ofNat (z-2*u) ≤
        (Q d b t).marked + Int.ofNat (P z u)) :
    0 ≤ (∑ v, rootQuote (Q (G.degree v) (bareDegree G v) (highBareContacts G v)) K
      (G.degree v) (bareDegree G v) (highBareContacts G v)
      (strongContactFloorAt n s (G.degree v) (bareDegree G v))) +
      ∑ v, ∑ y ∈ markedNbrs G v, Int.ofNat (P (markedPrice G X y v) (highBareContacts G y)) := by
  have hd (y : Fin n) : G.degree y ≤ 13 := by
    simpa using (cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)).trans hs
  have total := bare.trans (sum_le_sum (s := univ) fun v _ =>
    mixed_root_bound G X Q P hc hd v (strongContactFloorAt_le_lambdaSum G v h4 cap hs) mark)
  rw [sum_add_distrib,sum_add_distrib] at total
  omega

#print axioms mixed_root_bound
#print axioms mixed_sum_nonneg

end Erdos151.Order67.G11
