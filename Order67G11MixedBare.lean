import Order67G11MixedTests
import Order67G11OfferBare

/-! A separate pair of signed endpoint charges now applies even to a
low-low bare edge. Reverse the orientation to compare both sides at once. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {n : Nat} (G : SimpleGraph (Fin n))

private theorem mixed_paid_sum (v : Fin n) (q : Quote) :
    (∑ y ∈ univ.filter (Bare G v), mixedPaid q (bareDegree G y)) =
      (highBareContacts G v : Int)*q.upperH + Int.ofNat (bareDegree G v-highBareContacts G v)*q.upperL := by
  let B := univ.filter (Bare G v)
  let H y := 6 ≤ bareDegree G y
  have high : (B.filter H).card = highBareContacts G v := by
    change (B.filter H).card = ((highSet G).filter (Bare G v)).card
    congr 1
    ext y
    simp only [B,H,highSet,mem_filter,mem_univ,true_and,and_comm]
  have p (y : Fin n) : mixedPaid q (bareDegree G y) =
      (if H y then q.upperH-q.upperL else 0) + q.upperL := by
    unfold mixedPaid H
    split <;> omega
  simp only [p,sum_add_distrib]
  rw [← sum_filter H (fun _ => q.upperH-q.upperL),sum_const,sum_const,
    high,nsmul_eq_mul,nsmul_eq_mul,Int.ofNat_eq_natCast,Nat.cast_sub (highBareContacts_le G v)]
  change _ + (bareDegree G v : Int)*q.upperL = _
  ring

theorem mixed_bare_sum (R : Quotes) (pairs : mixedPairs R = true) (hd : ∀ y, G.degree y ≤ 13) :
    let Q := chosenQuotes R
    (∑ v, ∑ y ∈ univ.filter (Bare G v),
      mixedOwed (Q (G.degree v) (bareDegree G v) (highBareContacts G v))
        (bareDegree G v) (bareDegree G y) (highBareContacts G y)) ≤
    ∑ v, ((highBareContacts G v : Int)*(Q (G.degree v) (bareDegree G v) (highBareContacts G v)).upperH +
      Int.ofNat (bareDegree G v-highBareContacts G v)*
        (Q (G.degree v) (bareDegree G v) (highBareContacts G v)).upperL) := by
  let q v := chosenQuotes R (G.degree v) (bareDegree G v) (highBareContacts G v)
  let f (v y : Fin n) := mixedOwed (q v) (bareDegree G v) (bareDegree G y) (highBareContacts G y)
  let g (v y : Fin n) := mixedPaid (q v) (bareDegree G y)
  have hb (v : Fin n) : bareDegree G v ≤ G.degree v := by
    have := original_partition G v
    omega
  have per (v y : Fin n) : f v y + f y v ≤ g v y + g y v :=
    mixed_pairs_le pairs (hd v) (hb v) (highBareContacts_le G v) (hd y) (hb y) (highBareContacts_le G y)
  have h := sum_le_sum (s := univ) (fun v _ =>
    sum_le_sum (s := univ.filter (Bare G v)) (fun y _ => per v y))
  simp only [sum_add_distrib] at h
  rw [← sum_bare_exchange G f,← sum_bare_exchange G g] at h
  simp only [g,mixed_paid_sum] at h
  have z : (∑ v, ∑ y ∈ univ.filter (Bare G v), f v y) ≤
      ∑ v, ((highBareContacts G v : Int)*(q v).upperH +
        Int.ofNat (bareDegree G v-highBareContacts G v)*(q v).upperL) := by omega
  exact z

#print axioms mixed_bare_sum
end Erdos151.Order67.G11
