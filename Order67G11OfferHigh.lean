import Order67G11OfferBare
import Order67G11HighPoint
import Order67G11CoreCharge

/-! Apply the two high-root contact inequalities with multipliers depending
on the bare degree and the number of high bare neighbours. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {n s K : Nat} (G : SimpleGraph (Fin n)) (Q : Offers)

theorem offer_root_bound (hd : ∀ y, G.degree y ≤ s) (hs : 7 ≤ s)
    (hc : Erdos151.Order67.highCount G ≤ K) (v : Fin n)
    (hL : strongContactFloorAt n s (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x) :
    offerTotal Q (bareDegree G v) (highBareContacts G v) ≤
      rootOffer Q K s (G.degree v-bareDegree G v) (bareDegree G v) (highBareContacts G v)
        (markedHighContacts G v) (strongContactFloorAt n s (G.degree v) (bareDegree G v)) +
      ∑ y ∈ univ.filter (Bare G v),
        owed Q (bareDegree G v) (highBareContacts G v) (bareDegree G y) (highBareContacts G y) := by
  by_cases high : 6 ≤ bareDegree G v
  · have raw := hL.trans (lambda_high_raw G hd hs v)
    have clipped := hL.trans (lambda_high_clipped G hd hs hc v high)
    let a := Q (bareDegree G v) (highBareContacts G v)
    have p := Int.ofNat_le.mpr (Nat.mul_le_mul_left a.raw raw)
    have q := Int.ofNat_le.mpr (Nat.mul_le_mul_left a.clipped clipped)
    simp only [a,rootOffer,owed,if_pos high,Int.ofNat_eq_natCast,Nat.cast_mul,Nat.cast_add,
      Nat.cast_ofNat,Nat.cast_sum] at p q ⊢
    simp only [sum_add_distrib,← mul_sum]
    linarith only [p,q]
  · simp only [rootOffer,owed,if_neg high,sum_const_zero,add_zero,le_refl]

theorem offers_nonneg (ok : pairCheck Q s = true) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s) (hl : 7 ≤ s) (hs : s ≤ 13)
    (hc : Erdos151.Order67.highCount G ≤ K) :
    0 ≤ ∑ v, rootOffer Q K s (G.degree v-bareDegree G v) (bareDegree G v)
      (highBareContacts G v) (markedHighContacts G v)
      (strongContactFloorAt n s (G.degree v) (bareDegree G v)) := by
  have hd (v : Fin n) : G.degree v ≤ s := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have h := (sum_offers G Q ok hd).trans (sum_le_sum (s := univ) fun v _ =>
    offer_root_bound G Q hd hl hc v (strongContactFloorAt_le_lambdaSum G v h4 cap hs))
  rw [sum_add_distrib] at h
  omega

#print axioms offers_nonneg
end Erdos151.Order67.G11
