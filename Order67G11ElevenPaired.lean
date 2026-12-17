import Order67G11ElevenRebate

/-! Charge both ends of each pair before adding the unused
clipped margin. This leaves the original exchange intact. -/
namespace Erdos151.Order67.G11.Eleven
open Finset SimpleGraph G12 Generalisation12.Luna Erdos151.Order67.G11.Pure
open Erdos151.Order67.G11.Frontier.Transfer.Third (rich)
open Triple (remainder rebate)
open scoped Classical

variable {rho : Nat} {P : Schedule} (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13) (A : Finset (Fin 67)) (L : Band.System) (R : Rebate)

theorem paired_sum (h4 : G.CliqueFree 4) (limit : ∀ S, Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26)
    (ok : Eleven.checkPairs L R rho P.stage P.lam4 P.lam5 P.lam6 P.limitRate = true)
    (short : Ready G P)
    (allRich : P.limitRate ≠ 0 → ∀ v, flag A v = true → G.degree v = 13 →
      bareDegree G v = 5 → highBareContacts G v = 3 →
      3 ≤ (univ.filter (rich G v)).card) :
    (∑ v, ∑ y ∈ univ.filter (Bare G v),
      Band.rateOwed L (flag A v) (paidRate G A L v) (bareDegree G v)
        (bareDegree G y) (highBareContacts G y)) +
    (∑ v, ∑ y ∈ univ.filter (Bare G v),
      Int.ofNat (2*rebate G R v*(G.degree y-highBareContacts G y))) +
    (∑ v, Int.ofNat (P.bonus L (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v))) ≤
    (∑ v, ∑ y ∈ univ.filter (Bare G v), Band.price (paidRate G A L v) (bareDegree G y)) +
    ∑ v, Int.ofNat ((paidRate G A L v).q.clipped * remainder G X (Eight.clip P.cut126 P.cut128) v) := by
  have hd (y : (Fin 67)) : G.degree y ≤ 13 := by
    simpa using limit _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)
  let u v y := Pure.owed L (flag A v) (paidRate G A L v) (rebate G R v) (bareDegree G v)
    (bareDegree G y) (highBareContacts G y) (G.degree y)
  let w v y := Band.price (paidRate G A L v) (bareDegree G y)
  let l v y := Int.ofNat (bill P.stage P.lam4 P.lam5 P.lam6 P.limitRate (flag A v)
    (idx (flag A v) (G.degree v) (bareDegree G v)) (bareDegree G v) (highBareContacts G v)
    (bareDegree G y) (highBareContacts G y))
  have hb (v : (Fin 67)) : bareDegree G v ≤ G.degree v := by rw [original_partition]; omega
  have atPair (v y) : u v y + u y v + (l v y + l y v) ≤ w v y + w y v := by
    simpa only [l,u,w,paidRate,rebate,Int.ofNat_eq_natCast,Nat.cast_add] using Eleven.pair_le ok (flag A v) (flag A y) (hd v) (hb v) (highBareContacts_le G v)
      (hd y) (hb y) (highBareContacts_le G y)
  have paid := sum_le_sum (s:=univ) fun v _ =>
    Int.ofNat_le.mpr (payment (A:=A) (P:=P) (X:=X) h4 limit hc ok short allRich v)
  have sum := sum_le_sum (s := univ) (fun v _ =>
    sum_le_sum (s := univ.filter (Bare G v)) (fun y _ => atPair v y))
  simp only [sum_add_distrib] at sum
  rw [← sum_bare_exchange G u, ← sum_bare_exchange G l, ← sum_bare_exchange G w] at sum
  simp only [u,w,l,Pure.owed,sum_add_distrib,Int.ofNat_eq_natCast,Nat.cast_sum,Nat.cast_add] at sum paid ⊢
  omega

#print axioms paired_sum
end Erdos151.Order67.G11.Eleven
