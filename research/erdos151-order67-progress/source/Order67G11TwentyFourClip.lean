import Order67G11TwentyFourClipCheck
import Order67G11TwentyFourLedgerPoint

/-! Subtract the high marked neighbours from the allowance for high
outsiders, then spend the released four units on those same neighbours.
Only their marked prices change. -/
namespace Erdos151.Order67.G11.TwentyFour.Clip
open Finset SimpleGraph G12 Generalisation12.Luna Erdos151.Order67.G11.Pure
open scoped Classical
open Band

section Clipping
variable {n s K : Nat} (G : SimpleGraph (Fin n)) (X : ∀ v, SharedRoot G v s)

private theorem mixed_high_outsiders (hc : Erdos151.Order67.highCount G ≤ K) (v : Fin n) :
    (outsiderSet G v ∩ highSet G).card + ((markedNbrs G v).filter (fun y => 6 ≤ bareDegree G y)).card ≤
      K - (if 6 ≤ bareDegree G v then 1 else 0) - highBareContacts G v := by
  have out : outsiderSet G v ∩ highSet G =
      (highSet G).filter fun x => x ≠ v ∧ ¬ G.Adj v x := by
    ext x
    simp [outsiderSet,and_comm]
  have one : ((highSet G).filter (· = v)).card = (if 6 ≤ bareDegree G v then 1 else 0) := by
    rw [filter_eq']
    by_cases h : 6 ≤ bareDegree G v <;> simp [highSet,h]
  have mark : (markedNbrs G v).filter (fun y => 6 ≤ bareDegree G y) =
      (highSet G).filter (fun y => G.Adj v y ∧ ¬ Bare G v y) := by
    ext y
    simp [highSet,markedNbrs,and_comm]
  rw [mark]
  have bound : (outsiderSet G v ∩ highSet G).card +
      ((highSet G).filter (fun y => G.Adj v y ∧ ¬ Bare G v y)).card + highBareContacts G v +
      (if 6 ≤ bareDegree G v then 1 else 0) ≤ (highSet G).card := by
    rw [out,← one]
    unfold highBareContacts
    simp only [card_filter,← sum_add_distrib]
    rw [show (highSet G).card = ∑ _v ∈ highSet G, 1 by simp]
    apply sum_le_sum
    intro y _
    by_cases h : Bare G v y
    · simp [h,h.1,h.1.ne.symm]
    · by_cases e : y=v
      · subst y; simp [h]
      · by_cases a : G.Adj v y <;> simp [h,e,a]
  have h : (highSet G).card ≤ K := hc
  omega

/-- Keep track of every unused unit in the clipped high-vertex count.
This is needed when some of the high vertices send no marked charge. -/
theorem mixed_clipped_remaining (hc : Erdos151.Order67.highCount G ≤ K) (v : Fin n) :
    (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) +
      (∑ x ∈ outsiderSet G v ∩ highSet G, (4 - contactLambda2 G v x)) +
      (∑ y ∈ markedNbrs G v, 2 * shift (bareDegree G y) (highBareContacts G y)) ≤
      4*(K-(if 6 ≤ bareDegree G v then 1 else 0)-highBareContacts G v) +
      2*(∑ y ∈ univ.filter (Bare G v),
        (bareDegree G y-highBareContacts G y-(if bareDegree G v < 6 then 1 else 0))) +
      ∑ y ∈ markedNbrs G v, markedPrice G X y v := by
  let O := outsiderSet G v
  let H := O ∩ highSet G
  have high : (∑ x ∈ H, contactLambda2 G v x) +
      (∑ x ∈ H, (4 - contactLambda2 G v x)) = 4 * H.card := by
    rw [← sum_add_distrib]
    have eq := sum_congr (s₁ := H) rfl
      (fun x _ => Nat.add_sub_of_le (contactLambda2_le_four (G := G) v x))
    rw [eq, sum_const, smul_eq_mul, Nat.mul_comm]
  have sub : H ⊆ O := inter_subset_left
  have e : O \ H = O \ highSet G := by
    ext x
    simp only [H,mem_sdiff,mem_inter]
    tauto
  rw [cover_outsiders_eq_outsiderSet,← sum_sdiff sub,e,
    add_assoc _ (∑ x ∈ H, contactLambda2 G v x),high]
  have bound := Nat.mul_le_mul_left 4 (mixed_high_outsiders G hc v)
  have low := mixed_low_sum G X v

  have change := sum_le_sum (s := markedNbrs G v) (fun y hy =>
    show markedPrice G X y v - 2*highBareContacts G y +
      2*shift (bareDegree G y) (highBareContacts G y) ≤
      markedPrice G X y v + (if 6 ≤ bareDegree G y then 4 else 0) by
      have count : highBareContacts G y ≤ bareDegree G y :=
        card_le_card (filter_subset_filter _ (subset_univ _))
      unfold shift markedPrice
      rw [dif_pos (low_marked_flip G hy)]
      split <;> omega)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm _ 4] at change
  dsimp only [H,O]
  omega

end Clipping

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (A : Finset (Fin 67)) (L : Band.System)

theorem raw_gap_with_remaining (hd : ∀ y, G.degree y ≤ 13) (hc : Erdos151.Order67.highCount G ≤ 24)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (v : Fin 67) (p : Rate)
    (mark : ∀ (g : Bool) {z u : Nat}, z ≤ 26 → u ≤ 13 →
      p.q.raw*(z : Int) + p.q.clipped*((z : Int)-2*u) ≤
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
        (shift (bareDegree G y) (highBareContacts G y))) := by
  intro d b t ell f
  have clip := Int.ofNat_le.mpr (Nat.mul_le_mul_left p.q.clipped
    ((Nat.add_le_add_right (Nat.add_le_add_right hL _) _).trans (mixed_clipped_remaining G X hc v)))
  have marks := sum_le_sum (s := markedNbrs G v) (fun y _ =>
    mark (flag A y)
      (flag_price_le G X hd v y) (show shift (bareDegree G y) (highBareContacts G y) ≤ 13 from Nat.min_le_left _ _))
  have eq : (markedNbrs G v).card = G.degree v - bareDegree G v := by
    rw [original_partition,Nat.add_sub_cancel_left]
  simp only [allowance] at marks
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,eq] at marks
  have extra := Int.ofNat_le.mpr (flag_supplement_le G A hA v p.extra)
  simp only [d,b,t,ell,f,rawSupply,rootQuote,mixedOwed,Int.ofNat_eq_natCast,
    Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sum] at clip marks extra ⊢
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib] at clip marks ⊢
  linarith only [clip,marks,extra]


variable (R : Rebate)
theorem at_root (hd : ∀ y, G.degree y ≤ 13) (hc : Erdos151.Order67.highCount G = 24)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (ok : checkPairs L R = true) (mark : Clip.marks L = true) (v : (Fin 67))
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
        (shift (bareDegree G y) (highBareContacts G y))) := by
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
end Erdos151.Order67.G11.TwentyFour.Clip
