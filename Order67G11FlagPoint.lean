import Order67G11MixedPoint
import Order67G11MixedCheck
import Order67G11CoreCharge
import Order67G11Pointwise

/-! Price a marked incidence using the membership of both endpoints in
a critical subgraph. An active root pays a supplement for each marked
neighbour outside the subgraph. At least eight neighbours remain inside. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

def flag {n : Nat} (A : Finset (Fin n)) (v : Fin n) : Bool := decide (v ∈ A)

private theorem flag_supplement_le {n : Nat} (G : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (v : Fin n) (l : Nat) :
    (∑ y ∈ markedNbrs G v, if flag A v && !flag A y then l else 0) ≤
    if flag A v then (G.degree v - bareDegree G v - 8) * l else 0 := by
  by_cases hv : v ∈ A
  · have onV : flag A v = true := by simp [flag,hv]
    have e (y : Fin n) : (flag A v && !flag A y) = true ↔ y ∉ A := by simp [flag,hv]
    simp_rw [e]
    rw [onV,if_pos rfl,← sum_filter,sum_const,smul_eq_mul]
    have cut : (markedNbrs G v).filter (fun y => y ∉ A) = markedNbrs G v \ A := by
      ext
      simp
    rw [cut,card_sdiff,original_partition,Nat.add_sub_cancel_left]
    apply Nat.mul_le_mul_right
    have low := hA v hv
    rw [inter_comm] at low
    omega
  · simp [flag,hv]

variable {n s K : Nat} (G : SimpleGraph (Fin n)) (X : ∀ v, SharedRoot G v s)
  (A : Finset (Fin n)) (Q : Bool → Quotes)
    (supplement : Nat → Nat → Nat → Nat) (P : Bool → Nat → Nat → Nat)

private theorem flag_price_le (hd : ∀ y, G.degree y ≤ 13) (v y : Fin n) :
    markedPrice G X y v ≤ 26 := by
  have part := original_partition G y
  have dy := hd y
  unfold markedPrice
  split <;> omega

theorem flag_root_bound (hc : Erdos151.Order67.highCount G ≤ K)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (hd : ∀ y, G.degree y ≤ 13) (v : Fin n)
    (hL : strongContactFloorAt n s (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x)
    (mark : ∀ {f g : Bool} {d b t z u : Nat}, d ≤ 13 → b ≤ d → t ≤ b → z ≤ 26 → u ≤ 13 →
      (Q f d b t).raw*(z : Int) + (Q f d b t).clipped*Int.ofNat (z-2*u) ≤
        (Q f d b t).marked + Int.ofNat (if f && !g then supplement d b t else 0) + Int.ofNat (P g z u)) :
    let q := Q (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v)
    (highBareContacts G v : Int)*q.upperH +
        Int.ofNat (bareDegree G v-highBareContacts G v)*q.upperL ≤
      rootQuote q K (G.degree v) (bareDegree G v) (highBareContacts G v)
        (strongContactFloorAt n s (G.degree v) (bareDegree G v)) +
      Int.ofNat (if flag A v then (G.degree v - bareDegree G v - 8) *
        supplement (G.degree v) (bareDegree G v) (highBareContacts G v) else 0) +
      (∑ y ∈ univ.filter (Bare G v),
        mixedOwed q (bareDegree G v) (bareDegree G y) (highBareContacts G y)) +
      ∑ y ∈ markedNbrs G v, Int.ofNat (P (flag A y) (markedPrice G X y v) (highBareContacts G y)) := by
  intro q
  have raw := Int.ofNat_le.mpr (Nat.mul_le_mul_left q.raw (hL.trans (mixed_raw G X v)))
  have clip := Int.ofNat_le.mpr (Nat.mul_le_mul_left q.clipped (hL.trans (mixed_clipped G X hc v)))
  have hb (y : Fin n) : bareDegree G y ≤ G.degree y := by
    rw [original_partition]
    omega
  have marks := sum_le_sum (s := markedNbrs G v) (fun y _ =>
    mark (f := flag A v) (g := flag A y) (hd v) (hb v) (highBareContacts_le G v) (flag_price_le G X hd v y)
      ((highBareContacts_le G y).trans ((hb y).trans (hd y))))
  have eq : (markedNbrs G v).card = G.degree v - bareDegree G v := by
    rw [original_partition,Nat.add_sub_cancel_left]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,eq] at marks
  have extra := Int.ofNat_le.mpr (flag_supplement_le G A hA v
    (supplement (G.degree v) (bareDegree G v) (highBareContacts G v)))
  simp only [q,rootQuote,mixedOwed,Int.ofNat_eq_natCast,Nat.cast_mul,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_sum] at raw clip marks extra ⊢
  simp only [sum_add_distrib,← mul_sum] at marks ⊢
  linarith only [raw,clip,marks,extra]

theorem flag_sum_nonneg {n s K : Nat} (G : SimpleGraph (Fin n))
    (X : ∀ v, SharedRoot G v s) (A : Finset (Fin n)) (Q : Bool → Quotes)
    (supplement : Nat → Nat → Nat → Nat) (P : Bool → Nat → Nat → Nat)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s) (hs : s ≤ 13)
    (hc : Erdos151.Order67.highCount G ≤ K)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (bare : (∑ v, ∑ y ∈ univ.filter (Bare G v),
      mixedOwed (Q (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v))
        (bareDegree G v) (bareDegree G y) (highBareContacts G y)) ≤
      ∑ v, ((highBareContacts G v : Int)*(Q (flag A v) (G.degree v) (bareDegree G v)
        (highBareContacts G v)).upperH + Int.ofNat (bareDegree G v-highBareContacts G v)*
          (Q (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v)).upperL))
    (mark : ∀ {f g : Bool} {d b t z u : Nat}, d ≤ 13 → b ≤ d → t ≤ b → z ≤ 26 → u ≤ 13 →
      (Q f d b t).raw*(z : Int) + (Q f d b t).clipped*Int.ofNat (z-2*u) ≤
        (Q f d b t).marked + Int.ofNat (if f && !g then supplement d b t else 0) + Int.ofNat (P g z u)) :
    0 ≤ (∑ v, (rootQuote (Q (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v)) K
      (G.degree v) (bareDegree G v) (highBareContacts G v)
      (strongContactFloorAt n s (G.degree v) (bareDegree G v)) +
      Int.ofNat (if flag A v then (G.degree v - bareDegree G v - 8) *
        supplement (G.degree v) (bareDegree G v) (highBareContacts G v) else 0))) +
      ∑ v, ∑ y ∈ markedNbrs G v, Int.ofNat (P (flag A y) (markedPrice G X y v) (highBareContacts G y)) := by
  have hd (y : Fin n) : G.degree y ≤ 13 := by
    simpa using (cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)).trans hs
  have total := bare.trans (sum_le_sum (s := univ) fun v _ =>
    flag_root_bound G X A Q supplement P hc hA hd v (strongContactFloorAt_le_lambdaSum G v h4 cap hs) mark)
  rw [sum_add_distrib,sum_add_distrib] at total
  omega

#print axioms flag_root_bound
#print axioms flag_sum_nonneg

end Erdos151.Order67.G11
