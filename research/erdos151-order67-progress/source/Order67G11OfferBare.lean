import Order67G11OfferCheck
import Order67G11Pointwise

/-! Pair the two orientations of every bare edge. Each endpoint supplies
one charge according to whether its neighbour is high or low. The two
charges pay for the raw and clipped demands of both endpoints together. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {n s : Nat} (G : SimpleGraph (Fin n)) (Q : Offers)

theorem sum_bare_exchange (f : Fin n → Fin n → Int) :
    (∑ v, ∑ y ∈ univ.filter (Bare G v), f v y) =
      ∑ v, ∑ y ∈ univ.filter (Bare G v), f y v := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have eq : Bare G y x ↔ Bare G x y := by
    constructor <;> intro h <;> exact ⟨h.1.symm,fun ⟨z,a,b⟩ => h.2 ⟨z,b,a⟩⟩
  simp only [eq]

theorem sum_bare_endpoints (v : Fin n) :
    (∑ y ∈ univ.filter (Bare G v),
      endpoint Q (bareDegree G v) (highBareContacts G v) (bareDegree G y)) =
      offerTotal Q (bareDegree G v) (highBareContacts G v) := by
  let B := univ.filter (Bare G v)
  let H y := 6 ≤ bareDegree G y
  have high : (B.filter H).card = highBareContacts G v := by
    change (B.filter H).card = ((highSet G).filter (Bare G v)).card
    congr 1
    ext y
    simp only [B,H,highSet,mem_filter,mem_univ,true_and,and_comm]
  have counts := card_filter_add_card_filter_not (s := B) H
  have low : (B.filter fun y => ¬ H y).card = bareDegree G v - highBareContacts G v := by
    change _ = B.card - _
    omega
  have split (a b : Int) : (∑ y ∈ B, if H y then a else b) =
      highBareContacts G v * a + Int.ofNat (bareDegree G v - highBareContacts G v) * b := by
    have p (y : Fin n) : (if H y then a else b) =
        (if H y then a else 0) + (if ¬ H y then b else 0) := by
      by_cases hh : H y <;> simp [hh]
    simp only [p,sum_add_distrib]
    rw [← sum_filter H (fun _ => a),← sum_filter (fun x => ¬ H x) (fun _ => b)]
    simp only [sum_const,nsmul_eq_mul,high,low,Int.ofNat_eq_natCast]
  exact split _ _

theorem sum_offers (ok : pairCheck Q s = true) (hd : ∀ y, G.degree y ≤ s) :
    (∑ v, ∑ y ∈ univ.filter (Bare G v),
      owed Q (bareDegree G v) (highBareContacts G v) (bareDegree G y) (highBareContacts G y)) ≤
      ∑ v, offerTotal Q (bareDegree G v) (highBareContacts G v) := by
  let f (v y : Fin n) := owed Q (bareDegree G v) (highBareContacts G v)
    (bareDegree G y) (highBareContacts G y)
  let g (v y : Fin n) := endpoint Q (bareDegree G v) (highBareContacts G v) (bareDegree G y)
  have hb (v : Fin n) : bareDegree G v ≤ s := by
    have := original_partition G v
    have := hd v
    omega
  have per (v y : Fin n) : f v y + f y v ≤ g v y + g y v :=
    pairCheck_sound ok (hb v) (highBareContacts_le G v) (hb y) (highBareContacts_le G y)
  have h := sum_le_sum (s := univ) (fun v _ =>
    sum_le_sum (s := univ.filter (Bare G v)) (fun y _ => per v y))
  simp only [sum_add_distrib] at h
  rw [← sum_bare_exchange G f, ← sum_bare_exchange G g] at h
  simp only [g,sum_bare_endpoints] at h
  unfold f at h
  omega

#print axioms sum_offers
end Erdos151.Order67.G11
