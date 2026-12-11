import Order67BarePacking

/-! Counting retained low rows without classifying the omitted high edges. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem retained_rows_weighted_budget
    {G : SimpleGraph (Fin 67)} {H L M : Finset (Fin 67)}
    (hLow : ∀ x ∈ L, bareContacts G H x ≤ 5)
    (R : Fin 67 → Finset (Fin 67)) (hMH : M ⊆ H)
    (hR : ∀ p ∈ M, R p ⊆ L.filter (Bare G p)) :
    2 * (∑ p ∈ H, bareContacts G L p) + 8 * (∑ p ∈ M, (R p).card) ≤
      10 * L.card + 5 * (∑ p ∈ M, ∑ x ∈ R p, (bareContacts G H x - 1)) := by
  let d := fun x => bareContacts G H x
  let r := fun x => (M.filter fun p => x ∈ R p).card
  have hRle (p : Fin 67) (hp : p ∈ M) : R p ⊆ L := (hR p hp).trans (filter_subset _ _)
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨z,hzb,hza⟩ => h.2 ⟨z,hza,hzb⟩⟩
  have hr (x : Fin 67) : r x ≤ d x := card_le_card fun p hp => by
    obtain ⟨hpH,hxp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hMH hpH,hRev (mem_filter.mp (hR p hpH hxp)).2⟩
  have hSwap (f : Fin 67 → ℕ) :
      (∑ p ∈ M, ∑ x ∈ R p, f x) = ∑ x ∈ L, r x * f x := by
    calc
      _ = ∑ p ∈ M, ∑ x ∈ L, (if x ∈ R p then f x else 0) := by
        apply sum_congr rfl
        intro p hp
        rw [←sum_filter]
        have he : L.filter (fun x => x ∈ R p) = R p := by
          ext x
          exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hRle p hp h,h⟩⟩
        rw [he]
      _ = ∑ x ∈ L, ∑ p ∈ M, (if x ∈ R p then f x else 0) := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro x hx
        rw [←sum_filter,sum_const,smul_eq_mul]
  have hPoint (x : Fin 67) (hx : x ∈ L) :
      2 * d x + 8 * r x ≤ 10 + 5 * (r x * (d x - 1)) := by
    have hd : d x ≤ 5 := hLow x hx
    have hRcap := hr x
    rcases (show d x = 0 ∨ d x = 1 ∨ d x = 2 ∨ d x = 3 ∨ d x = 4 ∨ d x = 5 by omega)
      with h | h | h | h | h | h <;> rw [h] at hRcap ⊢ <;> omega
  have h := sum_le_sum hPoint
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,
    sum_const,smul_eq_mul] at h
  have hd : (∑ x ∈ L, d x) = (∑ p ∈ H, bareContacts G L p) := sum_bareContacts_comm _ _
  have hr' := hSwap (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at hr'
  rwa [hd,←hr',←hSwap (fun x => d x - 1),Nat.mul_comm L.card 10] at h

open Classical in
theorem weighted_retained_rows_impossible
    {G : SimpleGraph (Fin 67)} {H L : Finset (Fin 67)}
    (hH : H.card = 13) (hL : L.card = 54)
    (hLow : ∀ x ∈ L, bareContacts G H x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G L x = 7)
    (R : Fin 67 → Finset (Fin 67))
    (hR : ∀ p ∈ H, R p ⊆ L.filter (Bare G p))
    (hSize : ∀ p ∈ H, (R p).card = 5)
    (hExtra : ∀ p ∈ H, (∑ x ∈ R p, (bareContacts G H x - 1)) ≤ 2) : False := by
  have h := retained_rows_weighted_budget hLow R (Subset.rfl : H ⊆ H) hR
  have hs : (∑ p ∈ H, bareContacts G L p) = 91 := by
    calc
      _ = ∑ _p ∈ H, (7 : ℕ) := sum_congr rfl hSpokes
      _ = _ := by rw [sum_const,smul_eq_mul,hH]
  have hr : (∑ p ∈ H, (R p).card) = 65 := by
    calc
      _ = ∑ _p ∈ H, (5 : ℕ) := sum_congr rfl hSize
      _ = _ := by rw [sum_const,smul_eq_mul,hH]
  have hc := sum_le_sum hExtra
  rw [sum_const,smul_eq_mul,hH] at hc
  rw [hs,hr,hL] at h
  omega

#print axioms retained_rows_weighted_budget
#print axioms weighted_retained_rows_impossible
end Erdos151.Order67
