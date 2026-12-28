import SeriesPrice

/- Standalone proof candidate for the proposed potential. No endpoint imports
   this file. The local workspace did not include the Lean toolchain. -/
namespace Erdos151.RamseyRelative
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive
open scoped Classical
noncomputable section

-- A rational slope u/d, represented after multiplication by d.
def charge (q : ℕ) (β d u e : ℤ) : ℤ :=
  min (d * (2*e)) (min (d*e + u*11)
    (d * min e (β-8) + u*((q-1 : ℕ) : ℤ)))

variable {n C q : ℕ} {G : SimpleGraph (Fin n)} {P T : Finset (Fin n)}
  {x z : Fin n} {β d u : ℤ}

private theorem combine {e E E' L L' a b : ℤ}
    (hd : 0 ≤ d) (hu : 0 ≤ u) (nn : 0 ≤ e)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (sa : L' + 1 + 11*a ≤ L) (sb : L' + 1 + ((q-1 : ℕ):ℤ)*b ≤ L)
    (drop : E' + 8 + 2*e - e*a - max 0 (e-(β-8))*b ≤ E) :
    d*(E'+8) + u*(L'+1) + charge q β d u e ≤ d*E + u*L := by
  unfold charge
  by_cases h : b = 1
  · rw [h, mul_one] at sb drop
    have cost : E'+8+min e (β-8) ≤ E := by
      rcases show a = 0 ∨ a = 1 by omega with j | j <;>
        simp only [j, mul_zero, mul_one] at drop <;> omega
    have c := Int.mul_le_mul_of_nonneg_left cost hd
    have l := Int.mul_le_mul_of_nonneg_left sb hu
    have m := (min_le_right (d*(2*e))
      (min (d*e + u*11) (d * min e (β-8) + u*((q-1 : ℕ):ℤ)))).trans (min_le_right _ _)
    linarith only [c, l, m]
  have zero : b = 0 := by omega
  rw [zero, mul_zero] at drop
  rcases show a = 0 ∨ a = 1 by omega with j | j
  · rw [j, mul_zero] at sa drop
    have c := Int.mul_le_mul_of_nonneg_left (show E'+8+2*e ≤ E by omega) hd
    have l := Int.mul_le_mul_of_nonneg_left (show L'+1 ≤ L by omega) hu
    have m := min_le_left (d*(2*e))
      (min (d*e + u*11) (d * min e (β-8) + u*((q-1 : ℕ):ℤ)))
    linarith only [c, l, m]
  · rw [j, mul_one] at sa drop
    have c := Int.mul_le_mul_of_nonneg_left (show E'+8+e ≤ E by omega) hd
    have l := Int.mul_le_mul_of_nonneg_left sa hu
    have m := (min_le_right (d*(2*e))
      (min (d*e + u*11) (d * min e (β-8) + u*((q-1 : ℕ):ℤ)))).trans (min_le_left _ _)
    linarith only [c, l, m]

theorem potential_step (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (hx : Live G P x) (hd : 0 ≤ d) (hu : 0 ≤ u) :
    d*(energy G (P.erase x)+8) + u*(((liveSet G (P.erase x)).card : ℤ)+1)
      + charge q β d u (extraAt G P x) ≤
    d*energy G P + u*((liveSet G P).card : ℤ) := by
  obtain ⟨a,b,ha,hb,sa,sb,drop⟩ := excess_step h4 sz fl hx le_rfl
  have nn := (deficit_bounds h4 cap (mem_filter.mpr ⟨hx.mem,hx⟩ : x ∈ liveSet G P)).1
  apply combine (a := (a : ℤ)) (b := (b : ℤ)) hd hu nn (by omega) (by omega)
  · exact_mod_cast sa
  · exact_mod_cast sb
  · exact drop

theorem potential_suffix {k : ℕ} {p : ℤ} {D : Fin n → Finset (Fin n)}
    (s : Series C q β G T z D P k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (hd : 0 ≤ d) (hu : 0 ≤ u) :
    d*(β + 8*(k:ℤ)) + u*((q:ℤ)+k) +
      (∑ y ∈ P \ T, charge q β d u (extraAt G (D y) y)) ≤
    d*energy G P + u*((liveSet G P).card : ℤ) := by
  induction s with
  | stop hz lo en eq =>
    have c := Int.mul_le_mul_of_nonneg_left en hd
    have l := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr lo) hu
    simpa using add_le_add c l
  | @step P i x p hx least eq next ih =>
    have step := potential_step h4 cap sz fl hx hd hu
    have h : x ∈ P \ T := mem_sdiff.mpr ⟨hx.mem,fun t =>
      (mem_erase.mp (next.last.1 t)).1 rfl⟩
    rw [← add_sum_erase _ _ h, show (P \ T).erase x = P.erase x \ T by
      apply Finset.ext; intro y; simp only [mem_sdiff,mem_erase,and_assoc], eq]
    push_cast
    linarith only [ih, step]

#print axioms potential_step
#print axioms potential_suffix
end
end Erdos151.RamseyRelative
