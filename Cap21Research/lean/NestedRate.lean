import Bid179
import Lines173_1
import Lines173_10
import Lines173_19

namespace Erdos151.Cap21.Nested
open Finset Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.GeneralAllowance Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

theorem precise {m : ℕ} {c : Data} {f : ℕ → ℤ} (v : Valid c m)
    (h : (List.range 22).all fun d => decide (0 ≤ 16*f d + cost c m d)) :
    GoodLine m f := by
  intro n S G size tf sup cap
  have le := comparison v size tf sup cap
  have pt (x) (hx : x ∈ S) : (0 : ℤ) ≤ 16*f (graphDegree G x) + cost c m (graphDegree G x) :=
    of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_range.mpr
      (Nat.lt_succ_of_le (reduce size tf sup cap hx).1)))
  have t := Finset.sum_nonneg pt
  rw [sum_add_distrib,← mul_sum] at t
  omega


def fine8 := unpack 0x80000E3C800006777FFFFE5D7FFFF5FD7FFFED287FFFE3A57FFFD9A67FFFCEF67FFFC3B47FFFB79E7FFFAB127FFF9DFC7FFF90007FFF81577FFF71DA7FFF61A67FFF50A97FFF3EEC7FCF22D37FCF13837FCF03807FCEF24D
set_option maxHeartbeats 8000000 in
theorem correct8 : GoodLine 164 fine8 := precise valid8 (by decide +kernel)

def rate (fine : Bool) (k : ℕ) : ℕ → ℤ :=
  if k = 1 then degree1 else
  if k = 2 then degree2 else
  if k = 3 then degree3 else
  if k = 4 then degree4 else
  if k = 5 then degree5 else
  if k = 6 then degree6 else
  if k = 7 then degree7 else
  if k = 8 then (if fine then fine8 else degree8) else
  if k = 9 then degree9 else
  if k = 10 then degree10 else
  if k = 11 then degree11 else
  if k = 12 then degree12 else
  if k = 13 then degree13 else
  if k = 14 then degree14 else
  if k = 15 then degree15 else
  if k = 16 then degree16 else
  if k = 17 then degree17 else
  if k = 18 then degree18 else
  if k = 19 then degree19 else
  if k = 20 then degree20 else
  if k = 21 then degree21 else
  if k = 22 then degree22 else
  if k = 23 then degree23 else
  if k = 24 then degree24 else
  if k = 25 then degree25 else
  if k = 26 then degree26 else
  if k = 27 then degree27 else
  Z (k+6)

set_option maxHeartbeats 3000000 in
theorem rate_ok (fine : Bool) (k : ℕ) :
    GoodLine (172-k) (rate fine k) ∨ rate fine k = Z (k+6) := by
  unfold rate
  by_cases h : k = 1
  · subst k; left; exact line1
  rw [if_neg h]
  by_cases h : k = 2
  · subst k; left; exact line2
  rw [if_neg h]
  by_cases h : k = 3
  · subst k; left; exact line3
  rw [if_neg h]
  by_cases h : k = 4
  · subst k; left; exact line4
  rw [if_neg h]
  by_cases h : k = 5
  · subst k; left; exact line5
  rw [if_neg h]
  by_cases h : k = 6
  · subst k; left; exact line6
  rw [if_neg h]
  by_cases h : k = 7
  · subst k; left; exact line7
  rw [if_neg h]
  by_cases h : k = 8
  · subst k; left; cases fine; exact line8; exact correct8
  rw [if_neg h]
  by_cases h : k = 9
  · subst k; left; exact line9
  rw [if_neg h]
  by_cases h : k = 10
  · subst k; left; exact line10
  rw [if_neg h]
  by_cases h : k = 11
  · subst k; left; exact line11
  rw [if_neg h]
  by_cases h : k = 12
  · subst k; left; exact line12
  rw [if_neg h]
  by_cases h : k = 13
  · subst k; left; exact line13
  rw [if_neg h]
  by_cases h : k = 14
  · subst k; left; exact line14
  rw [if_neg h]
  by_cases h : k = 15
  · subst k; left; exact line15
  rw [if_neg h]
  by_cases h : k = 16
  · subst k; left; exact line16
  rw [if_neg h]
  by_cases h : k = 17
  · subst k; left; exact line17
  rw [if_neg h]
  by_cases h : k = 18
  · subst k; left; exact line18
  rw [if_neg h]
  by_cases h : k = 19
  · subst k; left; exact line19
  rw [if_neg h]
  by_cases h : k = 20
  · subst k; left; exact line20
  rw [if_neg h]
  by_cases h : k = 21
  · subst k; left; exact line21
  rw [if_neg h]
  by_cases h : k = 22
  · subst k; left; exact line22
  rw [if_neg h]
  by_cases h : k = 23
  · subst k; left; exact line23
  rw [if_neg h]
  by_cases h : k = 24
  · subst k; left; exact line24
  rw [if_neg h]
  by_cases h : k = 25
  · subst k; left; exact line25
  rw [if_neg h]
  by_cases h : k = 26
  · subst k; left; exact line26
  rw [if_neg h]
  by_cases h : k = 27
  · subst k; left; exact line27
  rw [if_neg h]
  exact Or.inr rfl

def line (b : Bid) (fine : Bool) (k : ℕ) (tag : Bool) (d : ℕ) : ℤ :=
  (b.z:ℤ)*rate fine k d - (b.paid:ℤ)*d - (if tag then 0 else b.inactive*(d:ℤ))

#print axioms rate_ok
end
end Erdos151.Cap21.Nested
