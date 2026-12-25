import GeneralCap14Restriction
import GeneralCap14SmallPrices
import GeneralCap14Boundary
import GeneralWitnessOrder

/-!
The scalar estimate on every nonempty active support. For a support
of size 27 to 32 the same price combines the two contact orientations
with the averaged comparison at 26 retained active positions.
This proof does not invoke the cap-14 exclusion.
-/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical

noncomputable section

variable {n : ℕ} {G Q : SimpleGraph (Fin n)} {P S : Finset (Fin n)} {x : Fin n}

/-- Pay only eight units on the individual witness. Sixteen are
charged on the entire active graph, possibly from different witnesses. -/
def jointBudget (n s : ℕ) : ℤ :=
  n * inactivePrice s + (15816 - inactivePrice s) * s -
  11*(24 + 4*((n : ℤ)-85)*s) - 812*16

def supportTest (n s : ℕ) : Bool :=
  let p := orderedPairs s
  let a := p - orderedPairs 26
  let f := (supportFloor (n+26-s) : ℤ)
  decide (0 < p ∧ 0 ≤ a ∧ 16*a ≤ 6*p ∧
    4*p*jointBudget n s <
      182*((32*f+96+4921-100*((n : ℤ)-85))*p + 8*a*(20*(s : ℤ)-16)))

theorem support_checked :
    (List.range 5).all (fun i => (List.range 6).all fun j =>
      supportTest (85+i) (27+j)) = true := by decide +kernel

/-- Eliminate width while retaining the scalar demand. -/
theorem price_to_scalar {s : ℕ} {D X E W : ℤ} (test : supportTest n s = true)
    (low : 16 ≤ E) (le : E ≤ D)
    (cmp : (orderedPairs s - orderedPairs 26) * (20 * (s : ℤ) + E - 2*D) ≤
      orderedPairs s * (W - 4*(supportFloor (n+26-s) : ℤ)))
    (paid : 364*W + 1092*D + 1274*X ≤ jointBudget n s) :
    28*X + 18*D + 100*((n : ℤ)-85) ≤ 4920 := by
  unfold supportTest at test
  dsimp only at test
  obtain ⟨pos,sign,up,price⟩ := of_decide_eq_true test
  have a := mul_le_mul_of_nonneg_left low sign
  have b := mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr (low.trans le))
  have c := mul_le_mul_of_nonneg_left paid pos.le
  by_contra! bad
  have above := mul_le_mul_of_nonneg_left
    (show 4921 ≤ 28*X + 18*D + 100*((n : ℤ)-85) by omega) pos.le
  linarith only [a,b,c,cmp,price,above]

theorem joint_price (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (w : Witness G Q) (high : 27 ≤ supportSize G) (small : supportSize G ≤ 32)
    (e : 16 ≤ exc (J G)) :
    364*graphWidth G + 1092*D14 G + 1274*X14 G ≤ jointBudget n (supportSize G) := by
  have charge := CutPrice.bound _ (supportPrice_checked high small) h4 cap w (by exact le_rfl)
  dsimp only [supportPrice] at charge
  have ex := (intrinsic_floors h4 w).2
  unfold jointBudget
  linarith only [charge,ex,e]

theorem scalar_small (lo : 85 ≤ n) (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (w : Witness G Q) (size : OrderFloor G 27) (low : 16 ≤ exc (J G))
    (small : supportSize G ≤ 32) :
    28*X14 G + 18*D14 G + 100*((n : ℤ)-85) ≤ 4920 := by
  have high := (size Q w).trans w.order_le_supportSize
  have hi := order_upper h4 cap w
  have price := joint_price h4 cap w high small low
  have comp := support_comparison (t := 26) cap size (by decide) (by decide) (by omega)
    (supportFloor_valid (by omega) (by omega))
  have test := List.all_eq_true.mp support_checked (n-85) (List.mem_range.mpr (by omega))
  have t := List.all_eq_true.mp test (supportSize G - 27) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo,Nat.add_sub_of_le high] at t
  have le := debt_energy (P := univ) h4 cap
  rw [energy_root,debt_root] at le
  exact price_to_scalar t low le comp price

/-- A scalar bound for every host with at least one witness. In the
large cases the two cut estimates alone suffice. -/
theorem scalar_of_energy (lo : 85 ≤ n) (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (w : Witness G Q) (size : OrderFloor G 27) (e : 16 ≤ exc (J G)) :
    28*X14 G + 18*D14 G + 100*((n : ℤ)-85) ≤ 4920 := by
  by_cases small : supportSize G ≤ 32
  · exact scalar_small lo h4 cap w size e small
  have ex := (intrinsic_floors h4 w).2
  have h := mul_le_mul_of_nonneg_left (show (33 : ℤ) ≤ supportSize G by omega)
    (show (0:ℤ) ≤ 4*(n-85) by omega)
  have sn : supportSize G ≤ n := by
    change (activeSet G).card ≤ n
    simpa using card_le_univ (activeSet G)
  by_cases large : 36 ≤ supportSize G
  · have test := scalar36.bound scalar36_checked h4 cap w large
    dsimp only [scalar36] at test
    omega
  by_cases medium : 34 ≤ supportSize G
  · have test := scalar34.bound scalar34_checked h4 cap w medium
    dsimp only [scalar34] at test
    omega
  have test := scalar33.bound scalar33_checked h4 cap w (by change 33 ≤ _; omega)
  dsimp only [scalar33] at test
  omega

/-- One proof uses the independent order and density estimates.
It does not use the width upper price or any deletion step. -/
theorem scalar_of_witness (lo : 85 ≤ n) (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (w : Witness G Q) :
    28*X14 G + 18*D14 G + 100*((n : ℤ)-85) ≤ 4920 := by
  obtain ⟨size,high⟩ := cap14_witness_floors lo h4 cap
  exact scalar_of_energy lo h4 cap w size ((high Q w).trans (energy_witness h4 w))

/-- The other proof uses just the order floor. No new intrinsic
density estimate or completed deletion walk is needed. -/
theorem scalar_of_order (lo : 85 ≤ n) (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (w : Witness G Q) (size : OrderFloor G 27) :
    28*X14 G + 18*D14 G + 100*((n : ℤ)-85) ≤ 4920 :=
  scalar_of_energy lo h4 cap w size (active_energy_sixteen lo h4 cap w)

/-- At order 85 this improves the requested active bare-incidence
inequality by 68 units before division by 18. -/
theorem bare_target_of_witness (lo : 85 ≤ n) (h4 : G.CliqueFree 4)
    (cap : graphCap G 14) (w : Witness G Q) :
    108*(supportSize G : ℤ) + 28*X14 G + 100*((n : ℤ)-85) - 4920 ≤ 18*B G := by
  have := scalar_of_witness lo h4 cap w
  unfold D14 at this
  omega

/-- At the literal cap the scalar statement distinguishes the two
colourability cases. This equivalence by itself asserts no existence. -/
theorem scalar_iff_noncolourable (lo : 85 ≤ n) (hi : n ≤ 97) (h4 : G.CliqueFree 4)
    (cap : graphCap G 14) :
    28*X14 G + 18*D14 G ≤ (((n+1)*(n-27) : ℕ) : ℤ) ↔ ¬ Colourable G := by
  constructor
  · exact fun bound good => (colourable_scalar_fails lo hi h4 cap good).not_ge bound
  intro bad
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp bad
  have := scalar_of_witness lo h4 cap w
  have := contact_target lo
  omega

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand

namespace Erdos151.GeneralLower.PaidDeletion

open Erdos151.General Erdos151.GeneralContactEstimates DirectBand

/-- Noncolourability follows at the actual safe-set cap. The scalar
estimate uses the order floor and the aggregate energy estimate,
without invoking either exclusion or the individual excess-sixteen bound. -/
theorem scalar_contact_of_actual_cap {n : ℕ} {G : SimpleGraph (Fin n)} (lo : 85 ≤ n)
    (h4 : G.CliqueFree 4) (cap14 : safeSetCap n = 14) (cap : graphCap G (safeSetCap n)) :
    CoreBand.ScalarContact G := by
  have bad := not_colourable_of_cap (by unfold safeSetCap at cap14; omega) cap
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp bad
  rw [cap14] at cap
  have scalar := scalar_of_order lo h4 cap w (order_floor_twenty_seven lo h4 cap)
  have rhs := contact_target lo
  unfold CoreBand.ScalarContact
  rw [← X14_eq cap14,← D14_eq cap14]
  change 28*X14 G + 18*D14 G ≤ (((n+1)*(n-27) : ℕ) : ℤ)
  omega

end Erdos151.GeneralLower.PaidDeletion
