import Order67G11SevenScan
import Order67G11SevenColourScan

/-! The population is quadratic in the heavy count with nonnegative
quadratic coefficient, so on the range `0 ≤ x ≤ 9` its maximum is at
an endpoint. -/
namespace Erdos151.Order67.G11.Nine
open Band

private theorem max_add_const_left (c a b : Int) :
    max (c + a) (c + b) = c + max a b := by
  by_cases h : a ≤ b
  · have hc : c + a ≤ c + b := by omega
    simp [max_eq_right h, max_eq_right hc]
  · have hc : c + b ≤ c + a := by
      have : b ≤ a := le_of_not_ge h
      omega
    simp [max_eq_left (le_of_not_ge h), max_eq_left hc]

private theorem max_add_const_right (a b c : Int) :
    max (a + c) (b + c) = max a b + c := by
  simpa [add_comm] using max_add_const_left c a b

theorem band_population_le_endpoints (T : Band.Certificate) (K r x : Nat) (hx : x ≤ 9) :
    Band.population T K x r ≤
      max (Band.population T K 0 r) (Band.population T K 9 r) := by
  have hx0 : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
  have hx9 : (x : Int) ≤ 9 := by exact_mod_cast hx
  have hquad : 4 * (x : Int) * ((x : Int) - 1) ≤ 32 * (x : Int) := by nlinarith
  have hmul : (T.L.mu : Int) * (4 * (x : Int) * ((x : Int) - 1)) ≤
      (T.L.mu : Int) * (32 * (x : Int)) :=
    mul_le_mul_of_nonneg_left hquad (Int.natCast_nonneg T.L.mu)
  let C : Int := 67 * T.low + (K : Int) * (T.high - T.low) +
      (T.L.nu : Int) * (4 * (r : Int) * ((r : Int) - 9) - 50) - (r : Int) * T.core
  let s : Int := 32 * (T.L.mu : Int) - T.theta
  have ex (y : Nat) : Band.population T K y r =
      C + (T.L.mu : Int) * (4 * (y : Int) * ((y : Int) - 1)) - (y : Int) * T.theta := by
    unfold Band.population globalCost
    dsimp [C]
    ring
  have hstep : (T.L.mu : Int) * (4 * (x : Int) * ((x : Int) - 1)) - (x : Int) * T.theta ≤
      (x : Int) * s := by
    dsimp [s]
    have hring : (T.L.mu : Int) * (32 * (x : Int)) - (x : Int) * T.theta =
        (x : Int) * (32 * (T.L.mu : Int) - T.theta) := by ring
    linarith [hmul, hring]
  have hlin : (x : Int) * s ≤ max 0 (9 * s) := by
    by_cases hs : 0 ≤ s
    · have hle := mul_le_mul_of_nonneg_right hx9 hs
      exact le_trans hle (le_max_right _ _)
    · have hsneg : s ≤ 0 := le_of_not_ge hs
      have hle := mul_nonpos_of_nonneg_of_nonpos hx0 hsneg
      exact le_trans hle (le_max_left _ _)
  rw [ex x, ex 0, ex 9]
  have h0 : C + 0 =
      C + (T.L.mu : Int) * (4 * ((0 : Nat) : Int) * (((0 : Nat) : Int) - 1)) -
        ((0 : Nat) : Int) * T.theta := by ring
  have h9 : C + 9 * s =
      C + (T.L.mu : Int) * (4 * ((9 : Nat) : Int) * (((9 : Nat) : Int) - 1)) -
        ((9 : Nat) : Int) * T.theta := by
    dsimp [s]
    ring
  calc
    C + (T.L.mu : Int) * (4 * (x : Int) * ((x : Int) - 1)) - (x : Int) * T.theta
        ≤ C + (x : Int) * s := by linarith [hstep]
    _ ≤ C + max 0 (9 * s) := by linarith [hlin]
    _ = max (C + 0) (C + 9 * s) := (max_add_const_left C 0 (9 * s)).symm
    _ = max (C + (T.L.mu : Int) * (4 * ((0 : Nat) : Int) * (((0 : Nat) : Int) - 1)) -
        ((0 : Nat) : Int) * T.theta)
      (C + (T.L.mu : Int) * (4 * ((9 : Nat) : Int) * (((9 : Nat) : Int) - 1)) -
        ((9 : Nat) : Int) * T.theta) := by rw [h0, h9]

theorem extended_population_le_endpoints (T : TwentyFive.Offer) (zRate zFloor : Nat)
    (r : TwentyFive.Requirement) (x : Nat) (hx : x ≤ 9) :
    Extended.population 26 T zRate r zFloor x ≤
      max (Extended.population 26 T zRate r zFloor 0)
          (Extended.population 26 T zRate r zFloor 9) := by
  let C : Int := -(T.scale : Int) * (r.target : Int) - 8 * (T.outside : Int) +
      (T.tri : Int) * (r.triCap : Int) + (T.odd : Int) * (r.oddCap : Int) -
      Int.ofNat (zRate * zFloor)
  have ex (y : Nat) : Extended.population 26 T zRate r zFloor y =
      Band.population T.base 26 y 21 + C := by
    unfold Extended.population TwentyFive.population
    dsimp [C]
    change Band.population T.base 26 y 21 - (T.scale : Int) * (r.target : Int) -
      8 * (T.outside : Int) + (T.tri : Int) * (r.triCap : Int) +
      (T.odd : Int) * (r.oddCap : Int) - Int.ofNat (zRate * zFloor) = _
    simp only [Int.ofNat_eq_natCast, Nat.cast_mul]
    ring
  have h := band_population_le_endpoints T.base 26 21 x hx
  rw [ex x, ex 0, ex 9, max_add_const_right]
  linarith [h]

theorem colour_population_le_endpoints (T : TwentyFive.Colour.Offer) (zRate zFloor : Nat)
    (x : Nat) (hx : x ≤ 9) :
    Seven.Colour.population 26 T zRate zFloor x ≤
      max (Seven.Colour.population 26 T zRate zFloor 0)
          (Seven.Colour.population 26 T zRate zFloor 9) := by
  let C : Int := -((Seven.Colour.unit T : Nat) : Int) * 38685 -
      Int.ofNat (zRate * zFloor)
  have ex (y : Nat) : Seven.Colour.population 26 T zRate zFloor y =
      Band.population T.base 26 y 0 + C := by
    unfold Seven.Colour.population
    dsimp [C]
    change Band.population T.base 26 y 0 - ((Seven.Colour.unit T : Nat) : Int) * 38685 -
      Int.ofNat (zRate * zFloor) = _
    simp only [Int.ofNat_eq_natCast, Nat.cast_mul]
    ring
  have h := band_population_le_endpoints T.base 26 0 x hx
  rw [ex x, ex 0, ex 9, max_add_const_right]
  linarith [h]

end Erdos151.Order67.G11.Nine
