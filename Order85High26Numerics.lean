import Order85Numerics

namespace Order85Numerics.High26

/-- The signed supporting line is on comparison degrees. The deletion
recurrence depends only on the two nonnegative weights. -/
structure Prices where
  floor : Nat
  slope : Int
  intercept : Int
  inactiveSlope : Int
  inactiveIntercept : Int
  baselineSlope : Nat
  baselineIntercept : Nat

def Prices.weight (k : Nat) (r : Prices) : Nat := (((84-k : Nat) : Int)-2*r.slope).toNat

def Prices.loss (r : Prices) : Nat := (4*(r.inactiveSlope-r.slope)).toNat

def verifyRow (rows : Nat → Prod Nat Nat) (k : Nat) (weight loss : Nat) (j : Nat) : Bool :=
  decide ((rows j).1 = bound k j+1) &&
  (List.range (bound k j+1)).all fun g =>
    (decide (g ≠ 0 → value rows j g ≤ value rows j (g-1))) &&
    if j = 0 then
      decide (value rows 0 g ≤ weight * (28-2*min 6 (g/27)))
    else
      (List.range (min 6 (g/(27+j))+1)).all fun s =>
        (List.range (7-s)).all fun b =>
          decide (value rows j g + loss*b ≤ weight*(40-4*s) +
            value rows (j-1) (g+14-2*s-b))

def checkEntry (rows : Nat → Prod Nat Nat) (k : Nat) (weight loss : Nat) (j g : Nat) : Bool :=
  (decide (g ≠ 0 → value rows j g ≤ value rows j (g-1))) &&
  if j = 0 then
    decide (value rows 0 g ≤ weight * (28-2*min 6 (g/27)))
  else
    (List.range (min 6 (g/(27+j))+1)).all fun s =>
      (List.range (7-s)).all fun b =>
        decide (value rows j g + loss*b ≤ weight*(40-4*s) +
          value rows (j-1) (g+14-2*s-b))

def rowSlice (rows : Nat → Prod Nat Nat) (k : Nat) (weight loss : Nat) (j start len : Nat) : Bool :=
  (List.range' start len).all (checkEntry rows k weight loss j)

theorem verifyRow_of_slices {rows k weight loss j b} (size : (rows j).1 = bound k j+1)
    (cover : bound k j+1 ≤ b*16)
    (checked : ∀ i, i < b → rowSlice rows k weight loss j (i*16) 16 = true) :
    verifyRow rows k weight loss j = true := by
  have h := coverSlices (f := checkEntry rows k weight loss j) (by decide : 0 < 16) cover checked
  change (decide ((rows j).1 = bound k j+1) &&
    (List.range (bound k j+1)).all (checkEntry rows k weight loss j)) = true
  rw [h]
  simp [size]

structure Potential (k weight loss : Nat) where
  rows : Nat → Prod Nat Nat
  checked : ∀ j, j ≤ k → verifyRow rows k weight loss j = true

theorem Potential.row {k weight loss} (C : Potential k weight loss) {j g : Nat}
    (hj : j ≤ k) (hg : g ≤ bound k j) :
    (decide (g ≠ 0 → value C.rows j g ≤ value C.rows j (g-1)) &&
      if j = 0 then
        decide (value C.rows 0 g ≤ weight * (28-2*min 6 (g/27)))
      else
        (List.range (min 6 (g/(27+j))+1)).all (fun s =>
          (List.range (7-s)).all (fun b =>
            decide (value C.rows j g + loss*b ≤ weight*(40-4*s) +
              value C.rows (j-1) (g+14-2*s-b))))) = true := by
  have h := (Bool.and_eq_true_iff.mp (C.checked j hj)).2
  exact List.all_eq_true.mp h g (List.mem_range.mpr (by omega))

theorem Potential.inBounds {k weight loss} (C : Potential k weight loss) {j g : Nat}
    (hj : j ≤ k) (hg : g ≤ bound k j) :
    g < (C.rows j).1 := by
  have h := of_decide_eq_true (Bool.and_eq_true_iff.mp (C.checked j hj)).1
  omega

theorem Potential.base {k weight loss} (C : Potential k weight loss) {g : Nat}
    (hg : g ≤ bound k 0) :
    value C.rows 0 g ≤ weight * (28-2*min 6 (g/27)) := by
  have h := (Bool.and_eq_true_iff.mp (C.row (Nat.zero_le k) hg)).2
  exact of_decide_eq_true (by simpa using h)

theorem Potential.step {k weight loss} (C : Potential k weight loss) {j g s b : Nat}
    (hj : j < k) (hg : g ≤ bound k (j+1)) (hs : s ≤ min 6 (g/(28+j)))
    (hb : s+b ≤ 6) :
    value C.rows (j+1) g + loss*b ≤ weight*(40-4*s) +
      value C.rows j (g+14-2*s-b) := by
  have h := (Bool.and_eq_true_iff.mp (C.row (show j+1 ≤ k by omega) hg)).2
  simp only [if_neg (by omega : j+1 ≠ 0), Nat.add_sub_cancel, show 27+(j+1) = 28+j by omega] at h
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h s
    (List.mem_range.mpr (by omega))) b (List.mem_range.mpr (by omega)))

theorem Potential.antitone {k weight loss} (C : Potential k weight loss) {j x y : Nat}
    (hj : j ≤ k) (hxy : x ≤ y) (hy : y ≤ bound k j) :
    value C.rows j y ≤ value C.rows j x := by
  induction y with
  | zero =>
    obtain rfl : x = 0 := by omega
    exact Nat.le_refl _
  | succ y ih =>
    by_cases eq : x = y+1
    · subst x
      exact Nat.le_refl _
    · have h := of_decide_eq_true (Bool.and_eq_true_iff.mp (C.row hj hy)).1
      have step := h (by omega)
      rw [Nat.add_sub_cancel] at step
      exact Nat.le_trans step (ih (by omega) (by omega))


theorem Potential.ofCertificate {k r} (C : Order85Numerics.Certificate k r) :
    Nonempty (Potential k (Order85Numerics.weight k r) (Order85Numerics.loss r)) :=
  ⟨⟨C.rows, C.checked⟩⟩

def marginAt (k : Nat) (r : Prices) (g z : Nat) (value : Int) : Bool :=
  let d := 18+8*(k : Int)+(g : Int)+(z : Int)
  let y := (4988-18*d)/28
  let upper := 1700+2*y-d
  decide (0 ≤ y →
    4*(r.floor : Int)+40*((k : Int)+1)-2*(z : Int)-2*Order85Numerics.allowance k g ≤ upper →
    ((k = 25 ∧ g = 0 ∧ z = 0) ∨
      (r.weight k : Int)*upper <
        4*(((84-k : Nat) : Int)*r.intercept+(r.inactiveIntercept-r.intercept)*26)+
          (r.loss : Int)*(260+y)+value-(2*(r.weight k : Int)-r.loss)*(z : Int)))

def marginSlice (k : Nat) (r : Prices) (rows : Nat → Prod Nat Nat)
    (start len : Nat) : Bool :=
  (List.range' start len).all fun g =>
    (List.range (bound k k + 1 - g)).all fun z =>
      marginAt k r g z (value rows k g)

structure Certificate (k : Nat) (r : Prices) where
  potential : Potential k (r.weight k) r.loss
  margins : (List.range (bound k k+1)).all (fun g =>
    (List.range (bound k k+1-g)).all fun z =>
      marginAt k r g z (value potential.rows k g)) = true

theorem margins_of_slices {k r rows b} (cover : bound k k+1 ≤ b*4)
    (checked : ∀ i, i < b → marginSlice k r rows (i*4) 4 = true) :
    (List.range (bound k k+1)).all (fun g =>
      (List.range (bound k k+1-g)).all fun z =>
        marginAt k r g z (value rows k g)) = true :=
  coverSlices (by decide : 0 < 4) cover checked

theorem Certificate.margin {k r} (C : Certificate k r) {g z : Nat}
    (hg : g+z ≤ bound k k) :
    marginAt k r g z (value C.potential.rows k g) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp C.margins g (List.mem_range.mpr (by omega)))
    z (List.mem_range.mpr (by omega))

/-- At the exceptional endpoint the two separate integer edge bounds
force tightness and a congruence on the payment. -/
theorem depth25_exception (p J e₀ e₁ : Int)
    (paid : 710 ≤ p) (floor : 776+p ≤ 1558)
    (width : 2*(e₀+e₁)+p ≤ 1558)
    (left : 12961-13*J ≤ 61*e₀) (right : 12961-13*J ≤ 61*e₁)
    (pay : 43192 ≤ 61*p-52*J) (extra : 8486 ≤ 12*p-11*J) : False := by
  let e := min e₀ e₁
  have h₀ : e ≤ e₀ := Int.min_le_left _ _
  have h₁ : e ≤ e₁ := Int.min_le_right _ _
  have hc : 12961-13*J ≤ 61*e := by
    by_cases h : e₀ ≤ e₁
    · simpa [e, Int.min_eq_left h] using left
    · simpa [e, Int.min_eq_right (by omega : e₁ ≤ e₀)] using right
  have hwidth : 4*e+p = 1558 := by omega
  have hside : 61*e = 12961-13*J := by omega
  have hpay : p ≤ 778 := by omega
  have hcong : (p-726) % 52 = 0 := by omega
  omega

end Order85Numerics.High26
