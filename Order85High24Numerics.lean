import Order85High26Numerics

/-! Literal potential checks with a selected-slack ceiling of five. -/
namespace Order85Numerics.High24

open High26 (Prices)

def verifyRow (rows : Nat → Prod Nat Nat) (k : Nat) (weight loss : Nat) (j : Nat) : Bool :=
  decide ((rows j).1 = bound k j+1) &&
  (List.range (bound k j+1)).all fun g =>
    (decide (g ≠ 0 → value rows j g ≤ value rows j (g-1))) &&
    if j = 0 then
      decide (value rows 0 g ≤ weight * (28-2*min 5 (g/27)))
    else
      (List.range (min 5 (g/(27+j))+1)).all fun s =>
        (List.range (7-s)).all fun b =>
          decide (value rows j g + loss*b ≤ weight*(40-4*s) +
            value rows (j-1) (g+14-2*s-b))

def checkEntry (rows : Nat → Prod Nat Nat) (k : Nat) (weight loss : Nat) (j g : Nat) : Bool :=
  (decide (g ≠ 0 → value rows j g ≤ value rows j (g-1))) &&
  if j = 0 then
    decide (value rows 0 g ≤ weight * (28-2*min 5 (g/27)))
  else
    (List.range (min 5 (g/(27+j))+1)).all fun s =>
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
        decide (value C.rows 0 g ≤ weight * (28-2*min 5 (g/27)))
      else
        (List.range (min 5 (g/(27+j))+1)).all (fun s =>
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
    value C.rows 0 g ≤ weight * (28-2*min 5 (g/27)) := by
  have h := (Bool.and_eq_true_iff.mp (C.row (Nat.zero_le k) hg)).2
  exact of_decide_eq_true (by simpa using h)

theorem Potential.step {k weight loss} (C : Potential k weight loss) {j g s b : Nat}
    (hj : j < k) (hg : g ≤ bound k (j+1)) (hs : s ≤ min 5 (g/(28+j)))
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


/-- A verified six-slack row is also a lower potential for the
five-slack domain. Reuse it wherever it already gives a strict margin. -/
def Potential.ofSix {k weight loss : Nat} (C : High26.Potential k weight loss) :
    Potential k weight loss where
  rows := C.rows
  checked := by
    intro j hj
    apply Bool.and_eq_true_iff.mpr
    have size := (Bool.and_eq_true_iff.mp (C.checked j hj)).1
    refine ⟨size, List.all_eq_true.mpr ?_⟩
    intro g hg
    have gb : g ≤ bound k j := by have := List.mem_range.mp hg; omega
    have h := Bool.and_eq_true_iff.mp (C.row hj gb)
    apply Bool.and_eq_true_iff.mpr
    refine ⟨h.1, ?_⟩
    by_cases zero : j = 0
    · subst j
      simp only [if_pos rfl] at h ⊢
      apply decide_eq_true
      have prev := of_decide_eq_true h.2
      have small : min 5 (g/27) ≤ min 6 (g/27) := by omega
      exact Nat.le_trans prev (Nat.mul_le_mul_left _ (by omega))
    · simp only [if_neg zero] at h ⊢
      apply List.all_eq_true.mpr
      intro s hs
      have small : min 5 (g/(27+j)) ≤ min 6 (g/(27+j)) := by omega
      have old : s ∈ List.range (min 6 (g/(27+j))+1) := by
        have := List.mem_range.mp hs
        exact List.mem_range.mpr (by omega)
      exact List.all_eq_true.mp h.2 s old

def marginAt (k : Nat) (r : Prices) (g z : Nat) (value : Int) : Bool :=
  let d := 18+8*(k : Int)+(g : Int)+(z : Int)
  let y := (4988-18*d)/28
  let upper := 1700+2*y-d
  decide (0 ≤ y →
    4*(r.floor : Int)+40*((k : Int)+1)-2*(z : Int)-2*Order85Numerics.allowance k g ≤ upper →
    ((r.weight k : Int)*upper <
        4*(((84-k : Nat) : Int)*r.intercept+(r.inactiveIntercept-r.intercept)*24)+
          (r.loss : Int)*(240+y)+value-(2*(r.weight k : Int)-r.loss)*(z : Int)))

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

end Order85Numerics.High24
