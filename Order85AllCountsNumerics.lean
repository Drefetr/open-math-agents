import Order85High24Numerics
import Order85Feasibility
import Order85EnergyEnvelope

/-! Checked two-dimensional potentials with a separate price for excess. -/
namespace Order85Numerics.AllCounts

open High26 (Prices)

def checkEntry (rows : Nat → Prod Nat Nat) (k weight loss rho j g : Nat) : Bool :=
  if rho = 0 then High24.checkEntry rows k weight loss j g else
    decide (g ≠ 0 → value rows j g ≤ value rows j (g-1)) &&
    if j = 0 then
      decide (value rows 0 g ≤ weight*(28-2*min 5 (g/27)))
    else
      (List.range (min 5 (g/(27+j))+1)).all fun s =>
        match (List.range (7-s)).find?
            (Order85EnergyEnvelope.allows 27 18 j g (85-k+j) s) with
        | none => true
        | some e =>
          (List.range (7-s-e)).all fun b =>
            let w := e+b
            decide (value rows j g + loss*w ≤ weight*(40-4*s)+rho*e+
               value rows (j-1) (g+14-2*s-w))

def verifyRow (rows : Nat → Prod Nat Nat) (k weight loss rho j : Nat) : Bool :=
  decide ((rows j).1 = bound k j+1) &&
  (List.range (bound k j+1)).all (checkEntry rows k weight loss rho j)

def rowSlice (rows : Nat → Prod Nat Nat) (k : Nat) (weight loss rho : Nat) (j start len : Nat) : Bool :=
  (List.range' start len).all (checkEntry rows k weight loss rho j)

theorem verifyRow_of_slices {rows k weight loss rho j b} (size : (rows j).1 = bound k j+1)
    (cover : bound k j+1 ≤ b*16)
    (checked : ∀ i, i < b → rowSlice rows k weight loss rho j (i*16) 16 = true) :
    verifyRow rows k weight loss rho j = true := by
  have h := coverSlices (f := checkEntry rows k weight loss rho j) (by decide : 0 < 16) cover checked
  change (decide ((rows j).1 = bound k j+1) &&
    (List.range (bound k j+1)).all (checkEntry rows k weight loss rho j)) = true
  rw [h]
  simp [size]

structure Potential (k weight loss rho : Nat) where
  rows : Nat → Prod Nat Nat
  checked : ∀ j, j ≤ k → verifyRow rows k weight loss rho j = true

theorem Potential.row {k weight loss rho} (C : Potential k weight loss rho) {j g : Nat}
    (hj : j ≤ k) (hg : g ≤ bound k j) :
    checkEntry C.rows k weight loss rho j g = true := by
  have h := (Bool.and_eq_true_iff.mp (C.checked j hj)).2
  exact List.all_eq_true.mp h g (List.mem_range.mpr (by omega))

theorem Potential.inBounds {k weight loss rho} (C : Potential k weight loss rho) {j g : Nat}
    (hj : j ≤ k) (hg : g ≤ bound k j) :
    g < (C.rows j).1 := by
  have h := of_decide_eq_true (Bool.and_eq_true_iff.mp (C.checked j hj)).1
  omega

theorem Potential.base {k weight loss rho} (C : Potential k weight loss rho) {g : Nat}
    (hg : g ≤ bound k 0) :
    value C.rows 0 g ≤ weight*(28-2*min 5 (g/27)) := by
  have h := C.row (Nat.zero_le k) hg
  unfold checkEntry High24.checkEntry at h
  split at h <;> exact of_decide_eq_true (by simpa using (Bool.and_eq_true_iff.mp h).2)

theorem Potential.step {k weight loss rho} (C : Potential k weight loss rho)
    {j g s e w : Nat} (hj : j < k) (hg : g ≤ bound k (j+1))
    (hs : s ≤ min 5 (g/(28+j))) (ew : e ≤ w) (hw : s+w ≤ 6)
    (permit : Order85EnergyEnvelope.allows 27 18 (j+1) g (85-k+(j+1)) s e = true) :
    value C.rows (j+1) g + loss*w ≤ weight*(40-4*s) + rho*e +
      value C.rows j (g+14-2*s-w) := by
  have h := C.row (show j+1 ≤ k by omega) hg
  by_cases zero : rho = 0
  · subst rho
    change High24.checkEntry C.rows k weight loss (j+1) g = true at h
    have row := (Bool.and_eq_true_iff.mp h).2
    simp only [if_neg (by omega : j+1 ≠ 0), Nat.add_sub_cancel,
      show 27+(j+1) = 28+j by omega] at row
    simpa using of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp row s
      (List.mem_range.mpr (by omega))) w (List.mem_range.mpr (by omega)))
  · simp only [checkEntry, if_neg zero] at h
    have row := (Bool.and_eq_true_iff.mp h).2
    simp only [if_neg (by omega : j+1 ≠ 0), Nat.add_sub_cancel,
      show 27+(j+1) = 28+j by omega] at row
    have one := List.all_eq_true.mp row s (List.mem_range.mpr (by omega))
    let test := Order85EnergyEnvelope.allows 27 18 (j+1) g (85-k+(j+1)) s
    have er : e ∈ List.range (7-s) := List.mem_range.mpr (by omega)
    cases found : (List.range (7-s)).find? test with
    | none =>
      exact False.elim (List.find?_eq_none.mp found e er permit)
    | some best =>
      have earliest := (List.find?_eq_some_iff_getElem.mp found).2
      obtain ⟨i,hi,atIndex,prior⟩ := earliest
      have ib : i = best := by simpa using atIndex
      have be : best ≤ e := by
        by_cases smaller : best ≤ e
        · exact smaller
        · have reject := prior e (by omega)
          simp [test,permit] at reject
      change (match (List.range (7-s)).find? test with
        | none => true
        | some a => (List.range (7-s-a)).all fun b =>
          decide (value C.rows (j+1) g + loss*(a+b) ≤ weight*(40-4*s)+rho*a+
            value C.rows j (g+14-2*s-(a+b)))) = true at one
      rw [found] at one
      have bound := of_decide_eq_true (List.all_eq_true.mp one (w-best)
        (List.mem_range.mpr (by omega)))
      rw [Nat.add_sub_of_le (Nat.le_trans be ew)] at bound
      have scaled := Nat.mul_le_mul_left rho be
      omega

theorem Potential.antitone {k weight loss rho} (C : Potential k weight loss rho) {j x y : Nat}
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
    · have elem := C.row hj hy
      have h : y+1 ≠ 0 → value C.rows j (y+1) ≤ value C.rows j (y+1-1) := by
        unfold checkEntry High24.checkEntry at elem
        split at elem <;> exact of_decide_eq_true (Bool.and_eq_true_iff.mp elem).1
      have step := h (by omega)
      rw [Nat.add_sub_cancel] at step
      exact Nat.le_trans step (ih (by omega) (by omega))



def Potential.ofUnpriced {k weight loss} (C : High24.Potential k weight loss) :
    Potential k weight loss 0 where
  rows := C.rows
  checked := C.checked
def marginAt (k : Nat) (r : Prices) (rho : Nat) (g z : Nat) (value : Int) : Bool :=
  let d := 18+8*(k : Int)+(g : Int)+(z : Int)
  let y := (4988-18*d)/28
  let upper := 1700+2*y-d
  decide (0 ≤ y →
    4*(r.floor : Int)+40*((k : Int)+1)-2*(z : Int)-2*Order85Numerics.allowance k g ≤ upper →
    ((r.weight k : Int)*upper <
        4*(((84-k : Nat) : Int)*r.intercept)+
          (r.loss : Int)*y+value-(2*(r.weight k : Int)-r.loss+rho)*(z : Int))) ||
    !Order85Feasibility.feasible 27 18 k g z 85

def marginSlice (k : Nat) (r : Prices) (rho : Nat) (rows : Nat → Prod Nat Nat)
    (start len : Nat) : Bool :=
  (List.range' start len).all fun g =>
    (List.range (bound k k + 1 - g)).all fun z =>
      marginAt k r rho g z (value rows k g)

structure Certificate (k : Nat) (r : Prices) (rho : Nat) where
  potential : Potential k (r.weight k) r.loss rho
  margins : (List.range (bound k k+1)).all (fun g =>
    (List.range (bound k k+1-g)).all fun z =>
      marginAt k r rho g z (value potential.rows k g)) = true

theorem margins_of_slices {k r rho rows b} (cover : bound k k+1 ≤ b*4)
    (checked : ∀ i, i < b → marginSlice k r rho rows (i*4) 4 = true) :
    (List.range (bound k k+1)).all (fun g =>
      (List.range (bound k k+1-g)).all fun z =>
        marginAt k r rho g z (value rows k g)) = true :=
  coverSlices (by decide : 0 < 4) cover checked

theorem Certificate.margin {k r rho} (C : Certificate k r rho) {g z : Nat}
    (hg : g+z ≤ bound k k) :
    marginAt k r rho g z (value C.potential.rows k g) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp C.margins g (List.mem_range.mpr (by omega)))
    z (List.mem_range.mpr (by omega))

end Order85Numerics.AllCounts
