import Order85AllCountsNumerics

/-! Shared terminal-order potentials and the cap-14 band scan. -/
namespace Order85Numerics.Cap14Band

structure Prices where
  floor : Nat
  baselineSlope : Int
  baselineIntercept : Int
  slope : Int
  intercept : Int
  inactiveSlope : Int
  inactiveIntercept : Int
  rho : Nat

def Prices.weight (m : Nat) (r : Prices) : Nat := ((m : Int)-2*r.slope).toNat

def Prices.loss (r : Prices) : Nat := (4*(r.inactiveSlope-r.slope)).toNat

def depth (m : Nat) : Nat := 96-m

def bound (m j : Nat) : Nat := 381-(18+8*depth m)+14*(depth m-j)

def priced (m : Nat) : Bool := decide (54 ≤ m ∧ m ≤ 68)

def contact (n : Nat) : Nat := (n+1)*(n-27)

def debtMax (n : Nat) : Nat := contact n / 18

def rootDepth (n m : Nat) : Nat := n-1-m

def pure (n : Nat) (d : Int) : Int := ((contact n : Int)-18*d)/28

def upper (n : Nat) (d : Int) : Int := 20*(n : Int)+2*pure n d-d

def cost (n m : Nat) (r : Prices) (g : Int) : Int :=
  4*(r.floor : Int)+40*((rootDepth n m : Int)+1)-
    2*Order85Numerics.allowance (rootDepth n m) g

def value (rows : Nat → Prod Nat Nat) (j g : Nat) : Nat :=
  ((rows j).2 >>> (18*g)) &&& 262143

def unpricedEntry (rows : Nat → Prod Nat Nat) (weight loss j g : Nat) : Bool :=
  decide (g ≠ 0 → value rows j g ≤ value rows j (g-1)) &&
  if j = 0 then
    decide (value rows 0 g ≤ weight*(28-2*min 5 (g/27)))
  else
    (List.range (min 5 (g/(27+j))+1)).all fun s =>
      (List.range (7-s)).all fun w =>
        decide (value rows j g + loss*w ≤ weight*(40-4*s)+value rows (j-1) (g+14-2*s-w))

def checkEntry (rows : Nat → Prod Nat Nat) (m weight loss rho j g : Nat) : Bool :=
  if rho = 0 then unpricedEntry rows weight loss j g else
    decide (g ≠ 0 → value rows j g ≤ value rows j (g-1)) &&
    if j = 0 then
      decide (value rows 0 g ≤ weight*(28-2*min 5 (g/27)))
    else
      (List.range (min 5 (g/(27+j))+1)).all fun s =>
        match (List.range (7-s)).find?
            (Order85EnergyEnvelope.allows 27 18 j g (m+1+j) s) with
        | none => true
        | some e =>
          (List.range (7-s-e)).all fun b =>
            let w := e+b
            decide (value rows j g + loss*w ≤ weight*(40-4*s)+rho*e+
               value rows (j-1) (g+14-2*s-w))

def verifyRow (rows : Nat → Prod Nat Nat) (m weight loss rho j : Nat) : Bool :=
  decide ((rows j).1 = bound m j+1) &&
  (List.range (bound m j+1)).all (checkEntry rows m weight loss rho j)

def rowSlice (rows : Nat → Prod Nat Nat) (m : Nat) (weight loss rho : Nat) (j start len : Nat) : Bool :=
  (List.range' start len).all (checkEntry rows m weight loss rho j)

theorem verifyRow_of_slices {rows m weight loss rho j b} (size : (rows j).1 = bound m j+1)
    (cover : bound m j+1 ≤ b*16)
    (checked : ∀ i, i < b → rowSlice rows m weight loss rho j (i*16) 16 = true) :
    verifyRow rows m weight loss rho j = true := by
  have h := coverSlices (f := checkEntry rows m weight loss rho j) (by decide : 0 < 16) cover checked
  change (decide ((rows j).1 = bound m j+1) &&
    (List.range (bound m j+1)).all (checkEntry rows m weight loss rho j)) = true
  rw [h]
  simp [size]

structure Potential (m weight loss rho : Nat) where
  rows : Nat → Prod Nat Nat
  checked : ∀ j, j ≤ depth m → verifyRow rows m weight loss rho j = true

theorem Potential.row {m weight loss rho} (C : Potential m weight loss rho) {j g : Nat}
    (hj : j ≤ depth m) (hg : g ≤ bound m j) :
    checkEntry C.rows m weight loss rho j g = true := by
  have h := (Bool.and_eq_true_iff.mp (C.checked j hj)).2
  exact List.all_eq_true.mp h g (List.mem_range.mpr (by omega))

theorem Potential.inBounds {m weight loss rho} (C : Potential m weight loss rho) {j g : Nat}
    (hj : j ≤ depth m) (hg : g ≤ bound m j) :
    g < (C.rows j).1 := by
  have h := of_decide_eq_true (Bool.and_eq_true_iff.mp (C.checked j hj)).1
  omega

theorem Potential.base {m weight loss rho} (C : Potential m weight loss rho) {g : Nat}
    (hg : g ≤ bound m 0) :
    value C.rows 0 g ≤ weight*(28-2*min 5 (g/27)) := by
  have h := C.row (Nat.zero_le (depth m)) hg
  unfold checkEntry unpricedEntry at h
  split at h <;> exact of_decide_eq_true (by simpa using (Bool.and_eq_true_iff.mp h).2)

theorem Potential.step {m weight loss rho} (C : Potential m weight loss rho)
    {j g s e w : Nat} (hj : j < depth m) (hg : g ≤ bound m (j+1))
    (hs : s ≤ min 5 (g/(28+j))) (ew : e ≤ w) (hw : s+w ≤ 6)
    (permit : Order85EnergyEnvelope.allows 27 18 (j+1) g (m+1+(j+1)) s e = true) :
    value C.rows (j+1) g + loss*w ≤ weight*(40-4*s) + rho*e +
      value C.rows j (g+14-2*s-w) := by
  have h := C.row (show j+1 ≤ depth m by omega) hg
  by_cases zero : rho = 0
  · subst rho
    change unpricedEntry C.rows weight loss (j+1) g = true at h
    unfold unpricedEntry at h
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
    let test := Order85EnergyEnvelope.allows 27 18 (j+1) g (m+1+(j+1)) s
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

theorem Potential.antitone {m weight loss rho} (C : Potential m weight loss rho) {j x y : Nat}
    (hj : j ≤ depth m) (hxy : x ≤ y) (hy : y ≤ bound m j) :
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
        unfold checkEntry unpricedEntry at elem
        split at elem <;> exact of_decide_eq_true (Bool.and_eq_true_iff.mp elem).1
      have step := h (by omega)
      rw [Nat.add_sub_cancel] at step
      exact Nat.le_trans step (ih (by omega) (by omega))




def rootBase (n m : Nat) : Nat := 18+8*rootDepth n m

def gapCount (n m : Nat) : Nat := debtMax n + 1-rootBase n m

def excessCount (n m : Nat) (r : Prices) (g : Nat) : Nat :=
  let d := rootBase n m+g
  let credit : Int := (contact n : Int)-14*(cost n m r g-20*(n : Int))-32*(d : Int)
  min (debtMax n+1-d) (credit/4).toNat.succ

/-- A linear relaxation bounds the excess range without omitting any
ordinary-payment-eligible point. -/
theorem excess_mem {n m g z : Nat} {r : Prices}
    (domain : rootBase n m+g+z ≤ debtMax n)
    (eligible : cost n m r g-2*(z : Int) ≤
      upper n ((rootBase n m+g : Nat)+(z : Int))) :
    z < excessCount n m r g := by
  unfold excessCount
  dsimp only
  have a := Int.ediv_mul_le ((contact n : Int)-
    18*((rootBase n m+g : Nat)+(z : Int))) (by decide : (28 : Int) ≠ 0)
  unfold upper pure at eligible
  omega

def marginAt (n m : Nat) (r : Prices) (g z : Nat) (v : Nat) : Bool :=
  let d : Int := (rootBase n m+g : Nat)+(z : Int)
  let u := upper n d
  decide (cost n m r g-2*(z : Int) ≤ u →
    if priced m then
      (r.weight m : Int)*u <
        4*(m : Int)*r.intercept+(r.loss : Int)*pure n d+(v : Int)-
          (2*(r.weight m : Int)-r.loss+r.rho)*(z : Int)
    else False) || !Order85Feasibility.feasible 27 18 (rootDepth n m) g z n

def marginEntry (n m : Nat) (r : Prices) (rows : Nat → Prod Nat Nat) (g : Nat) : Bool :=
  (List.range (excessCount n m r g)).all fun z =>
    marginAt n m r g z (value rows (rootDepth n m) g)

def marginSlice (n m : Nat) (r : Prices) (rows : Nat → Prod Nat Nat)
    (start width : Nat) : Bool :=
  (List.range' start width).all (marginEntry n m r rows)

structure Certificate (m : Nat) (r : Prices) where
  potential : Potential m (r.weight m) r.loss r.rho
  margins : ∀ n, 85 ≤ n → n ≤ 97 → m < n →
    (List.range (gapCount n m)).all (marginEntry n m r potential.rows) = true

structure OrdinaryCertificate (m : Nat) (r : Prices) where
  unpriced : priced m = false
  margins : ∀ n, 85 ≤ n → n ≤ 97 → m < n →
    (List.range (gapCount n m)).all (marginEntry n m r (fun _ => (0,0))) = true

theorem margins_of_slices {n m r rows b} (cover : gapCount n m ≤ b*8)
    (checked : ∀ i, i < b → marginSlice n m r rows (i*8) 8 = true) :
    (List.range (gapCount n m)).all (marginEntry n m r rows) = true :=
  coverSlices (by decide : 0 < 8) cover checked

theorem margin_of_scan {n m g z : Nat} {r : Prices} {rows : Nat → Prod Nat Nat}
    (scan : (List.range (gapCount n m)).all (marginEntry n m r rows) = true)
    (domain : rootBase n m+g+z ≤ debtMax n)
    (eligible : cost n m r g-2*(z : Int) ≤ upper n ((rootBase n m+g : Nat)+(z : Int)))
    (possible : Order85Feasibility.feasible 27 18 (rootDepth n m) g z n = true) :
    if priced m then
      (r.weight m : Int)*upper n ((rootBase n m+g : Nat)+(z : Int)) <
        4*(m : Int)*r.intercept+(r.loss : Int)*pure n ((rootBase n m+g : Nat)+(z : Int))+
          (value rows (rootDepth n m) g : Int)-
          (2*(r.weight m : Int)-r.loss+r.rho)*(z : Int)
    else False := by
  have row := List.all_eq_true.mp scan g (List.mem_range.mpr (by unfold gapCount; omega))
  have check := List.all_eq_true.mp row z (List.mem_range.mpr (excess_mem domain eligible))
  unfold marginAt at check
  simp only [possible, Bool.not_true, Bool.or_false] at check
  exact of_decide_eq_true check eligible

end Order85Numerics.Cap14Band
