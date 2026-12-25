import GeneralCap14Endpoint
import GeneralDirectWalk
import GeneralActiveLoad

/-!
Two rounds of the summed closed-neighbourhood inequality. The lower
round uses the existing unconditional core-13 floor and joins the
cap-fourteen table at order 80. All counts below are unordered edges.
-/
namespace Erdos151.GeneralLower.PaidDeletion.Direct15

open Finset Erdos151.General Erdos151.GeneralContactEstimates DirectBand
open scoped Classical

variable {n C m : Nat} {G : SimpleGraph (Fin n)} {P : Finset (Fin n)}

abbrev Line := Nat × Int × Int

def lineTest (C : Nat) (child : Nat → Nat) (m : Nat) (row : Line) : Bool :=
  let (f,a,u) := row
  decide (0 < (m : Int)-2*a ∧ ((m : Int)-2*a)*((f : Int)-1) < (m : Int)*u) &&
  (List.range (C+1)).all fun d =>
    decide (a*d + u ≤ (d : Int)*d + child (m-d-1))

theorem floor_of_line {child : Nat → Nat} {row : Line}
    (test : lineTest C child m row = true)
    (valid : ∀ d, d ≤ C → d < m →
      GeneralAllowance.ComparisonEdgeFloor (N := n) (C-1) (m-d-1) (child (m-d-1))) :
    GeneralAllowance.ComparisonEdgeFloor (N := n) C m row.1 := by
  obtain ⟨f,a,u⟩ := row
  unfold lineTest at test
  dsimp only at test ⊢
  obtain ⟨arith,lines⟩ := Bool.and_eq_true_iff.mp test
  have arithmetic := of_decide_eq_true arith
  apply comparisonEdgeFloor_supportingLine (slope := a) (intercept := u)
    (b := fun d => child (m-d-1)) valid
  · intro d hd _
    exact of_decide_eq_true (List.all_eq_true.mp lines d (List.mem_range.mpr (by omega)))
  · intro e he
    by_contra! bad
    have mul := Int.mul_le_mul_of_nonneg_left
      (show (e : Int) ≤ (f : Int)-1 by omega) (le_of_lt arithmetic.1)
    linarith only [mul,arithmetic.2,he]

def early (m : Nat) : Line :=
  [(305,5,260), (318,7,254), (331,8,256), (345,6,287), (359,8,280), (373,9,282),
   (388,8,305), (402,10,296), (416,9,318), (432,9,332), (449,9,346)][m-69]?.getD (0,0,0)

def child14 (m : Nat) : Nat :=
  if m < 80 then (early m).1 else (edgeLine (min m 89)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem early_checked :
    (List.range 11).all (fun i => lineTest 14 CoreBand.core13Floor (69+i) (early (69+i))) =
      true := by decide +kernel

theorem child14_valid (lo : 69 ≤ m) :
    GeneralAllowance.ComparisonEdgeFloor (N := n) 14 m (child14 m) := by
  unfold child14
  split
  · have h := List.all_eq_true.mp early_checked (m-69) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le lo] at h
    exact floor_of_line h (fun _ _ _ => CoreBand.core13Floor_valid _)
  exact comparisonEdgeFloor_lift_order (min_le_left m 89) (edgeFloor (by omega) (by omega))

def terminal (m : Nat) : Line :=
  [(484,9,381), (500,10,383), (516,11,385), (534,10,412), (550,12,401),
   (567,11,428), (584,10,455), (602,11,458), (622,10,488), (641,12,477),
   (659,13,478), (678,13,494), (698,12,525), (718,13,527), (738,17,484),
   (1100,49,22)][m-85]?.getD (0,0,0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem terminal_checked :
    (List.range 16).all (fun i => lineTest 15 child14 (85+i) (terminal (85+i))) =
      true := by decide +kernel

def edgeBound (m : Nat) := (terminal (min m 100)).1

theorem terminal_floor (lo : 85 ≤ m) :
    GeneralAllowance.ComparisonEdgeFloor (N := n) 15 m (edgeBound m) := by
  apply comparisonEdgeFloor_lift_order (t := min m 100) (min_le_left ..)
  have h := List.all_eq_true.mp terminal_checked (min m 100-85)
    (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le (show 85 ≤ min m 100 by omega)] at h
  exact floor_of_line h fun d hd _ => child14_valid (by omega)

theorem side_lower (cap : graphCap G 15) (lo : 85 ≤ m) (size : P.card = m)
    {D c} (t : Trim G P D c) (b : Bool) :
    (edgeBound m : Int) ≤ GeneralAllowance.graphEdgeCount (side t b) := by
  unfold GeneralAllowance.graphEdgeCount
  exact_mod_cast terminal_floor lo P _ size (side_triangleFree t b)
    (fun {_ _} e => e.2) (side_cap_of t b cap)

/-- Global and active lines at the first ambient order. Increasing the
ambient order by one increases both intercepts by 5 and adds the
rounded-up half degree to each row. -/
structure Mix where
  a : Int
  u : Int
  t : Int
  v : Int

def mix (k : Nat) : Mix :=
  ([⟨12,477,4,574⟩, ⟨13,446,4,557⟩, ⟨15,402,2,560⟩, ⟨15,388,3,534⟩,
   ⟨13,402,4,509⟩, ⟨12,401,2,512⟩, ⟨13,373,0,513⟩, ⟨13,359,1,488⟩,
   ⟨11,371,3,456⟩, ⟨11,357,3,442⟩] : List Mix)[k]?.getD ⟨0,0,0,0⟩

def scale (k : Nat) : Int := 94-(k : Int)-2*(mix k).a
def gap (k : Nat) : Int := (mix k).a-(mix k).t
def rise (k : Nat) : Int := 4*((mix k).u+5*(94-(k : Int)))
def slope (k : Nat) : Int := (24+(k : Int))*(4*((mix k).v-(mix k).u)-44*gap k)

def target (k : Nat) : Int :=
  let j := (k : Int)+1
  let m := 94-(k : Int)
  let f := mix k
  (24+(k : Int))*(4*(m*f.u-(f.v-f.u)*j)+16*gap k*j+(scale k+gap k)*44*j) +
    (scale k+gap k)*bonus 24 14 k

def mixTest (k : Nat) : Bool :=
  let f := mix k
  decide (0 < scale k ∧ 0 ≤ gap k) &&
    (List.range 6).all fun g => (List.range 16).all fun d =>
      decide (max (f.a*d+f.u) (f.t*d+f.v) + (g : Int)*(5+((d : Int)+1)/2)
        ≤ (d : Int)*d + child14 (94-k+g-d-1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem mix_checked : (List.range 10).all mixTest = true := by decide +kernel

/-- Independent of the prices on the original active cut. The price
gap is nonnegative, so a smaller active load makes comparison stronger. -/
theorem endpoint_lower (lo : 95 ≤ n) (hi : n ≤ 100) (h4 : G.CliqueFree 4) (cap : graphCap G 15)
    {k : Nat} (length : k ≤ 9) {p a : Int} (w : Walk G (k+1) P p a)
    (good : GraphColourable (restrict (markedGraph G) P))
    (paid : bonus 24 14 k ≤ (24+(k : Int))*(p-44*(k+1)) + 2*(k+1)*reserve 15 G univ) :
    target k + slope k*supportSize G + (24+(k : Int))*(2*gap k*exc (J G) +
        rise k*((n : Int)-95)) ≤
      (24+(k : Int))*scale k*graphWidth G +
        2*(k+1)*(scale k+gap k)*reserve 15 G univ := by
  have ok := List.all_eq_true.mp mix_checked k (List.mem_range.mpr (by omega))
  unfold mixTest at ok
  dsimp only at ok
  obtain ⟨sg,rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pos,gap0⟩ := of_decide_eq_true sg
  have row := List.all_eq_true.mp rows (n-95) (List.mem_range.mpr (by omega))
  let m := 94-k+(n-95)
  have size := (accounting w).1
  have eq : P.card = m := by dsimp only [m]; omega
  have card : (m : Int) = 94-(k : Int)+((n : Int)-95) := by omega
  have g : ((n-95 : Nat) : Int) = (n : Int)-95 := by omega
  have sign : 0 ≤ (m : Int)-((n : Int)-95)-2*(mix k).a := by unfold scale at pos; omega
  have bound := mixed_terminal (g := (n : Int)-95) (a := (mix k).a) (t := (mix k).t)
    (u := (mix k).u) (v := (mix k).v) (f := fun d => child14 (m-d-1))
    h4 cap w good eq (fun d hd _ => child14_valid (by omega))
    (by omega) (sub_nonneg.mp gap0) sign (by
      intro d hd _
      have result := of_decide_eq_true (List.all_eq_true.mp row d (List.mem_range.mpr (by omega)))
      rw [g] at result
      exact result)
  rw [card,Nat.cast_add,Nat.cast_one] at bound
  norm_num only [Nat.cast_ofNat] at bound
  have l : 0 ≤ 24+(k : Int) := by omega
  have cmp := mul_le_mul_of_nonneg_left bound l
  have payment := mul_le_mul_of_nonneg_left paid (add_nonneg pos.le gap0)
  have quadratic := mul_nonneg l (sq_nonneg ((n : Int)-95))
  dsimp only [target,slope,rise,scale,gap] at payment ⊢
  linarith only [cmp,payment,quadratic]

end Erdos151.GeneralLower.PaidDeletion.Direct15
