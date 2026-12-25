import Order85High24Numerics

/-! Exact-gap checking at 23 inactive vertices and the even terminal base. -/
namespace Order85Numerics.High23

open High26 (Prices)
open High24 (Potential)

def marginAt (k : Nat) (r : Prices) (g z : Nat) (value : Int) : Bool :=
  let d := 18+8*(k : Int)+(g : Int)+(z : Int)
  let y := (4988-18*d)/28
  let upper := 1700+2*y-d
  decide (0 ≤ y →
    4*(r.floor : Int)+40*((k : Int)+1)-2*(z : Int)-2*Order85Numerics.allowance k g ≤ upper →
    ((k = 22 ∧ g = 0 ∧ z = 0) ∨ (r.weight k : Int)*upper <
        4*(((84-k : Nat) : Int)*r.intercept+(r.inactiveIntercept-r.intercept)*23)+
          (r.loss : Int)*(230+y)+value-(2*(r.weight k : Int)-r.loss)*(z : Int)))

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


/-- The auxiliary charge for weights (4,3) and even terminal excess. -/
def evenBase (g : Nat) : Nat :=
  let s := min 5 (g/27)
  112-8*s+5*(s%2)

namespace EvenTerminal

def verifyRow (rows : Nat → Prod Nat Nat) (k : Nat) (weight loss : Nat) (j : Nat) : Bool :=
  decide ((rows j).1 = bound k j+1) &&
  (List.range (bound k j+1)).all fun g =>
    (decide (g ≠ 0 → value rows j g ≤ value rows j (g-1))) &&
    if j = 0 then
      decide (value rows 0 g ≤ evenBase g)
    else
      (List.range (min 5 (g/(27+j))+1)).all fun s =>
        (List.range (7-s)).all fun b =>
          decide (value rows j g + loss*b ≤ weight*(40-4*s) +
            value rows (j-1) (g+14-2*s-b))

def checkEntry (rows : Nat → Prod Nat Nat) (k : Nat) (weight loss : Nat) (j g : Nat) : Bool :=
  (decide (g ≠ 0 → value rows j g ≤ value rows j (g-1))) &&
  if j = 0 then
    decide (value rows 0 g ≤ evenBase g)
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
        decide (value C.rows 0 g ≤ evenBase g)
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
    value C.rows 0 g ≤ evenBase g := by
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



end EvenTerminal

def exceptionAt (l i j : Nat) : Bool :=
  let L : Int := 2*(l : Int)
  let p : Int := 652+2*(i : Int)
  let J : Int := j
  let S := 283-(if L < 6 then L/2 else L)-J
  let f := (1612-L-p)/4
  decide (p ≤ 708-L → 56*J ≤ 60*p-38736 →
    62*215+(93-215)*23+14*S ≤ 60*f →
    62*215+(115-215)*23+12*S ≤ 60*f →
    62*215+(82-215)*23+15*S ≤ 60*f →
    L = 0 ∧ ((p = 668 ∧ J = 24) ∨ (p = 672 ∧ J = 28)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem exceptionAt_checked (l : Nat) (h : l < 6) :
    (List.range 29).all (fun i => (List.range 69).all (exceptionAt l i)) = true := by
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem exception {L p J : Int} (lo : 0 ≤ L) (hi : L ≤ 10) (even : L%2 = 0)
    (pmin : 652 ≤ p) (pmax : p ≤ 708-L) (pEven : p%2 = 0)
    (jmin : 0 ≤ J) (jmax : 56*J ≤ 60*p-38736)
    (left : let S := 283-(if L < 6 then L/2 else L)-J
            62*215+(93-215)*23+14*S ≤ 60*((1612-L-p)/4))
    (middle : let S := 283-(if L < 6 then L/2 else L)-J
            62*215+(115-215)*23+12*S ≤ 60*((1612-L-p)/4))
    (right : let S := 283-(if L < 6 then L/2 else L)-J
            62*215+(82-215)*23+15*S ≤ 60*((1612-L-p)/4)) :
    L = 0 ∧ ((p = 668 ∧ J = 24) ∨ (p = 672 ∧ J = 28)) := by
  let l := (L/2).toNat
  let i := ((p-652)/2).toNat
  let j := J.toNat
  have hl : 2*(l : Int) = L := by dsimp [l]; omega
  have hi' : 652+2*(i : Int) = p := by dsimp [i]; omega
  have hj : (j : Int) = J := Int.toNat_of_nonneg jmin
  have check := List.all_eq_true.mp (List.all_eq_true.mp
    (exceptionAt_checked l (by omega)) i (List.mem_range.mpr (by omega)))
    j (List.mem_range.mpr (by omega))
  unfold exceptionAt at check
  have test := of_decide_eq_true check
  rw [hl,hi',hj] at test
  exact test pmax jmax left middle right

theorem even_terminal_cost {g s e c : Int} (g0 : 0 ≤ g) (s0 : 0 ≤ s)
    (smax : s ≤ min 5 (g/27)) (e0 : 0 ≤ e) (c0 : 0 ≤ c)
    (total : s+e+c ≤ 6) (residue : (40-4*s-2*e)%4 = 0) :
    (evenBase g.toNat : Int) ≤ 4*(40-4*s-2*e)-3*c := by
  let t := min 5 (g.toNat/27)
  have ht : t ≤ 5 := by dsimp [t]; omega
  have cast : (t : Int) = min 5 (g/27) := by
    dsimp [t]
    omega
  change ((112-8*t+5*(t%2) : Nat) : Int) ≤ _
  rw [← Int.ofNat_add_out, Int.ofNat_sub (by omega : 8*t ≤ 112)]
  omega

end Order85Numerics.High23
