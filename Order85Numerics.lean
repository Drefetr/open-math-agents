import Lean

namespace Order85Numerics

def allowance (k : Nat) (gap : Int) : Int :=
  match k with
  | 0 => 6 + gap/27
  | j+1 =>
    let s := gap / ((28+j : Nat) : Int)
    2*s + allowance j (gap+14-2*s)

structure Row where
  floor : Nat
  a : Nat
  u : Nat
  t : Nat
  v : Nat

def weight (k : Nat) (r : Row) : Nat := 84-k-2*r.a
def loss (r : Row) : Nat := 4*(r.t-r.a)
def bound (k j : Nat) : Nat := 277-(18+8*k)+14*(k-j)

def value (rows : Nat → Prod Nat Nat) (j g : Nat) : Nat :=
  ((rows j).2 >>> (16*g)) &&& 65535

def verifyRow (rows : Nat → Prod Nat Nat) (k : Nat) (r : Row) (j : Nat) : Bool :=
  decide ((rows j).1 = bound k j+1) &&
  (List.range (bound k j+1)).all fun g =>
    (decide (g ≠ 0 → value rows j g ≤ value rows j (g-1))) &&
    if j = 0 then
      decide (value rows 0 g ≤ weight k r * (28-2*min 6 (g/27)))
    else
      (List.range (min 6 (g/(27+j))+1)).all fun s =>
        (List.range (7-s)).all fun b =>
          decide (value rows j g + loss r*b ≤ weight k r*(40-4*s) +
            value rows (j-1) (g+14-2*s-b))

def marginAt (k : Nat) (row : Row) (g z : Nat) (rValue : Int) : Bool :=
  let d := 18+8*(k : Int)+(g : Int)+(z : Int)
  let y := (4988-18*d)/28
  let upper := 1700+2*y-d
  let iMax := min ((58-k : Nat) : Int) ((510-d)/6)
  let coeff := 4*((row.v : Int)-row.u)+10*(loss row : Int)
  let i := if 0 ≤ coeff then 27 else iMax
  decide (27 ≤ iMax → 0 ≤ y →
    4*(row.floor : Int)+40*((k : Int)+1)-2*(z : Int)-2*allowance k g ≤ upper →
    (weight k row : Int)*upper <
      4*(((84-k : Nat) : Int)*row.u+((row.v : Int)-row.u)*i)+(loss row : Int)*(10*i+y)+
        rValue-(2*(weight k row : Int)-loss row)*(z : Int))

def verifyMargins (rows : Nat → Prod Nat Nat) (k : Nat) (r : Row) : Bool :=
  (List.range (bound k k+1)).all fun g =>
    (List.range 14).all fun z => marginAt k r g z (value rows k g)

def checkEntry (rows : Nat → Prod Nat Nat) (k : Nat) (r : Row) (j g : Nat) : Bool :=
  (decide (g ≠ 0 → value rows j g ≤ value rows j (g-1))) &&
  if j = 0 then
    decide (value rows 0 g ≤ weight k r * (28-2*min 6 (g/27)))
  else
    (List.range (min 6 (g/(27+j))+1)).all fun s =>
      (List.range (7-s)).all fun b =>
        decide (value rows j g + loss r*b ≤ weight k r*(40-4*s) +
          value rows (j-1) (g+14-2*s-b))

def rowSlice (rows : Nat → Prod Nat Nat) (k : Nat) (r : Row) (j start len : Nat) : Bool :=
  (List.range' start len).all (checkEntry rows k r j)

def marginSlice (rows : Nat → Prod Nat Nat) (k : Nat) (r : Row) (start len : Nat) : Bool :=
  (List.range' start len).all fun g =>
    (List.range 14).all fun z => marginAt k r g z (value rows k g)

theorem coverSlices {f : Nat → Bool} {n w b : Nat} (w0 : 0 < w) (cover : n ≤ b*w)
    (checked : ∀ i, i < b → (List.range' (i*w) w).all f = true) :
    (List.range n).all f = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have glt := List.mem_range.mp hg
  have quot : g/w < b := (Nat.div_lt_iff_lt_mul w0).mpr (Nat.lt_of_lt_of_le glt cover)
  apply List.all_eq_true.mp (checked _ quot)
  apply List.mem_range'.mpr
  have decomp := Nat.mod_add_div g w
  have rem := Nat.mod_lt g w0
  refine ⟨g%w, rem, ?_⟩
  rw [Nat.mul_comm w (g/w)] at decomp
  omega

theorem verifyRow_of_slices {rows k r j b} (size : (rows j).1 = bound k j+1)
    (cover : bound k j+1 ≤ b*16)
    (checked : ∀ i, i < b → rowSlice rows k r j (i*16) 16 = true) :
    verifyRow rows k r j = true := by
  have h := coverSlices (f := checkEntry rows k r j) (by decide : 0 < 16) cover checked
  change (decide ((rows j).1 = bound k j+1) &&
    (List.range (bound k j+1)).all (checkEntry rows k r j)) = true
  rw [h]
  simp [size]

theorem verifyMargins_of_slices {rows k r b} (cover : bound k k+1 ≤ b*16)
    (checked : ∀ i, i < b → marginSlice rows k r (i*16) 16 = true) :
    verifyMargins rows k r = true :=
  coverSlices (by decide : 0 < 16) cover checked

end Order85Numerics

namespace Order85Numerics

structure Certificate (k : Nat) (r : Row) where
  rows : Nat → Prod Nat Nat
  checked : ∀ j, j ≤ k → verifyRow rows k r j = true
  margins : verifyMargins rows k r = true

theorem Certificate.row {k r} (C : Certificate k r) {j g : Nat}
    (hj : j ≤ k) (hg : g ≤ bound k j) :
    (decide (g ≠ 0 → value C.rows j g ≤ value C.rows j (g-1)) &&
      if j = 0 then
        decide (value C.rows 0 g ≤ weight k r * (28-2*min 6 (g/27)))
      else
        (List.range (min 6 (g/(27+j))+1)).all (fun s =>
          (List.range (7-s)).all (fun b =>
            decide (value C.rows j g + loss r*b ≤ weight k r*(40-4*s) +
              value C.rows (j-1) (g+14-2*s-b))))) = true := by
  have h := (Bool.and_eq_true_iff.mp (C.checked j hj)).2
  exact List.all_eq_true.mp h g (List.mem_range.mpr (by omega))

theorem Certificate.inBounds {k r} (C : Certificate k r) {j g : Nat}
    (hj : j ≤ k) (hg : g ≤ bound k j) :
    g < (C.rows j).1 := by
  have h := of_decide_eq_true (Bool.and_eq_true_iff.mp (C.checked j hj)).1
  omega

theorem Certificate.base {k r} (C : Certificate k r) {g : Nat}
    (hg : g ≤ bound k 0) :
    value C.rows 0 g ≤ weight k r * (28-2*min 6 (g/27)) := by
  have h := (Bool.and_eq_true_iff.mp (C.row (Nat.zero_le k) hg)).2
  exact of_decide_eq_true (by simpa using h)

theorem Certificate.step {k r} (C : Certificate k r) {j g s b : Nat}
    (hj : j < k) (hg : g ≤ bound k (j+1)) (hs : s ≤ min 6 (g/(28+j)))
    (hb : s+b ≤ 6) :
    value C.rows (j+1) g + loss r*b ≤ weight k r*(40-4*s) +
      value C.rows j (g+14-2*s-b) := by
  have h := (Bool.and_eq_true_iff.mp (C.row (show j+1 ≤ k by omega) hg)).2
  simp only [if_neg (by omega : j+1 ≠ 0), Nat.add_sub_cancel, show 27+(j+1) = 28+j by omega] at h
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h s
    (List.mem_range.mpr (by omega))) b (List.mem_range.mpr (by omega)))

theorem Certificate.antitone {k r} (C : Certificate k r) {j x y : Nat}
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

theorem Certificate.margin {k r} (C : Certificate k r) {g z : Nat}
    (hg : g ≤ bound k k) (hz : z < 14) :
    marginAt k r g z (value C.rows k g) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp C.margins g (List.mem_range.mpr (by omega)))
    z (List.mem_range.mpr hz)

end Order85Numerics
