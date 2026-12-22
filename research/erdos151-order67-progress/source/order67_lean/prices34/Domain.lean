import Init

namespace Erdos151.Order67.Prices34

/-- Reduced h = 34, a = 33, r = 0 throughout. The first field is induced
marked excess e. The union excess E is only bounded above by e. -/
structure Point where
  e : Int
  c : Int
  d : Int
  x : Nat
  deriving DecidableEq

structure Mask where
  e : Int
  c : Int
  d : Int
  bits : Nat
  deriving DecidableEq

def Mask.atX (r : Mask) (x : Nat) : Point := ⟨r.e, r.c, r.d, x⟩

def Mask.expand (r : Mask) : List Point :=
  if r.bits = 0 then [] else ((List.range 128).filter r.bits.testBit).map r.atX

theorem Mask.mem_expand {r : Mask} (small : r.bits < 2^128) (p : Point) :
    p ∈ r.expand ↔ r.atX p.x = p ∧ r.bits.testBit p.x = true := by
  unfold expand
  split
  next h => simp [h]
  next =>
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact ⟨rfl, (List.mem_filter.mp hx).2⟩
    · rintro ⟨he, hx⟩
      have lt : p.x < 128 := by
        apply Nat.lt_of_not_ge
        intro h
        have hf := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
          (Nat.pow_le_pow_right (by decide) h))
        simp [hx] at hf
      exact List.mem_map.mpr ⟨p.x, List.mem_filter.mpr ⟨List.mem_range.mpr lt, hx⟩, he⟩

def Point.m (p : Point) : Int := if p.c = 0 then 0 else 1
def Point.u (p : Point) : Int := p.d - p.e - p.c
def Point.v (p : Point) : Int := 594 - p.d - p.u + 26*p.m - p.c
def Point.unrounded (p : Point) : Int := p.v + 18*(34-p.m) + 2*p.x
def Point.residue (p : Point) : Int := 8*33 + p.e + 2*p.c
def Point.width (p : Point) : Int := p.unrounded - (p.unrounded - p.residue) % 4
def Point.initial (p : Point) : Int := if p.c = 0 then 27 else 25

theorem width_round (p : Point) :
    p.width ≤ p.unrounded ∧ p.unrounded < p.width + 4 ∧
    (p.width - p.residue) % 4 = 0 ∧
    ∀ w : Int, w ≤ p.unrounded → (w - p.residue) % 4 = 0 → w ≤ p.width := by
  unfold Point.width
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro w hw hr
  omega

/-- Zero in the last coordinate groups all widths for this (e,c). -/
abbrev Key := Int × Int × Int

def Point.key (p : Point) : Key :=
  (p.e, p.c, if p.c ≠ 0 ∨ p.e = 22 then 0
    else max p.width (if p.e = 18 then 1366 else 1368))

end Erdos151.Order67.Prices34
