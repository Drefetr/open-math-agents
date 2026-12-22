import order67_lean.master.SevenFront37

/-! Use both ends of a width interval. At a mixed high charge
its lower endpoint. The last price credits the upper endpoint
against the total width of the actual graph. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices Across

def pureWidth37 (w : Int) (H n top : Nat) (p : Key) (d r a : Nat) : Int :=
  7 * (((H : Int) - 2 * p.t) * ((d : Int) + p.b)) -
    (if p.high then (if p.pure then sevenFloor37 n top d r a else 7 * w) else 0) +
    ((p.t : Int) + (d - p.b - a : Nat)) * r

def width37Bill (w : Int) (m : Nat) (c : Book) (z : AcrossRates) (s : FrontRates)
    (p : Key) (d k r a : Nat) : Int :=
  acrossBill c z p d k r a + (s.q:Int) * pureWidth37 w c.H (30-z.lim) z.top p d r a + exteriorCharge s p d a - (m : Int) * ((d : Int) + p.b)

def width37Test (c : Book) (a : AcrossRates) (cst : FrontRates) (w : Int) (m : Nat) (p : Key) : Bool :=
  test (loose c) p &&
  (groups.all fun y => decide (compatible p y = true →
    bareEnd c p y + bareEnd c y p + ((7*cst.q : Nat) : Int) * (mixedEdge p y + mixedEdge y p) ≤ c.f.bare)) &&
  (variants p).all (fun dk =>
    !decide (occurs p dk.1 dk.2) ||
      (List.range (p.b-p.t+1)).all (fun u =>
        (List.range (dk.1-p.b+1)).all fun y => decide
        (6 ≤ dk.1 → (p.a = true → 8 ≤ y) → (p.b = 13 → p.b-p.t ≤ 4) →
          (p.b-p.t-u + (if p.a = false ∧ p.high = false then 1 else 0) ≤ a.lim) →
          vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 +
          width37Bill w m c a cst p dk.1 dk.2 u y ≤ c.f.vertex)))

structure Width37Checked (c : Book) (a : AcrossRates) (cst : FrontRates) (w : Int) (m : Nat) : Prop where
  checks : Checked (loose c)
  pair : ∀ p ∈ groups, ∀ y ∈ groups, compatible p y = true →
    bareEnd c p y + bareEnd c y p + ((7*cst.q : Nat) : Int) * (mixedEdge p y + mixedEdge y p) ≤ c.f.bare
  vertex : ∀ p ∈ groups, ∀ dk ∈ variants p, occurs p dk.1 dk.2 → ∀ u y, u ≤ p.b-p.t →
    y ≤ dk.1-p.b → 6 ≤ dk.1 → (p.a = true → 8 ≤ y) → (p.b = 13 → p.b-p.t ≤ 4) →
          (p.b-p.t-u + (if p.a = false ∧ p.high = false then 1 else 0) ≤ a.lim) →
    vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 + width37Bill w m c a cst p dk.1 dk.2 u y ≤ c.f.vertex

theorem width37_of_test {c : Book} {a : AcrossRates} {cst : FrontRates} {w : Int} {m : Nat}
    (h : groups.all (width37Test c a cst w m) = true) : Width37Checked c a cst w m := by
  simp only [width37Test,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq,List.mem_range] at h
  refine ⟨checked (List.all_eq_true.mpr (fun p hp => (h p hp).1.1)),fun p hp => (h p hp).1.2,?_⟩
  intro p hp dk hd cond u y hu hy
  exact ((h p hp).2 dk hd).resolve_left (fun x => x cond) u (by omega) y (by omega)

theorem width37_of_fixed {c : Book} {a : AcrossRates} {s : FrontRates}
    (h : SevenFront37Checked c a s) : Width37Checked c a s (widthFloor37 a.top) 0 := by
  refine ⟨h.checks,h.pair,?_⟩
  simpa only [width37Bill,sevenFront37Bill,pureWidth37,pureSeven37,
    Int.natCast_zero,Int.zero_mul,Int.sub_zero] using h.vertex

end Erdos151.Order67.Master
