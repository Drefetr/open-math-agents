import order67_lean.master.SevenWidth37

/-! The debt ceiling is now 61, costing four units of pure-root saving. At a mixed high charge
its lower endpoint. The last price credits the upper endpoint
against the total width of the actual graph. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices Across

def pureWidth38 (w : Int) (H n top : Nat) (p : Key) (d r a : Nat) : Int :=
  7 * (((H : Int) - 2 * p.t) * ((d : Int) + p.b)) -
    (if p.high then (if p.pure then sevenFloor37 n top d r a - 4 else 7 * w) else 0) +
    ((p.t : Int) + (d - p.b - a : Nat)) * r

def width38Bill (w : Int) (m : Nat) (c : Book) (z : AcrossRates) (s : FrontRates)
    (p : Key) (d k r a : Nat) : Int :=
  acrossBill c z p d k r a + (s.q:Int) * pureWidth38 w c.H (29-z.lim) z.top p d r a + exteriorCharge s p d a - (m : Int) * ((d : Int) + p.b)

def width38Test (c : Book) (a : AcrossRates) (cst : FrontRates) (w : Int) (m : Nat) (p : Key) : Bool :=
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
          width38Bill w m c a cst p dk.1 dk.2 u y ≤ c.f.vertex)))

structure Width38Checked (c : Book) (a : AcrossRates) (cst : FrontRates) (w : Int) (m : Nat) : Prop where
  checks : Checked (loose c)
  pair : ∀ p ∈ groups, ∀ y ∈ groups, compatible p y = true →
    bareEnd c p y + bareEnd c y p + ((7*cst.q : Nat) : Int) * (mixedEdge p y + mixedEdge y p) ≤ c.f.bare
  vertex : ∀ p ∈ groups, ∀ dk ∈ variants p, occurs p dk.1 dk.2 → ∀ u y, u ≤ p.b-p.t →
    y ≤ dk.1-p.b → 6 ≤ dk.1 → (p.a = true → 8 ≤ y) → (p.b = 13 → p.b-p.t ≤ 4) →
          (p.b-p.t-u + (if p.a = false ∧ p.high = false then 1 else 0) ≤ a.lim) →
    vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 + width38Bill w m c a cst p dk.1 dk.2 u y ≤ c.f.vertex

theorem width38_of_test {c : Book} {a : AcrossRates} {cst : FrontRates} {w : Int} {m : Nat}
    (h : groups.all (width38Test c a cst w m) = true) : Width38Checked c a cst w m := by
  simp only [width38Test,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq,List.mem_range] at h
  refine ⟨checked (List.all_eq_true.mpr (fun p hp => (h p hp).1.1)),fun p hp => (h p hp).1.2,?_⟩
  intro p hp dk hd cond u y hu hy
  exact ((h p hp).2 dk hd).resolve_left (fun x => x cond) u (by omega) y (by omega)

end Erdos151.Order67.Master
