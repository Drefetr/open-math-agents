import order67_lean.master.Frontier35
import order67_lean.master.SevenCheck

/-! Apply the sevenfold deletion comparison at pure highs.
The actual order of the support bounds the number of deletions.
At each mixed high use the width floor for the same excess band. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices Across

def widthFloor37 (top : Nat) : Int :=
  if top ≤ 30 then 1322 else if top ≤ 32 then 1320 else 1288

def sevenFloor37 (n top d u v : Nat) : Int :=
  let bound := sevenDrop u v
  let add := fun (j : Nat) (s : Int) =>
    if j + u + v + 27 ≤ n ∧ bound + 18 + 8*((j : Int)-1) ≤ top then min (sevenValue d j) s else s
  [1,2,3].foldr add (sevenValue d 0)

def pureSeven37 (H n top : Nat) (p : Key) (d r a : Nat) : Int :=
  7 * (((H : Int) - 2 * p.t) * ((d : Int) + p.b)) -
    (if p.high then (if p.pure then sevenFloor37 n top d r a else 7 * widthFloor37 top) else 0) +
    ((p.t : Int) + (d - p.b - a : Nat)) * r

def sevenFront37Bill (c : Book) (z : AcrossRates) (s : FrontRates)
    (p : Key) (d k r a : Nat) : Int :=
  acrossBill c z p d k r a + (s.q:Int) * pureSeven37 c.H (30-z.lim) z.top p d r a + exteriorCharge s p d a

def sevenFront37Test (c : Book) (a : AcrossRates) (cst : FrontRates) (p : Key) : Bool :=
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
          sevenFront37Bill c a cst p dk.1 dk.2 u y ≤ c.f.vertex)))

structure SevenFront37Checked (c : Book) (a : AcrossRates) (cst : FrontRates) : Prop where
  checks : Checked (loose c)
  pair : ∀ p ∈ groups, ∀ y ∈ groups, compatible p y = true →
    bareEnd c p y + bareEnd c y p + ((7*cst.q : Nat) : Int) * (mixedEdge p y + mixedEdge y p) ≤ c.f.bare
  vertex : ∀ p ∈ groups, ∀ dk ∈ variants p, occurs p dk.1 dk.2 → ∀ u y, u ≤ p.b-p.t →
    y ≤ dk.1-p.b → 6 ≤ dk.1 → (p.a = true → 8 ≤ y) → (p.b = 13 → p.b-p.t ≤ 4) →
          (p.b-p.t-u + (if p.a = false ∧ p.high = false then 1 else 0) ≤ a.lim) →
    vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 + sevenFront37Bill c a cst p dk.1 dk.2 u y ≤ c.f.vertex

theorem sevenFront37_of_test {c : Book} {a : AcrossRates} {cst : FrontRates}
    (h : groups.all (sevenFront37Test c a cst) = true) : SevenFront37Checked c a cst := by
  simp only [sevenFront37Test,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq,List.mem_range] at h
  refine ⟨checked (List.all_eq_true.mpr (fun p hp => (h p hp).1.1)),fun p hp => (h p hp).1.2,?_⟩
  intro p hp dk hd cond u y hu hy
  exact ((h p hp).2 dk hd).resolve_left (fun x => x cond) u (by omega) y (by omega)

end Erdos151.Order67.Master
