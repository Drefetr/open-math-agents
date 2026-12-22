import order67_lean.master.Boost35

/-! Prices for a nonempty marked exterior at 35 highs. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices Across

structure FrontRates where
  q : Nat
  peel : Nat
  ext : Nat
  unit : Int

def exteriorCharge (s : FrontRates) (p : Key) (d y : Nat) : Int :=
  if p.a = false ∧ p.b < d then
    s.unit + (s.peel:Int) * (((d-p.b : Nat) : Int) + y - (if p.high then 9 else 8)) +
      (s.ext:Int) * ((y:Int) - ((d-p.b : Nat) : Int))
  else 0

def exteriorCost (s : FrontRates) (n : Nat) : Int :=
  s.unit * n - (s.ext:Int)*(2*(((n:Int)*n)/3))

def frontier35Bill (c : Book) (z : AcrossRates) (s : FrontRates)
    (p : Key) (d k r a : Nat) : Int :=
  boost35Bill c z s.q p d k r a + exteriorCharge s p d a

def frontier35Test (c : Book) (a : AcrossRates) (cst : FrontRates) (p : Key) : Bool :=
  test (loose c) p &&
  (groups.all fun y => decide (compatible p y = true →
    bareEnd c p y + bareEnd c y p + (cst.q : Int) * (mixedEdge p y + mixedEdge y p) ≤ c.f.bare)) &&
  (variants p).all (fun dk =>
    !decide (occurs p dk.1 dk.2) ||
      (List.range (p.b-p.t+1)).all (fun u =>
        (List.range (dk.1-p.b+1)).all fun y => decide
        (6 ≤ dk.1 → (p.a = true → 8 ≤ y) → (p.b = 13 → p.b-p.t ≤ 4) →
          (p.b-p.t-u + (if p.a = false ∧ p.high = false then 1 else 0) ≤ a.lim) →
          vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 +
          frontier35Bill c a cst p dk.1 dk.2 u y ≤ c.f.vertex)))

structure Frontier35Checked (c : Book) (a : AcrossRates) (cst : FrontRates) : Prop where
  checks : Checked (loose c)
  pair : ∀ p ∈ groups, ∀ y ∈ groups, compatible p y = true →
    bareEnd c p y + bareEnd c y p + (cst.q : Int) * (mixedEdge p y + mixedEdge y p) ≤ c.f.bare
  vertex : ∀ p ∈ groups, ∀ dk ∈ variants p, occurs p dk.1 dk.2 → ∀ u y, u ≤ p.b-p.t →
    y ≤ dk.1-p.b → 6 ≤ dk.1 → (p.a = true → 8 ≤ y) → (p.b = 13 → p.b-p.t ≤ 4) →
          (p.b-p.t-u + (if p.a = false ∧ p.high = false then 1 else 0) ≤ a.lim) →
    vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 + frontier35Bill c a cst p dk.1 dk.2 u y ≤ c.f.vertex

theorem frontier35_of_test {c : Book} {a : AcrossRates} {cst : FrontRates}
    (h : groups.all (frontier35Test c a cst) = true) : Frontier35Checked c a cst := by
  simp only [frontier35Test,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq,List.mem_range] at h
  refine ⟨checked (List.all_eq_true.mpr (fun p hp => (h p hp).1.1)),fun p hp => (h p hp).1.2,?_⟩
  intro p hp dk hd cond u y hu hy
  exact ((h p hp).2 dk hd).resolve_left (fun x => x cond) u (by omega) y (by omega)

end Erdos151.Order67.Master
