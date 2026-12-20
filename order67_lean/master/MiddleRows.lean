import order67_lean.master.WeightedPrice
import order67_lean.master.Restricted
import order67_lean.selection32.ReducedFloors

/-! Add the all-high comparison to the weighted objective on the very
same retained links. A zero price suppresses the neighbourhood term. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices ComparisonFloors
noncomputable section

structure RootRates where
  high : Nat
  active : Nat
  top : Nat

def minimum12 (d j : Nat) : Int :=
  4 * (val Selection32.reduced12 (66-d-j) : Int) + 16*(j : Int)

def rootFloor (m d u : Nat) : Int :=
  let x := minimum12 d 0
  let y := min x (minimum12 d 1)
  if m ≤ 24 then if u = 0 then y else x
  else if u = 0 then min y (minimum12 d 2) else if u ≤ 2 then y else x

def linkMax (h k : Nat) : Int := (min (2 * (h*h/4)) (h*k) : Nat)

def rootRow (c : Book) (a : RootRates) (p : Key) (d k u : Nat) : Int :=
  let h := d-p.b
  ((c.H : Int) - 2 * p.t) * ((d : Int) + p.b) +
    (if p.high then linkMax h k - rootFloor a.top d u - 12*h else 0)

def rootBill (c : Book) (a : RootRates) (p : Key) (d k u : Nat) : Int :=
  (a.high : Int) * rootRow c a p d k u +
    (a.active : Int) * ((if p.high then (u : Int) else 0) - (if p.a then (p.t : Int) else 0))

def middleTest (c : Book) (a : RootRates) (p : Key) : Bool :=
  test (loose c) p && (variants p).all (fun dk =>
    !decide (occurs p dk.1 dk.2) ||
      (List.range (p.b-p.t+1)).all (fun u => decide
        (vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 +
          rootBill c a p dk.1 dk.2 u ≤ c.f.vertex)))

structure MiddleChecked (c : Book) (a : RootRates) : Prop where
  checks : Checked (loose c)
  vertex : ∀ p ∈ groups, ∀ dk ∈ variants p, occurs p dk.1 dk.2 → ∀ u, u ≤ p.b-p.t →
    vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 + rootBill c a p dk.1 dk.2 u ≤ c.f.vertex

theorem middle_of_test {c : Book} {a : RootRates} (h : groups.all (middleTest c a) = true) :
    MiddleChecked c a := by
  simp only [middleTest,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq,List.mem_range] at h
  refine ⟨checked (List.all_eq_true.mpr (fun p hp => (h p hp).1)),?_⟩
  intro p hp dk hd cond u hu
  exact ((h p hp).2 dk hd).resolve_left (fun x => x cond) u (by omega)

end
end Erdos151.Order67.Master
