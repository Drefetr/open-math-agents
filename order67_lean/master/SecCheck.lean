import order67_lean.master.ThinBare
import order67_lean.master.FourLow
import order67_lean.master.Exclude32

/-! Price all remaining thin cases with a common bound on mixed bare
incidences and the four-low filter at every bare degree thirteen. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices Across
open scoped Classical
local notation "sumV" => Exterior41.total

def feeSec (s : Bool) : Int := if s then 1478 else 1330

def countSec (s : Bool) : Int := if s then 2 else 3

def debitSec (p : Key) (d a : Nat) : Int :=
  if p.a then 0 else (if p.high then 1 else -1) * ((d-p.b-a : Nat) : Int)

def baseSec (H top : Nat) (p : Key) (d r a : Nat) (u : Int) : Int :=
  ((H : Int) - 2 * p.t) * ((d : Int) + p.b) -
    if p.high then (if p.pure then acrossFloor top d (r+a) else u) else 0

def billSec (c : Book) (z : AcrossRates) (s : Bool) (α : Nat) (p : Key) (d k r a : Nat) : Int :=
  acrossBill c z p d k r a +
    15000000000 * (baseSec c.H z.top p d r a (feeSec s) - countSec s * ((d:Int)+p.b)) +
    (α : Int) * debitSec p d a

def secTest (c : Book) (a : AcrossRates) (s : Bool) (α : Nat) (p : Key) : Bool :=
  test (loose c) p &&
  (groups.all fun y => decide (compatible p y = true →
    bareEnd c p y + bareEnd c y p + 15000000000 * (mixedEdge p y + mixedEdge y p) ≤ c.f.bare)) &&
  (variants p).all (fun dk =>
    !decide (occurs p dk.1 dk.2) ||
      (List.range (p.b-p.t+1)).all (fun u =>
        (List.range (dk.1-p.b+1)).all fun y => decide
        ((p.a = true → 8 ≤ y) → (p.b = 13 → p.b-p.t ≤ 4) →
          vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 +
          billSec c a s α p dk.1 dk.2 u y ≤ c.f.vertex)))

structure SecChecked (c : Book) (a : AcrossRates) (s : Bool) (α : Nat) : Prop where
  checks : Checked (loose c)
  pair : ∀ p ∈ groups, ∀ y ∈ groups, compatible p y = true →
    bareEnd c p y + bareEnd c y p + 15000000000 * (mixedEdge p y + mixedEdge y p) ≤ c.f.bare
  vertex : ∀ p ∈ groups, ∀ dk ∈ variants p, occurs p dk.1 dk.2 → ∀ u y, u ≤ p.b-p.t →
    y ≤ dk.1-p.b → (p.a = true → 8 ≤ y) → (p.b = 13 → p.b-p.t ≤ 4) →
    vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 + billSec c a s α p dk.1 dk.2 u y ≤ c.f.vertex

theorem sec_of_test {c : Book} {a : AcrossRates} {s : Bool} {α : Nat}
    (h : groups.all (secTest c a s α) = true) : SecChecked c a s α := by
  simp only [secTest,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq,List.mem_range] at h
  refine ⟨checked (List.all_eq_true.mpr (fun p hp => (h p hp).1.1)),fun p hp => (h p hp).1.2,?_⟩
  intro p hp dk hd cond u y hu hy
  exact ((h p hp).2 dk hd).resolve_left (fun x => x cond) u (by omega) y (by omega)

end Erdos151.Order67.Master
