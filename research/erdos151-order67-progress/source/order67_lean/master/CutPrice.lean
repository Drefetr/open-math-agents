import order67_lean.master.SevenCheck

/-! Width prices on the pure roots. At each bare edge both orientations
charge the actual width of the other endpoint. The shortfall of a mixed
endpoint is paid at the largest multiplier. -/
namespace Erdos151.Order67.Master.CutPrice
open Reduction Exterior41 LowerPrices Lower33
noncomputable section

structure Plan where
  start : Bool
  top : Int
  cap : Nat
  bid : Key → Nat

def charge (p : Plan) (v u : Key) : Int :=
  (p.bid v : Int) * (2 * ((u.b : Int) + (if u.pure then u.b else 13 : Nat)))

def net (p : Plan) (c : Book) (v u : Key) :=
  bareEnd c v u - charge p v u

def adj (p : Plan) (v : Key) (d r : Nat) : Int :=
  (p.bid v : Int) * (p.top - acrossFloor 30 d r) +
    (p.cap : Int) * (2 * (v.t : Int) * (if v.pure then 0 else 13 - (d : Int)))

def rebate (p : Plan) (v : Key) : Int :=
  if p.start then scale * (3 * fee28 v.b) else 0

def allowance (c : Book) : Book :=
  { c with f := { c.f with vertex := 10^16, bare := 10^16 } }

def testP (c : Book) (a : AcrossRates) (p : Plan) (v : Key) : Bool :=
  test (allowance c) v &&
  decide (p.bid v ≤ p.cap ∧ (v.b < 10 → p.bid v = 0)) &&
  (groups.all fun u => !compatible v u || decide (net p c v u + net p c u v ≤ c.f.bare)) &&
  (variants v).all (fun dk =>
    !decide (occurs v dk.1 dk.2) ||
      (List.range (v.b-v.t+1)).all (fun r =>
        (List.range (dk.1-v.b+1)).all fun y => decide
        ((v.a = true → 8 ≤ y) → vertexBill c v dk.1 dk.2 + weightedDelta c v dk.1 dk.2 +
          (sevenBill c a v dk.1 dk.2 r y + adj p v dk.1 r + rebate p v) ≤ c.f.vertex)))

structure Passed (c : Book) (a : AcrossRates) (p : Plan) : Prop where
  checks : Checked (allowance c)
  cap : ∀ v ∈ groups, p.bid v ≤ p.cap ∧ (v.b < 10 → p.bid v = 0)
  pair : ∀ v ∈ groups, ∀ u ∈ groups, compatible v u = true →
    net p c v u + net p c u v ≤ c.f.bare
  vertex : ∀ v ∈ groups, ∀ dk ∈ variants v, occurs v dk.1 dk.2 → ∀ r y, r ≤ v.b-v.t →
    y ≤ dk.1-v.b → (v.a = true → 8 ≤ y) →
      vertexBill c v dk.1 dk.2 + weightedDelta c v dk.1 dk.2 +
        (sevenBill c a v dk.1 dk.2 r y + adj p v dk.1 r + rebate p v) ≤ c.f.vertex

theorem read {c : Book} {a : AcrossRates} {p : Plan} (h : groups.all (testP c a p) = true) :
    Passed c a p := by
  simp only [testP,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq,List.mem_range] at h
  refine ⟨checked (List.all_eq_true.mpr fun v hv => (h v hv).1.1.1),
    fun v hv => (h v hv).1.1.2,?_,?_⟩
  · intro v hv u hu eq
    exact ((h v hv).1.2 u hu).resolve_left (by simp [eq])
  intro v hv dk hd cond r y hr hy
  exact ((h v hv).2 dk hd).resolve_left (fun no => no cond) r (by omega) y (by omega)

end
end Erdos151.Order67.Master.CutPrice
