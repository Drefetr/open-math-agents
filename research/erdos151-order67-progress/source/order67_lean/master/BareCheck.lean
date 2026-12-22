import order67_lean.master.AcrossModel

/-! At most six active vertices can leave before an order-28 witness
is lost. Bare neighbours at the root are independent among those
vertices. With excess at most 46, their number bounds the number of
additional deletions. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
noncomputable section

def bareFloor (d u v : Nat) : Int :=
  let a := minimum12 d 0
  let b := min a (minimum12 d 1)
  let c := min b (minimum12 d 2)
  let f := min c (minimum12 d 3)
  if u+v = 0 then min f (minimum12 d 4) else if u+v = 1 then f
  else if u ≤ 2 then c else if u = 3 then b else a

def bareRoot (H _top : Nat) (p : Key) (d k r a : Nat) : Int :=
  let m := d - p.b
  let j := m - a
  ((H : Int) - 2 * p.t) * ((d : Int) + p.b) + 2 * (13 - (d : Int)) * j +
    if p.high then linkMax m k - bareFloor d r a - 38 * m
    else 2 * (6 - (p.b : Int)) * j

def bareBill (c : Book) (z : AcrossRates) (p : Key) (d k r a : Nat) : Int :=
  (z.hi : Int) * bareRoot c.H z.top p d k r a +
    (z.ai2 : Int) * Across.term z.lim d (p.b-p.t-r) r a (d-p.b-a) p.a +
    z.xr * ((r : Int) - (if p.a then (p.b : Int) else 0)) +
    z.xt * ((if p.high then (r : Int) else 0) - (if p.a then (p.t : Int) else 0)) +
    z.xs * ((a : Int) - (if p.a then ((d-p.b : Nat) : Int) else 0)) +
    z.xa * (if p.a then ((a : Int) - 8) else 0)

def bareTest (c : Book) (a : AcrossRates) (p : Key) : Bool :=
  test (loose c) p && (variants p).all (fun dk =>
    !decide (occurs p dk.1 dk.2) ||
      (List.range (p.b-p.t+1)).all (fun u =>
        (List.range (dk.1-p.b+1)).all fun y => decide
        ((p.a = true → 8 ≤ y) → (p.a = false → y = dk.1-p.b) → vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 +
          bareBill c a p dk.1 dk.2 u y ≤ c.f.vertex)))

structure BareChecked (c : Book) (a : AcrossRates) : Prop where
  checks : Checked (loose c)
  vertex : ∀ p ∈ groups, ∀ dk ∈ variants p, occurs p dk.1 dk.2 → ∀ u y, u ≤ p.b-p.t →
    y ≤ dk.1-p.b → (p.a = true → 8 ≤ y) →
    (p.a = false → y = dk.1-p.b) → vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 + bareBill c a p dk.1 dk.2 u y ≤ c.f.vertex

theorem bare_of_test {c : Book} {a : AcrossRates} (h : groups.all (bareTest c a) = true) :
    BareChecked c a := by
  simp only [bareTest,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq,List.mem_range] at h
  refine ⟨checked (List.all_eq_true.mpr (fun p hp => (h p hp).1)),?_⟩
  intro p hp dk hd cond u y hu hy
  exact ((h p hp).2 dk hd).resolve_left (fun x => x cond) u (by omega) y (by omega)

end
end Erdos151.Order67.Master
