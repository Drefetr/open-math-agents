import order67_lean.master.AcrossModel
import order67_lean.master.BareDrop

/-! Charge seven copies of each high-root width, crediting the
additional incidence debt created by its closed neighbourhood. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
noncomputable section

def sevenDrop (u v : Nat) : Int := max (highDrop (u+v)) (8*(u : Int))

def sevenValue (d j : Nat) : Int :=
  7 * minimum12 d j + if j = 0 then 0 else 92

def sevenFloor (top d u v : Nat) : Int :=
  let bound := sevenDrop u v
  let add := fun (j : Nat) (s : Int) =>
    if j + u + v ≤ 6 ∧ bound + 18 + 8*((j : Int)-1) ≤ top then min (sevenValue d j) s else s
  [1,2,3,4,5].foldr add (sevenValue d 0)

def sevenRoot (H top : Nat) (p : Key) (d k r a : Nat) : Int :=
  let m := d - p.b
  let j := m - a
  7 * (((H : Int) - 2 * p.t) * ((d : Int) + p.b) + 2 * (13 - (d : Int)) * j +
    if p.high then linkMax m k - 38 * m
    else 2 * (6 - (p.b : Int)) * j) +
    ((p.t : Int) + j) * r - if p.high then sevenFloor top d r a else 0

def sevenBill (c : Book) (z : AcrossRates) (p : Key) (d k r a : Nat) : Int :=
  (z.hi : Int) * sevenRoot c.H z.top p d k r a +
    (z.ai2 : Int) * Across.term z.lim d (p.b-p.t-r) r a (d-p.b-a) p.a +
    z.xr * ((r : Int) - (if p.a then (p.b : Int) else 0)) +
    z.xt * ((if p.high then (r : Int) else 0) - (if p.a then (p.t : Int) else 0)) +
    z.xs * ((a : Int) - (if p.a then ((d-p.b : Nat) : Int) else 0)) +
    z.xa * (if p.a then ((a : Int) - 8) else 0)

def sevenTest (clean : Bool) (c : Book) (a : AcrossRates) (p : Key) : Bool :=
  test (loose c) p && (variants p).all (fun dk =>
    !decide (occurs p dk.1 dk.2) ||
      (List.range (p.b-p.t+1)).all (fun u =>
        (List.range (dk.1-p.b+1)).all fun y => decide
        ((p.a = true → 8 ≤ y) → (clean = true → p.a = false → y = dk.1-p.b) → vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 +
          sevenBill c a p dk.1 dk.2 u y ≤ c.f.vertex)))

structure SevenChecked (clean : Bool) (c : Book) (a : AcrossRates) : Prop where
  checks : Checked (loose c)
  vertex : ∀ p ∈ groups, ∀ dk ∈ variants p, occurs p dk.1 dk.2 → ∀ u y, u ≤ p.b-p.t →
    y ≤ dk.1-p.b → (p.a = true → 8 ≤ y) →
    (clean = true → p.a = false → y = dk.1-p.b) → vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 + sevenBill c a p dk.1 dk.2 u y ≤ c.f.vertex

theorem seven_of_test {clean : Bool} {c : Book} {a : AcrossRates} (h : groups.all (sevenTest clean c a) = true) :
    SevenChecked clean c a := by
  simp only [sevenTest,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq,List.mem_range] at h
  refine ⟨checked (List.all_eq_true.mpr (fun p hp => (h p hp).1)),?_⟩
  intro p hp dk hd cond u y hu hy
  exact ((h p hp).2 dk hd).resolve_left (fun x => x cond) u (by omega) y (by omega)

end
end Erdos151.Order67.Master
