import order67_lean.master.AcrossModel

/-! At an exterior vertex every marked neighbour is active. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
noncomputable section

def cleanTest (c : Book) (a : AcrossRates) (p : Key) : Bool :=
  test (loose c) p && (variants p).all (fun dk =>
    !decide (occurs p dk.1 dk.2) ||
      (List.range (p.b-p.t+1)).all (fun u =>
        (List.range (dk.1-p.b+1)).all fun y => decide
        ((p.a = true → 8 ≤ y) → (p.a = false → y = dk.1-p.b) → vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 +
          acrossBill c a p dk.1 dk.2 u y ≤ c.f.vertex)))

structure CleanChecked (c : Book) (a : AcrossRates) : Prop where
  checks : Checked (loose c)
  vertex : ∀ p ∈ groups, ∀ dk ∈ variants p, occurs p dk.1 dk.2 → ∀ u y, u ≤ p.b-p.t →
    y ≤ dk.1-p.b → (p.a = true → 8 ≤ y) →
    (p.a = false → y = dk.1-p.b) → vertexBill c p dk.1 dk.2 + weightedDelta c p dk.1 dk.2 + acrossBill c a p dk.1 dk.2 u y ≤ c.f.vertex

theorem clean_of_test {c : Book} {a : AcrossRates} (h : groups.all (cleanTest c a) = true) :
    CleanChecked c a := by
  simp only [cleanTest,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq,List.mem_range] at h
  refine ⟨checked (List.all_eq_true.mpr (fun p hp => (h p hp).1)),?_⟩
  intro p hp dk hd cond u y hu hy
  exact ((h p hp).2 dk hd).resolve_left (fun x => x cond) u (by omega) y (by omega)

end
end Erdos151.Order67.Master
