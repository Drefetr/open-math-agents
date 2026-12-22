import order67_lean.master.Wide36Geometry
import order67_lean.master.Initial34

/-! At 39 highs the active graph consists of the 28 lows. Every
witness spans these vertices, and every marked edge outside the
active graph has a mixed high as an endpoint. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
variable {G : Host}

theorem size39 (f : Facts G) (eq : Reduction.highCount G = 39)
    (fl : WitnessCore.OrderFloor G 28) : supportSize G = 28 := by
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have lower : 28 ≤ supportSize G := Nat.le_trans (fl Q w) (WitnessCore.order_le_supportSize w)
  have := f.top
  omega

theorem span39 (f : Facts G) (eq : Reduction.highCount G = 39)
    (fl : WitnessCore.OrderFloor G 28) :
    ∀ Q, Witness G Q → order Q = supportSize G := by
  intro Q w
  have := size39 f eq fl
  have lower : 28 ≤ order Q := fl Q w
  have upper : order Q ≤ supportSize G := WitnessCore.order_le_supportSize w
  omega

theorem low39 (f : Facts G) (eq : Reduction.highCount G = 39)
    (fl : WitnessCore.OrderFloor G 28) (v : V) : active G v ↔ ¬ high G v := by
  refine ⟨fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a),?_⟩
  intro low
  apply Classical.byContradiction
  intro off
  have := size39 f eq fl
  have := Across.inactive_count f.free f.cap
  have incl : count (fun w => w = v) ≤ count (Selection.inactive G) :=
    count_mono fun _ h => h.symm ▸ (show Selection.inactive G v from ⟨off,low⟩)
  rw [count_singleton] at incl
  omega

theorem outside39 (f : Facts G) (eq : Reduction.highCount G = 39)
    (fl : WitnessCore.OrderFloor G 28) : exposed G = Initial34.mixed G := by
  funext v
  simp only [exposed,Initial34.mixed,low39 f eq fl,not_not]

theorem able39 (f : Facts G) (eq : Reduction.highCount G = 39)
    (fl : WitnessCore.OrderFloor G 28) :
    ∀ x, 1 ≤ Small35.low G x → Colourable (inherited G (highExterior G x)) := by
  intro x hit
  apply Classical.byContradiction
  intro no
  obtain ⟨Q,w,h⟩ := WitnessCore.noncolourable_inherited_iff.mp no
  have bound : order Q + Small35.low G x ≤ supportSize G := by
    rw [Small35.low_eq]
    exact count_disjoint_le (fun _ a => WitnessCore.support_sub_active w a)
      (fun y p => (low39 f eq fl y).mpr p.1) (fun y a p => (h y a).2.2 p.2.1)
  have := span39 f eq fl Q w
  omega

end Erdos151.Order67.Master
