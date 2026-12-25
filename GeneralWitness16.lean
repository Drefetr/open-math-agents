import GeneralWitnessRelabel
import GeneralLocal
import Witness16.Density

/-!
# Intrinsic excess at supported order at least 27

For an arbitrary label set `Fin n`, a minimal noncolourable K₄-free
graph with at least 27 supported vertices has excess at least 16.
No ambient degree, contact, cap, or numerical certificate is an input.
-/
namespace Erdos151.GeneralLower

variable {n : ℕ} {G Q : SimpleGraph (Fin n)}

/-- The order hypothesis concerns the support, even when the original
label set contains isolates. -/
theorem minimal_excess_sixteen (h4 : Q.CliqueFree 4) (m : Minimal Q)
    (lo : 27 ≤ order Q) : 16 ≤ exc Q := by
  by_contra! small
  have room := Relabel.room h4 m small
  obtain ⟨R,⟨l⟩⟩ := Relabel.exists_copy (t := 67) Q (by omega) (by omega)
  have size : 27 ≤ Order67.Exterior41.order (toOrderGraph R) := by
    rwa [← GeneralLocal.order_eq_exterior_order_67,← l.order_eq]
  have high := Witness16.excess_sixteen (l.free h4)
    (minimal_iff_orderMinimal.mp (l.minimal m)) size
  rw [← GeneralLocal.exc_eq_lower33_exc_67,← l.exc_eq] at high
  omega

theorem witness_excess_sixteen (h4 : G.CliqueFree 4) (w : Witness G Q)
    (lo : 27 ≤ order Q) : 16 ≤ exc Q :=
  minimal_excess_sixteen (h4.anti (fun _ _ e => (w.1 e).1)) w.2 lo

/-- In arguments using the pair (27,16), only the first floor needs
to be supplied separately. -/
theorem excess_sixteen_of_order_floor (h4 : G.CliqueFree 4) (size : OrderFloor G 27) :
    ∀ Q, Witness G Q → 16 ≤ exc Q :=
  fun Q w => witness_excess_sixteen h4 w (size Q w)

end Erdos151.GeneralLower
