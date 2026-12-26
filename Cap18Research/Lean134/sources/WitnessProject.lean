import Witness
import RelabelRoom
import GeneralLocal
import Order67G11CoreSizeNineteen
import WitnessOrder.SharpDensity
import WitnessOrder.SmallDensity
import Witness16.Pressure

/-!
# Project instance for the intrinsic floors

For supported orders at least 27, price_reduction reduces low excess to
order 27 and maximum degree eleven. The order-27 density test then applies.
Thus this path does not use the independent Witness16.Density argument.
-/

namespace Erdos151.Cap18

open Erdos151.GeneralLower Erdos151.GeneralContactEstimates
open scoped Classical

private theorem order_free {R : SimpleGraph (Fin 67)} (free : R.CliqueFree 4) :
    Order67.Reduction.K4Free (toOrderGraph R) := by
  intro v x y z vx vy vz tri
  exact graphCliqueFour_false free vx vy vz tri.1 tri.2.1 tri.2.2

private theorem large_floor {n} {G Q : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4)
    (w : Witness G Q) (lo : 27 ≤ order Q) : 16 ≤ exc Q := by
  by_contra! low
  have free : Q.CliqueFree 4 := h4.anti (fun _ _ e => (w.1 e).1)
  have room := Relabel.room free w.2 low
  obtain ⟨R,⟨l⟩⟩ := WitnessCopy.exists_copy (t := 67) Q (by omega) (by omega)
  have f := l.free free
  have m := l.minimal w.2
  rw [l.order_eq, GeneralLocal.order_eq_exterior_order_67] at lo
  rw [l.exc_eq, GeneralLocal.exc_eq_lower33_exc_67] at low
  obtain ⟨sz,ex,mx⟩ := Witness16.price_reduction (order_free f)
    (minimal_iff_orderMinimal.mp m) lo low
  rw [← GeneralLocal.order_eq_exterior_order_67] at sz
  rw [← GeneralLocal.exc_eq_lower33_exc_67] at ex
  have top (i) : R.degree i ≤ 15 := by
    have d := mx i
    rw [← GeneralLocal.graphDegree_eq_reduction_degree_67, WitnessCopy.degree_eq] at d
    omega
  have := Order27.density_through_27 f m (fun i _ => top i) (by omega) sz.le
  omega

instance projectWitnessInputs : WitnessInputs where
  intrinsic := by
    intro n G Q h4 w
    rw [Relabel.support_size]
    exact (PaidDeletion.DirectBand.critical_of_witness h4 w).nineteen
  degree := by
    intro n G Q h4 w v
    rw [Relabel.support_size]
    exact (PaidDeletion.DirectBand.critical_of_witness h4 w).degree_add_ten v
  large := large_floor
  small := by
    intro n Q free m top pos size
    exact Order27.density_through_27 free m (fun i _ => top i) pos size
  sharp := by
    intro R free m top edge
    apply Order27.ratio_thirteen free m
    · intro i hi
      obtain ⟨j,e⟩ := Order27.mem_sites.mp hi
      exact top i j e
    · unfold Order27.Thin
      omega
    · omega
  pressure := by
    intro R free m small
    have k := order_free free
    have minR := minimal_iff_orderMinimal.mp m
    rw [GeneralLocal.exc_eq_lower33_exc_67] at small
    refine ⟨Order67.LowerDensity.slack (toOrderGraph R),
      Order67.LowerDensity.score (toOrderGraph R), ?_, ?_, ?_, ?_⟩
    · exact fun v => (Witness16.slack_local k minR small v).1
    · rw [← GeneralLocal.exterior_total_eq_finset_67, GeneralLocal.exc_eq_lower33_exc_67,
        GeneralLocal.order_eq_exterior_order_67]
      exact Order67.LowerDensity.slackBound minR
    · intro v w e
      have hv : Order67.Exterior41.support (toOrderGraph R) v := ⟨w,e⟩
      rw [GeneralLocal.graphDegree_eq_reduction_degree_67]
      simp only [Order67.LowerDensity.slack, Order67.Exterior41.weight,
        Order67.Exterior41.keep, hv, if_true, mul_one]
    · intro v w e d
      rw [GeneralLocal.graphDegree_eq_reduction_degree_67] at d ⊢
      exact Witness16.score_large k minR ⟨w,e⟩ d

theorem project_intrinsic16 {n} {G Q : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4)
    (w : Witness G Q) : 19 ≤ order Q ∧ 16 ≤ exc Q :=
  intrinsic16 h4 w

#print axioms project_intrinsic16

end Erdos151.Cap18
