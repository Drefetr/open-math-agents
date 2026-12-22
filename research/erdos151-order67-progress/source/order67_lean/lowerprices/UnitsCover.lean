import order67_lean.lowerprices.Units
import order67_lean.lowerprices.Payments

/-! Every nonisolated common-neighbour contact is funded by an actual unit.
At each donor y a two-edge path precludes the closing edge even in F y. -/
namespace Erdos151.Order67.LowerPrices.Links
open Reduction Exterior41
open scoped Classical
noncomputable section

variable {G : Host} {k : V → Nat} (L : Links G k)

private def via (G : Host) (v y w : V) : Prop :=
  Pay.outsider G v w ∧ G.adj v y ∧ G.adj w y ∧ ∃ z, G.adj v z ∧ G.adj w z ∧ G.adj y z

private theorem via_info {v y w : V} (a : via G v y w) :
    (marked G).adj y v ∧ (marked G).adj y w ∧ w ≠ v ∧ ¬ (L.F y).adj v w := by
  obtain ⟨out,vy,wy,z,vz,wz,yz⟩ := a
  exact ⟨⟨G.symm vy,z,G.symm yz,G.symm vz⟩,⟨G.symm wy,z,G.symm yz,G.symm wz⟩,
    out.1,fun e => L.free y v w z ⟨e,L.extendsLink y w z (G.symm wy) yz wz,
      (L.F y).symm (L.extendsLink y v z (G.symm vy) yz vz)⟩⟩

private theorem donor (v y : V) : (count (via G v y) : Int) ≤ L.u v y := by
  by_cases m : (marked G).adj y v
  · let rest := fun w => (marked G).adj y w ∧ w ≠ v
    have lt : count rest < degree (marked G) y :=
      count_lt (fun _ a => a.1) m (fun a => a.2 rfl)
    have dis : count (via G v y) + degree (L.F y) v ≤ count rest := by
      refine count_disjoint_le (fun w a => ?_) (fun w e => ?_) (fun _ a => (L.via_info a).2.2.2)
      · exact ⟨(L.via_info a).2.1,(L.via_info a).2.2.1⟩
      · exact ⟨L.onLink y w v ((L.F y).symm e),fun eq => (L.F y).loopless v (eq ▸ e)⟩
    simp only [u,units,m,if_true]
    omega
  rw [count_empty (fun _ a => m (L.via_info a).1)]
  exact L.nonneg v y

theorem cover : Pay.UnitsCover G (fun v => Exterior41.total (L.u v)) := by
  intro v
  unfold Pay.U
  simp only [← indicator,take_out]
  rw [transpose]
  apply total_le
  intro y
  refine Int.le_trans ?_ (L.donor v y)
  rw [← indicator]
  apply total_le
  intro w
  by_cases a : Pay.outsider G v w <;> simp [keep,via,a]
  split <;> omega

end
end Erdos151.Order67.LowerPrices.Links
