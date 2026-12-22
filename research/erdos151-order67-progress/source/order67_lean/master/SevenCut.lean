import order67_lean.master.CrossOdd
import order67_lean.master.CrossSign
import order67_lean.lowerprices.Selection

/-! For at most seven marked edges across the cut, a good colouring
of the exterior extends to a partial signing. No signing can touch an
edge in a reduced graph, so the exterior has no marked edges. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem seven_cut (k : K4Free G) (stop : NoSigning G) (few : crossing G ≤ 7) :
    ∀ x y, ¬ active G x → ¬ active G y → ¬ (marked G).adj x y := by
  have ext : Colourable (inherited G (Selection32.outside G)) := by
    apply WitnessCore.colourable_compl_iff_hit.mpr
    intro Q w
    obtain ⟨v,hv⟩ := WitnessCore.support_nonempty w.2
    exact ⟨v,hv,WitnessCore.support_sub_active w hv⟩
  obtain ⟨b,g⟩ := ext
  rw [crossing_eq] at few
  obtain ⟨d⟩ := Selection32.Conflict.labels_cross (G := G) few
  have sz := Selection32.Conflict.card_cross d
  have s : Selection32.crossings G ≤ 7 := few
  obtain ⟨p,a,c⟩ := cross_colour k d (by omega) b g.1
  exact outside_empty stop d b g p a c

theorem seven_degree (k : K4Free G) (stop : NoSigning G) (few : crossing G ≤ 7)
    (v : V) (off : ¬ active G v) : Selection.a G v = degree G v - bareDegree G v := by
  have z : into (marked G) (complement (active G)) v = 0 :=
    count_empty fun y e => seven_cut k stop few v y off e.1 e.2
  have := partition_degree (marked G) (active G) v
  have := degree_split G v
  unfold Selection.a
  omega

end Erdos151.Order67.Master
