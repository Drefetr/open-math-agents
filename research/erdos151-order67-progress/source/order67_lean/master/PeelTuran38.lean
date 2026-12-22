import order67_lean.master.PeelTuran35

/-! Sharp Turán bound on the exterior with 38 highs. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
open private exposed_mass from order67_lean.master.PeelTuran35
local notation "sumV" => Exterior41.total
variable {G : Host}

theorem exposedTuran38 (k : K4Free G) (cap : Cap G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 38) :
    let n := count (exposed G)
    9*(n:Int) + supportSize G - 29 ≤ 2*(crossing G + ((n:Int)*n)/3) ∧
    -(2*(((n:Int)*n)/3)) ≤ sumV (fun v => keep (exposed G v)
      ((Selection.a G v : Int) - degree (marked G) v)) := by
  have lim := peelTuran (k.mono (marked_sub G)) (exposed G)
  have ext := exposed_mass G
  have card := Across.inactive_count k cap
  have add : sumV (fun v => keep (exposed G v)
        ((degree (marked G) v : Int) + Selection.a G v - (if high G v then 9 else 8))) +
      sumV (fun v => keep (exposed G v) ((Selection.a G v : Int) - degree (marked G) v)) +
      (count (exposed G) : Int) * 9 =
      2 * crossing G + count (Selection.inactive G) := by
    rw [crossing_eq,mass_symm,← total_keep,← indicator (Selection.inactive G)]
    unfold mass
    rw [← total_mul,← total_add,← total_add,← total_add]
    apply total_congr
    intro v
    have supportLow : Selection.inactive G v → support (marked G) v := by
      intro i
      have := degree_ge k cap done v
      have := degree_split G v
      have : ¬ 6 ≤ Reduction.bareDegree G v := i.2
      exact WitnessCore.support_iff_degree_pos.mpr (by omega)
    unfold Selection.a
    by_cases a : active G v
    · simp [keep,exposed,Selection.inactive,complement,a]
    by_cases b : high G v
    · by_cases c : support (marked G) v
      · simp [keep,exposed,Selection.inactive,complement,a,b,c]
        omega
      have d := mt WitnessCore.support_iff_degree_pos.mpr c
      have := partition_degree (marked G) (active G) v
      simp [keep,exposed,Selection.inactive,complement,a,b,c]
      omega
    have c := supportLow ⟨a,b⟩
    simp [keep,exposed,Selection.inactive,complement,a,b,c]
    omega
  have := peel35 k cap stop
  dsimp only
  constructor <;> omega

end Erdos151.Order67.Master
