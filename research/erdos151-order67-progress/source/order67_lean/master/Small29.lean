import order67_lean.master.Exclude29
import order67_lean.master.SmallTerminal
import order67_lean.master.SmallWalk
import order67_lean.master.Heavy

/-! Close the two short residuals of the ordinary comparison by keeping
the weight on the remaining bare degrees. The no-signing hypothesis
makes the fee cover every unit of high width above 21. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
open scoped Classical
variable {G : Host}

theorem width_fee29 (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (eq : highCount G = 29) :
    4 * (residual G (fun _ => True) + debt G - 1293) ≤ fees29 G (fun _ => True) := by
  have s : Exterior41.total (fun v =>
      4 * (2 * (degree (Trim.bare G) v : Int) + degree (marked G) v +
        keep (active G v) (5 - (bareDegree G v : Int)))) ≤
      Exterior41.total (fun v => keep True 72 + keep (high G v) 12 +
        smallFee29 (bareDegree G v)) := by
    apply Exterior41.total_le
    intro v
    have splitD := degree_split G v
    have top := degree_le k cap v
    have bare : degree (Trim.bare G) v = bareDegree G v := rfl
    have pure := @heavy_pure G v k stop
    by_cases a : active G v
    · have := WitnessCore.active_low k cap a
      simp only [keep,if_pos a,if_true,high,smallFee29]
      omega
    simp only [keep,if_neg a,if_true,high,smallFee29]
    omega
  rw [total_mul,total_add,total_add,total_mul,total_add,total_add,total_keep,total_keep,
    sum_degree,sum_degree,← debt_eq,← fees29_root,count_all] at s
  have sz : count (high G) = 29 := eq
  rw [sz] at s
  rw [residual,mass_univ,mass_univ]
  omega

theorem exclude29 (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (bad : ¬ Colourable (marked G)) (eq : highCount G = 29)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (lo : 18 ≤ exc (J G)) (hi : exc (J G) ≤ 88)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {r : V → Nat} (L : Links G r) (src : Inputs L) (ret : ∀ x, Retains G x (r x)) : False := by
  by_cases small : (exc (J G) = 18 ∨ exc (J G) = 28) ∧ debt G ≤ 34
  case neg => exact exclude29_ordinary k cap stop bad eq fl ex lo hi small nine ten L src ret
  have top := support_bound k cap
  obtain ⟨j,S,c,sz,jlo,jhi,one,pay⟩ :=
    small_walk k cap bad fl ex (by omega) small.1 small.2
  have term := small_terminal cap nine ten sz jlo jhi c
  have fee := width_fee29 k cap stop eq
  have lower := internal_le_debt k cap
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp bad
  have size := Nat.le_trans (fl Q w) (WitnessCore.order_le_supportSize w)
  have zero := saving_zero stop ret
  unfold Trim.saving at zero
  have fullEq : residual G (fun _ => True) = 2 * twice (Trim.bare G) + twice (marked G) := by
    rw [residual,mass_univ,mass_univ]
  unfold smallPotential at pay
  rcases small.1 with a|a
  · have := one a
    apply price29_false k cap eq L src (loss := 2) (by omega)
    exact price29_mono (by decide : price29 27 18 18 2 = true)
      (by omega) (by omega) (by omega) (by decide)
  by_cases h : debt G ≤ 28
  · apply price29_false k cap eq L src (loss := 25) (by omega)
    exact price29_mono (by decide : price29 27 28 28 25 = true)
      (by omega) (by omega) (by omega) (by decide)
  apply price29_false k cap eq L src (loss := 26) (by omega)
  exact price29_mono (by decide : price29 27 28 29 26 = true)
    (by omega) (by omega) (by omega) (by decide)

end Erdos151.Order67.Master
