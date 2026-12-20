import order67_lean.master.Peel35
import order67_lean.pathrank.Accounting

/-! Compare the peeled exterior with the sharp integer Turán bound
on its own marked edges. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33 PathRank
open scoped Classical
open private partition_mantel turan_num square from order67_lean.pathrank.Accounting
local notation "sumV" => Exterior41.total
variable {G : Host}

theorem peelTuran (k : K4Free G) (P : Set67) :
    mass G P P ≤ 2 * (((count P : Int) * count P) / 3) := by
  have h : 3 * mass G P P ≤ 2 * ((count P : Int) * count P) := by
    by_cases ex : ∃ v, P v
    · obtain ⟨A,B,v,_,_,a,size,bd⟩ := maxcut G P ex
      have t := partition_mantel (v := v) (A := A) k (fun i h => (a i h).2)
      rw [size]
      exact turan_num (by omega)
    have nil : mass G P P = 0 := by
      unfold mass
      rw [← total_zero]
      exact total_congr fun i => by simp [keep,show ¬ P i from fun hi => ex ⟨i,hi⟩]
    rw [nil]
    have := square (count P : Int)
    omega
  rw [mass_eq] at h ⊢
  omega

private theorem exposed_mass (G : Host) :
    sumV (fun v => keep (exposed G v) ((Selection.a G v : Int) - degree (marked G) v)) +
      mass (marked G) (exposed G) (exposed G) = 0 := by
  unfold mass
  rw [← total_add,← total_zero]
  apply total_congr
  intro v
  have same : into (marked G) (complement (active G)) v = into (marked G) (exposed G) v :=
    Nat.le_antisymm (count_mono fun _ h => ⟨⟨h.1,v,(marked G).symm h.2⟩,h.2⟩)
      (count_mono fun _ h => ⟨h.1.1,h.2⟩)
  have := partition_degree (marked G) (active G) v
  unfold keep Selection.a
  split <;> omega

theorem exposedTuran (k : K4Free G) (cap : Cap G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) :
    let n := count (exposed G)
    9*(n:Int) + supportSize G - 32 ≤ 2*(crossing G + ((n:Int)*n)/3) ∧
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
