import order67_lean.master.FrontRows36

/-! The exterior carries the whole marked cut. A high outside
the active set has at most seven marked edges. All exposed
vertices have at least five, including edges within the exterior. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
local notation "sumV" => Exterior41.total

theorem exposed_size36 {G : Host} (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (done : Complete G) (eq : Reduction.highCount G = 36) :
    let n := count (exposed G)
    5*(n:Int) ≤ crossing G + 2*(((n:Int)*n)/3) ∧
    crossing G ≤ 7*(n:Int) + 6*(31-(supportSize G:Int)) ∧
    crossing G ≤ 13*(n:Int) := by
  have c : sumV (fun v => keep (exposed G v) (Selection.a G v : Int)) = crossing G := by
    rw [crossing_eq,mass_symm]
    apply total_congr
    intro v
    by_cases a : active G v
    · simp [exposed,complement,a,keep]
    by_cases p : support (marked G) v
    · simp [Selection.a,exposed,complement,a,p,keep]
    have z : into (marked G) (active G) v = 0 := count_empty fun y hy => p ⟨y,hy.2⟩
    simp [exposed,complement,a,p,keep,z]
  have card := Across.inactive_count k cap
  have sub := inactive_exposed k cap done
  have lim := (exposedTuran36 k cap stop done eq).2
  have lo : 5*(count (exposed G):Int) +
      sumV (fun v => keep (exposed G v) ((Selection.a G v : Int) - degree (marked G) v)) ≤
      crossing G := by
    rw [← c,← indicator,← total_mul,← total_add]
    apply Exterior41.total_le
    intro v
    by_cases p : exposed G v
    · have m := WitnessCore.support_iff_degree_pos.mp p.2
      have hi : 5 ≤ degree (marked G) v := by
        apply Nat.le_of_not_gt
        intro small
        have := heavy_pure k stop (show degree (marked G) v ≤ 4 by omega)
        have := degree_split G v
        omega
      simp only [keep,if_pos p]
      omega
    simp [keep,p]
  have bound : crossing G ≤ 7*(count (exposed G):Int) + 6*(count (Selection.inactive G):Int) := by
    rw [← c,← indicator,← indicator,← total_mul,← total_mul,← total_add]
    apply Exterior41.total_le
    intro v
    have le : Selection.a G v ≤ degree (marked G) v := count_mono fun _ h => h.2
    have := degree_le k cap v
    have := degree_split G v
    by_cases p : exposed G v
    · by_cases h : high G v
      · have z : ¬ Selection.inactive G v := fun q => q.2 h
        have : 6 ≤ Reduction.bareDegree G v := h
        simp only [keep,if_pos p,if_neg z]
        omega
      have z : Selection.inactive G v := ⟨p.1,h⟩
      simp only [keep,if_pos p,if_pos z]
      omega
    simp only [keep,if_neg p]
    split <;> omega
  dsimp only
  omega

end Erdos151.Order67.Master
