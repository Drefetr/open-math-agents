import order67_lean.master.CaseData

/-! Slack at a witness vertex with an independent subset of its link.
The two incidence sums cancel by symmetry, so no external edge budget
is needed. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank
open scoped Classical

theorem gain11 {Q : Host} (k : K4Free Q) (m : Minimal Q) {v : V}
    (d : degree Q v = 11) (S : Set67) (ss : ∀ z, S z → Q.adj v z)
    (ind : ∀ i j, S i → S j → ¬ Q.adj i j) :
    204 + 136 * (2 * (count S : Int) - 11) ≤ LowerDensity.slack Q v := by
  let T := Q.adj v
  have hv : support Q v := WitnessCore.support_iff_degree_pos.mpr (by omega)
  have aux : LowerDensity.score Q v + 272 * (count S : Int) + 34 * mass Q T S ≤
      620 * (degree Q v : Int) + 34 * mass Q S T := by
    rw [LowerDensity.score,link_into]
    change 52 * mass Q T T - total (fun i => keep (T i) (tenSigned Q (fun _ => False) v i)) +
      272 * (count S : Int) + 34 * mass Q T S ≤
      620 * (count T : Int) + 34 * mass Q S T
    unfold mass
    rw [← indicator,← indicator,← total_mul,← total_mul,← total_mul,← total_mul,
      ← total_mul,← total_sub,← total_add,← total_add,← total_add]
    apply total_le
    intro i
    by_cases e : T i
    · have hi : into Q T i + 4 ≤ degree Q v := (R13.root_strong k m hv).codegree k e
      have lo : into Q S i ≤ into Q T i := count_mono fun j h => ⟨ss j h.1,h.2⟩
      have fee : 52 * (into Q T i : Int) - tenSigned Q (fun _ => False) v i ≤
          52 * (into Q T i : Int) + tenFee Q (fun _ => False) v i := by
        have := (tenFee_bounds Q (fun _ => False) v i).1
        unfold tenSigned keep
        split <;> split <;> omega
      have rates : 52 * (into Q T i : Int) + tenFee Q (fun _ => False) v i ≤
          348 + 34 * (into Q T i : Int) ∧
          52 * (into Q T i : Int) + tenFee Q (fun _ => False) v i +
            34 * (into Q T i : Int) ≤ 620 := by
        unfold tenFee tenPrice T at *
        split <;> omega
      by_cases s : S i
      · have zero : into Q S i = 0 := count_empty fun j h => ind i j s h.1 h.2
        simp only [keep,if_pos e,if_pos s,zero]
        omega
      simp only [keep,if_pos e,if_neg s]
      omega
    have out : ¬ S i := fun h => e (ss i h)
    simp [keep,e,out]
  rw [mass_symm Q T S,d] at aux
  simp only [LowerDensity.slack,weight,keep,if_pos hv]
  omega

end Erdos151.Order67.Master
