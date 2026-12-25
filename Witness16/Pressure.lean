import Witness16.Screens
import order67_lean.lowerdensity.Double

/-!
The price bounds here apply to an isolated critical graph. For a candidate
of excess at most fourteen every degree is at most 22. For degrees 14–22
use the codegree bound and the vanishing of tenPrice at codegree ≥ 5.
No ambient graph or bound on a safe set is needed.
-/
namespace Erdos151.Witness16
open Order67 Order67.Reduction Order67.Exterior41 Order67.PathRank
open Order67.LowerDensity Order67.Lower33
open scoped Classical

variable {Q : Host} {v : V}

theorem degree_from_excess (k : K4Free Q) (m : Minimal Q) (upper : exc Q ≤ 14)
    (v : V) : degree Q v ≤ 22 := by
  have pos (u : V) : 0 ≤ weight Q u := by
    by_cases e : support Q u
    · have := WitnessCore.minimum_degree k m e
      simp only [weight,keep,e,if_true]
      omega
    simp [weight,keep,e,isolated e]
  have h := pointBound pos v
  rw [sum_weight] at h
  change weight Q v ≤ exc Q at h
  unfold weight keep at h
  split at h <;> omega

def rate (d : Nat) : Int := max 484 (52 * ((d : Int)-4))

theorem score_large (k : K4Free Q) (m : Minimal Q) (hv : support Q v)
    (dv : 11 ≤ degree Q v) :
    score Q v ≤ rate (degree Q v) * (degree Q v : Int) := by
  let S := Q.adj v
  let X : Set67 := fun _ => False
  rw [LowerDensity.score,link_into]
  change 52 * mass Q S S - total (fun i => keep (S i) (tenSigned Q X v i)) ≤
    rate (degree Q v) * (count S : Int)
  unfold mass
  rw [← indicator,← total_mul,← total_mul,← total_sub]
  apply total_le
  intro i
  by_cases e : Q.adj v i
  · have hi : into Q S i + 4 ≤ degree Q v := (R13.root_strong k m hv).codegree k e
    have dark : ¬ outsideLight Q X v := fun t => by have := t.2; omega
    have hb : 52 * (into Q S i : Int) + tenFee Q X v i ≤ rate (degree Q v) := by
      have cost (j : Nat) : 52 * (into Q S i : Int) + tenPrice (into Q S i) j ≤
          rate (degree Q v) := by
        have t := tenPrice_bounds (into Q S i) j
        unfold rate
        by_cases high : 4 < into Q S i
        · rw [t.2.2 high]
          exact Int.le_trans (by omega) (Int.le_max_right ..)
        exact Int.le_trans (by omega) (Int.le_max_left ..)
      exact cost _
    have pos : 0 ≤ tenFee Q X v i := (tenFee_bounds ..).1
    have yes : S i := e
    by_cases light : outsideLight Q X i <;>
      simp only [keep,tenSigned,dark,yes,light,if_true,if_false,Int.mul_one] <;> omega
  · have no : ¬ S i := e
    simp [keep,no]

private theorem rates : ∀ d : Fin 23, 11 ≤ d.val →
    rate d.val * (d.val : Int) + 73 ≤ 488 + 1680 * ((d.val : Int)-8) ∧
    (12 ≤ d.val → rate d.val * (d.val : Int) + 1400 ≤ 488 + 1680 * ((d.val : Int)-8)) := by
  decide +kernel

theorem slack_local (k : K4Free Q) (m : Minimal Q) (upper : exc Q ≤ 14)
    (v : V) : 0 ≤ slack Q v ∧ (10 ≤ degree Q v → 73 ≤ slack Q v) ∧
      (12 ≤ degree Q v → 1400 ≤ slack Q v) := by
  by_cases h : support Q v
  · have tests := priceTests k m
    simp only [slack,weight,keep,h,if_true]
    by_cases sm : degree Q v ≤ 9
    · have bound : score Q v ≤ 488 + 1680 * ((degree Q v : Int)-8) :=
        tests.1 v ⟨h,id⟩ sm
      omega
    by_cases d : degree Q v = 10
    · have := tenStrict k m tests.2 d
      omega
    have up := degree_from_excess k m upper v
    have big : 11 ≤ degree Q v := by omega
    have bounds := rates ⟨degree Q v,by omega⟩ big
    dsimp only at bounds
    have := score_large k m h big
    omega
  · have off : ∀ j, ¬ Q.adj v j := fun _ e => h ⟨_,e⟩
    have nil (j) : degree (cut Q (Q.adj v)) j = 0 := count_empty fun _ e => off j e.2.1
    simp [slack,LowerDensity.score,keep,h,weight,isolated h,linkPairs,← sum_degree,nil,
      tenAdjustment,Exterior41.neighbours,off]

theorem price_reduction (k : K4Free Q) (m : Minimal Q)
    (lo : 27 ≤ order Q) (upper : exc Q < 16) :
    order Q = 27 ∧ exc Q = 14 ∧ ∀ v, degree Q v ≤ 11 := by
  have even : exc Q = 2 * edges Q - 8 * (order Q : Int) := by
    unfold exc
    rw [twice_edges]
  have small : exc Q ≤ 14 := by omega
  have h := slack_local k m small
  have pos := fun v => (h v).1
  have cost := nonnegTotal pos
  have budget := slackBound m
  have low : order Q ≤ 27 := by
    by_contra no
    have tight := slackIdentity Q
    have rk := (rank_iff Q).mp (triangle_rank m)
    have eq : triangles Q = edges Q := by omega
    have deg (v) (_ : support Q v) : degree Q v ≤ 9 := by
      have := pointBound pos v
      have := (h v).2.1
      omega
    have := square_bound k m deg eq
    omega
  refine ⟨by omega,by omega,fun v => ?_⟩
  have := pointBound pos v
  have := (h v).2.2
  omega

end Erdos151.Witness16
