import order67_lean.pathrank.Rank
import order67_lean.r13survival.Restore

/-! The pivot only needs a bound on the number of degree-thirteen
vertices of Q. Here one can afford a larger slope at degree ten and
avoid the ten-position catalogue in Q. The prescribed cost in H
still uses the sharper inequality from Rank. -/
namespace Erdos151.Order67.PathRank
open Reduction Exterior41
open scoped Classical

def NineLocal (H : Host) (X : Set67) : Prop :=
  ∀ w, outsideSet H X w → degree H w ≤ 9 →
    52 * linkPairs H w - tenAdjustment H X w ≤ 488 + 1680 * ((degree H w : Int) - 8)

variable {Q : Host}

/-- Every link position has codegree at most nine. At codegrees
five through nine the fee vanishes. At smaller codegrees it is at
most 276, so either way a position costs at most 484. -/
theorem spoke_bound (k : K4Free Q) (m : Minimal Q) (cap : ∀ i, degree Q i ≤ 13)
    {x : V} (hx : support Q x) :
    52 * linkPairs Q x - tenAdjustment Q (fun _ => False) x ≤ 484 * (degree Q x : Int) := by
  let X : Set67 := fun _ => False
  suffices 52 * linkPairs Q x ≤ 484 * (degree Q x : Int) + tenAdjustment Q X x by
    unfold X at this
    omega
  have unit : 484 * (degree Q x : Int) = neighbours Q (fun _ => 484) x := by
    rw [neighbours_const,Int.mul_comm]
  rw [unit,link_into]
  unfold tenAdjustment
  rw [← neighbours_mul,← neighbours_add]
  apply neighbours_le
  intro y e
  have d : into Q (Q.adj x) y + 4 ≤ degree Q x := (R13.root_strong k m hx).codegree k e
  have := cap x
  obtain ⟨nonneg,fee,zero⟩ := tenFee_bounds Q X x y
  by_cases a : outsideLight Q X x <;> by_cases b : outsideLight Q X y <;>
    simp [tenSigned,keep,a,b] <;> omega

/-- The contribution of a thirteen leaves at least 5076 units unused
at slope 2176. All other supported vertices have nonnegative slack. -/
theorem relaxed_budget (k : K4Free Q) (m : Minimal Q) (cap : ∀ i, degree Q i ≤ 13)
    (test : NineLocal Q (fun _ => False)) :
    5076 * (count (fun i => degree Q i = 13) : Int) ≤
      2020 * Lower33.exc Q - 760 * (order Q : Int) := by
  let X : Set67 := fun _ => False
  have upper : total (fun i => 52 * linkPairs Q i - tenAdjustment Q X i +
      5076 * keep (degree Q i = 13) 1) ≤
      total (fun i => 488 * keep (support Q i) 1 + 2176 * weight Q i) := by
    apply total_le
    intro i
    by_cases hi : support Q i
    · have lo := WitnessCore.minimum_degree k m hi
      by_cases small : degree Q i ≤ 9
      · have bound : 52 * linkPairs Q i - tenAdjustment Q X i ≤
            488 + 1680 * ((degree Q i : Int) - 8) := test i ⟨hi,id⟩ small
        simp [keep,hi,weight,show degree Q i ≠ 13 by omega]
        omega
      · have bound : 52 * linkPairs Q i - tenAdjustment Q X i ≤
            484 * (degree Q i : Int) := spoke_bound k m cap hi
        by_cases big : degree Q i = 13 <;> simp [keep,hi,big,weight] <;> omega
    · have off : ∀ j, ¬ Q.adj i j := fun _ e => hi ⟨_,e⟩
      have nil (j) : degree (cut Q (Q.adj i)) j = 0 := count_empty fun _ e => off j e.2.1
      simp [keep,hi,weight,isolated hi,linkPairs,← sum_degree,nil,tenAdjustment,neighbours,off]
  rw [total_add,total_sub,total_mul,total_mul,indicator,ten_cancel,total_add,total_mul,
    total_mul,indicator,sum_weight] at upper
  let big : Set67 := fun i => degree Q i = 13
  change 52 * total (linkPairs Q) - 0 + 5076 * (count big : Int) ≤
    488 * (count (support Q) : Int) + 2176 * (twice Q - 8 * (order Q : Int)) at upper
  change 5076 * (count big : Int) ≤ _
  have low : 3 * twice Q ≤ total (linkPairs Q) := triangle_rank m
  unfold Lower33.exc
  unfold order at *
  omega

theorem few_big (k : K4Free Q) (m : Minimal Q) (cap : ∀ i, degree Q i ≤ 13)
    (test : NineLocal Q (fun _ => False)) (size : 29 ≤ order Q) (hi : Lower33.exc Q ≤ 18) :
    count (fun i => degree Q i = 13) ≤ 2 := by
  have := relaxed_budget k m cap test
  omega

#print axioms relaxed_budget
#print axioms few_big

end Erdos151.Order67.PathRank
