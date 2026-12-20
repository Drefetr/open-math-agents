import order67_lean.master.PathSender
import order67_lean.lowerdensity.Prices

/-! Transport the ordinary prices from a glued minimal obstruction.
Free vertices retain their degrees and all edges in their links.
Path vertices can change degree, so use the labels of the larger graph
and sum their charges only on edges leaving the path. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank LowerDensity
open scoped Classical
variable {Q H M : Host} {X : Set67} {v x y z w i j : V}

private theorem deg_same (s : PathExtension H M X) (h : support H i) (o : ¬ X i) :
    degree M i = degree H i := congrArg count (s.same h o)

private theorem joint_same (s : PathExtension H M X) (hi : support H i)
    (hj : support H j) (free : ¬ X i ∨ ¬ X j) :
    into M (M.adj i) j = into H (H.adj i) j := by
  refine Nat.le_antisymm (count_mono ?_) (count_mono (fun _ e => ⟨s.sub e.1,s.sub e.2⟩))
  intro t a
  have ht : support H t := by
    rcases free with f|f
    · exact ⟨i,H.symm (s.same hi f ▸ a.1)⟩
    · exact ⟨j,H.symm (s.same hj f ▸ a.2)⟩
  exact ⟨s.induced hi ht a.1,s.induced hj ht a.2⟩

private theorem link_same (s : PathExtension H M X) (hi : support H i) (o : ¬ X i) :
    linkPairs M i = linkPairs H i := by
  rw [link_into,link_into]
  unfold neighbours
  apply total_congr
  intro j
  by_cases a : H.adj i j
  · have b := joint_same (j := j) s hi ⟨_,H.symm a⟩ (.inl o)
    simp only [keep,if_pos a,if_pos (s.sub a),b]
  have no : ¬ M.adj i j := fun e => a (s.same hi o ▸ e)
  simp [keep,a,no]

theorem extended_diamond (s : PathExtension H M X) (cov : CatalogueCover M) :
    OutsideDiamond H X := by
  have d := cov.diamond (fun _ h => WitnessCore.minimum_degree s.free s.minimal h)
  intro w i j t ow oi oj ot dw di dj dt wi wj wt ij it
  exact d w i j t ((deg_same (i := w) s ⟨_,wi⟩ ow).trans dw)
    ((deg_same (i := i) s ⟨_,H.symm wi⟩ oi).trans di)
    ((deg_same (i := j) s ⟨_,H.symm wj⟩ oj).trans dj)
    ((deg_same (i := t) s ⟨_,H.symm wt⟩ ot).trans dt)
    (s.sub wi) (s.sub wj) (s.sub wt) (s.sub ij) (s.sub it)

private noncomputable def flow (M : Host) (X : Set67) (i j : V) : Int :=
  keep (¬ (X i ∧ X j)) (tenSigned M (fun _ => False) i j)

private noncomputable def bill (H M : Host) (X : Set67) (i : V) : Int :=
  neighbours H (flow M X i) i

private noncomputable def cost (H M : Host) (X : Set67) (i : V) : Int :=
  52 * linkPairs H i - bill H M X i - 156 * ((degree H i : Int) - degree (cut H X) i)

private theorem cancel_bill (H M : Host) (X : Set67) :
    Exterior41.total (bill H M X) = 0 := by
  let f := fun i j => keep (H.adj i j) (flow M X i j)
  have b : Exterior41.total (fun i => Exterior41.total (f i)) +
      Exterior41.total (fun j => Exterior41.total (fun i => f i j)) = 0 := by
    rw [← total_add, ← total_zero]
    apply total_congr
    intro i
    rw [← total_add, ← total_zero]
    apply total_congr
    intro j
    by_cases e : H.adj i j
    · by_cases hi : X i <;> by_cases hj : X j <;>
        simp [f,e,H.symm e,flow,hi,hj,tenSigned,tenFee_symm M _ j i,keep] <;> omega
    · have no : ¬ H.adj j i := fun g => e (H.symm g)
      simp [f,keep,e,no]
  rw [← transpose f] at b
  change Exterior41.total (fun i => Exterior41.total (f i)) = 0
  omega

private theorem outside_bill (s : PathExtension H M X) (hi : support H i) (o : ¬ X i) :
    bill H M X i = tenAdjustment M (fun _ => False) i := by
  unfold bill tenAdjustment neighbours
  exact total_congr fun j => by simp only [flow,s.same hi o,o,false_and,not_false_eq_true,keep,if_true]

private theorem outside_estimate (s : PathExtension H M X) (tests : PriceTests M)
    (hi : support H i) (o : ¬ X i) (cap : degree H i ≤ 13) :
    cost H M X i ≤ 1524 * weight H i - 760 := by
  have hm : support M i := by obtain ⟨j,a⟩ := hi; exact ⟨j,s.sub a⟩
  have d := deg_same s hi o
  have local' : LowerDensity.score M i ≤ 488 + 1680 * ((degree M i : Int) - 8) := by
    by_cases sm : degree M i ≤ 9
    · exact tests.1 i ⟨hm,id⟩ sm
    by_cases t : degree M i = 10
    · have := tenStrict s.free s.minimal tests.2 t
      omega
    have hi' := (R13.root_strong s.free s.minimal hm)
    have line : LowerDensity.score M i ≤ 484 * (degree M i : Int) := by
      let Z : Set67 := fun _ => False
      suffices 52 * linkPairs M i ≤ 484 * (degree M i : Int) + tenAdjustment M Z i by
        unfold LowerDensity.score
        unfold Z at this
        omega
      rw [show 484 * (degree M i : Int) = neighbours M (fun _ => 484) i by
        rw [neighbours_const,Int.mul_comm],link_into]
      unfold tenAdjustment
      rw [← neighbours_mul,← neighbours_add]
      apply neighbours_le
      intro y e
      have : into M (M.adj i) y + 4 ≤ degree M i := hi'.codegree s.free e
      obtain ⟨nonneg,fee,zero⟩ := tenFee_bounds M Z i y
      by_cases a : outsideLight M Z i <;> by_cases b : outsideLight M Z y <;>
        simp [tenSigned,keep,a,b] <;> omega
    omega
  have nil : degree (cut H X) i = 0 := count_empty fun _ e => o e.2.1
  unfold LowerDensity.score at local'
  rw [d,link_same s hi o,← outside_bill s hi o] at local'
  simp only [cost,weight,keep,if_pos hi,nil,Int.natCast_zero]
  omega

private theorem fee_line (s : PathExtension H M X) (hw : X w) (c : Int)
    (bound : ∀ t, H.adj w t → ∀ j, tenPrice (into H (H.adj w) t) j ≤ c) :
    c * ((degree (cut H X) w : Int) - degree H w) ≤ bill H M X w := by
  have sum : neighbours H (fun i => keep (X i) c) w =
      (degree (cut H X) w : Int) * c := by
    unfold neighbours degree
    rw [← total_keep]
    apply total_congr
    intro i
    change keep (H.adj w i) (keep (X i) c) = keep (H.adj w i ∧ X w ∧ X i) c
    by_cases h : H.adj w i <;> simp [keep,h,hw]
  have bd : neighbours H (fun i => keep (X i) c + (-c)) w ≤ bill H M X w := by
    apply neighbours_le
    intro t e
    by_cases xt : X t
    · simp [flow,keep,hw,xt]; omega
    have fee : tenFee M (fun _ => False) w t ≤ c := by
      unfold tenFee
      rw [joint_same (i := w) (j := t) s ⟨_,e⟩ ⟨_,H.symm e⟩ (.inr xt)]
      exact bound t e _
    have pos := (tenFee_bounds M (fun _ => False) w t).1
    by_cases a : outsideLight M (fun _ => False) w <;>
      by_cases b : outsideLight M (fun _ => False) t <;>
        simp [flow,keep,xt,tenSigned,a,b] <;> omega
  rw [neighbours_add,neighbours_const,sum,Int.mul_neg,← Int.sub_eq_add_neg,
    ← Int.sub_mul,Int.mul_comm] at bd
  exact bd

private theorem path_gain (p : PathCore Q H v x y z) (k : K4Free H)
    (q : K4Free Q) (s : PathExtension H M (pathSet x y z)) (hw : pathSet x y z w) :
    cost H M (pathSet x y z) w ≤ gain (degree H w) (degree (cut H (pathSet x y z)) w) := by
  let X := pathSet x y z
  have small (cap : degree H w = 4 ∨ (degree H w = 5 ∧ degree (cut H X) w = 1)) :
      cost H M X w ≤ 104 * (degree H w : Int) -
        79 * ((degree H w : Int) - degree (cut H X) w) := by
    have two := fun t e => p.spoke_cap q hw (t := t) e cap
    have links : linkPairs H w ≤ (degree H w : Int) * 2 := by
      rw [link_into,← neighbours_const]
      exact neighbours_le fun t e => Int.ofNat_le.mpr (two t e)
    have b := fee_line s hw 77 fun t e j => by
      have := two t e
      unfold tenPrice
      split <;> omega
    unfold cost X
    omega
  have hi : degree (cut H X) w ≤ 2 := by
    obtain ⟨a,b,c⟩ := p.cut_degrees
    unfold X
    rcases hw with rfl|rfl|rfl <;> omega
  unfold X at small hi
  unfold gain
  split
  · have := small (.inl (by omega))
    omega
  split
  · have := small (.inr ⟨by omega,by omega⟩)
    omega
  have b := fee_line s hw 276 fun _ _ j => (tenPrice_bounds _ j).2.1
  have m := link_mantel k w
  unfold cost
  omega

private theorem nonneg_cost (M : Host) (p : PathCore Q H v x y z) :
    0 ≤ Exterior41.total (cost H M (pathSet x y z)) := by
  have b := prescribed_rank p.fails p.minimal
  unfold cost
  rw [total_sub,total_sub,total_mul,total_mul,total_sub,sum_degree,sum_degree,cancel_bill,
    twice_edges,twice_edges]
  have tri : Exterior41.total (linkPairs H) = 6 * triangles H := triangle_count _
  omega


theorem extension_rank (p : PathCore Q H v x y z) (k : K4Free Q)
    (s : PathExtension H M (pathSet x y z)) (tests : PriceTests M)
    (cap : ∀ i, degree H i ≤ 13) :
    1524 * outsideExcess H (pathSet x y z) ≥
      760 * (count (outsideSet H (pathSet x y z)) : Int) -
        (gain (degree H x) 1 + gain (degree H y) 2 + gain (degree H z) 1) := by
  let X := pathSet x y z
  have low : 0 ≤ Exterior41.total (cost H M X) := nonneg_cost M p
  have upper : Exterior41.total (cost H M X) ≤ Exterior41.total (fun i =>
      1524 * keep (¬ X i) (weight H i) - 760 * keep (outsideSet H X i) 1 +
        keep (X i) (gain (degree H i) (degree (cut H X) i))) := by
    apply total_le
    intro i
    by_cases h : X i
    · simpa [keep,outsideSet,h] using path_gain p (k.mono p.subQ) k s h
    by_cases hi : support H i
    · simpa [keep,outsideSet,h,hi] using outside_estimate s tests hi h (cap i)
    have nil (j) : ¬ H.adj i j := fun e => hi ⟨_,e⟩
    have nil' (j) : degree (cut H (H.adj i)) j = 0 := count_empty fun _ e => nil j e.2.1
    have nil'' : degree (cut H X) i = 0 := count_empty fun j e => nil j e.1
    simp [cost,linkPairs,← sum_degree,nil',nil'',outsideSet,weight,bill,neighbours,keep,nil,h,hi,isolated hi]
  rw [total_add,total_sub,total_mul,total_mul,indicator] at upper
  unfold X at upper low
  obtain ⟨a,b,c⟩ := p.cut_degrees
  rw [p.total_path,a,b,c] at upper
  unfold outsideExcess
  simp only [show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl] at upper
  omega

end Erdos151.Order67.Master

