import order67_lean.master.FlexLocal

/-! Endpoint tests for the marked link surplus, both at a vertex
and at the two ends of an unordered bare edge. -/
namespace Erdos151.Order67.Master.Spend34.Sloped.Flex
open Reduction Exterior41 LowerPrices Lower33 PurePrices
open scoped Classical
open private keep_ADD keep_MUL from order67_lean.master.PurePrices
open private keep_sub from order67_lean.master.SlopeCheck34
variable {G : Host} {e w u g m : Int} {q z : Nat} {P : Prices}

theorem bounds (part : Initial34.Partition G) (p : Exterior G)
    (localK : ∀ x, active G x → let j : Int := degree (marked G) x
      let L := linkEdges (marked G) x
      max j 10 ≤ L ∧ L ≤ (j-1)*(j-1)/4 + 1)
    (x : V) {r : Row} (a : At G x r) : lo r ≤ k G x ∧ k G x ≤ hi r := by
  have j : (degree G x:Int) - Reduction.bareDegree G x = degree (marked G) x := by
    have := degree_split G x
    omega
  simp only [lo,hi,k,a.deg,a.bare,j]
  by_cases highx : 6 ≤ Reduction.bareDegree G x
  · have off := (part x).mpr highx
    have d := p.pure _ off
    have empty (y : V) : ¬ (marked G).adj x y := by
      intro edge
      rw [← p.exactMarks] at edge
      exact off edge.2.1
    have zer : linkEdges (marked G) x = 0 := by
      rw [linkEdges,edge_total]
      suffices cond : ∀ y t, ¬ ((cut (marked G) ((marked G).adj x)).adj y t ∧ y < t) by
        simp [keep,cond]
      exact fun y _ adj => empty y adj.1.2.1
    rw [if_pos highx,if_pos highx,zer]
    omega
  have b := localK x (Classical.byContradiction fun n => highx ((part x).mp n))
  rw [if_neg highx,if_neg highx]
  dsimp only at b
  omega

private theorem affine {s : Row} {i : Int} (b : lo s ≤ i ∧ i ≤ hi s) (a : Int) :
    a*i ≤ endpoint s a := by
  unfold endpoint
  by_cases pos : 0 ≤ a
  · have := Int.mul_le_mul_of_nonneg_left b.2 pos
    omega
  have := Int.mul_le_mul_of_nonneg_left b.1 (show 0 ≤ -a by omega)
  rw [Int.neg_mul,Int.neg_mul] at this
  omega

def bill (s t : Line) (i j : Int) : Int :=
  2*cost s.cell t.cell - (if 6 ≤ t.cell.base.b then 2*(s.tilt*i) else 0) - boost s*j

theorem pair {s t : Line} {i j : Int}
    (b : lo s.cell.base ≤ i ∧ i ≤ hi s.cell.base)
    (c : lo t.cell.base ≤ j ∧ j ≤ hi t.cell.base)
    (ok : side s t + side t s ≤ 0) :
    bill s t i j + bill t s j i ≤ 0 := by
  have left := affine b (-(if 6 ≤ t.cell.base.b then 2*s.tilt else 0) - boost t)
  have right := affine c (-(if 6 ≤ s.cell.base.b then 2*t.tilt else 0) - boost s)
  unfold side at ok
  unfold bill
  by_cases hs : 6 ≤ s.cell.base.b <;> by_cases ht : 6 ≤ t.cell.base.b <;>
    simp only [hs,ht,if_true,if_false,Int.sub_mul,Int.neg_mul,Int.zero_mul,Int.mul_assoc] at left right ok ⊢ <;>
    omega

private theorem mass (s : V → Line) (a : ∀ x, At G x (s x).cell.base) (x : V) :
    Exterior41.total (fun y => keep (Reduction.Bare G x y) (bill (s x) (s y) (k G x) (k G y))) =
    2*Exterior41.total (fun y => keep (Reduction.Bare G x y) (cost (s x).cell (s y).cell)) -
    2*(((s x).cell.base.t:Int)*(s x).tilt*k G x) -
    boost (s x)*neighbours (Selection.bareNet G) (k G) x := by
  have bs (y) := (a y).bare
  simp only [bill,bs,(a x).high,keep_sub,keep_MUL,total_sub,total_mul,bare_total,
    Int.mul_zero,Int.add_zero,neighbours,Selection.bareNet]
  rw [Int.mul_assoc (highBare G x:Int),← Int.mul_assoc (highBare G x:Int) 2,
    Int.mul_comm (highBare G x:Int) 2,Int.mul_assoc]

end Erdos151.Order67.Master.Spend34.Sloped.Flex
