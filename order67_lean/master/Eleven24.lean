import order67_lean.master.RowsEleven

/-! The sum of the two link classes exceeds the price of a drop of 22.
The drop is even, so every eleven discarded positions cost at least 24. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank ElevenLP
open scoped Classical
variable {G Q : Host}

set_option maxHeartbeats 1600000 in
theorem eleven24 (f : Facts G) (w : Witness G Q) (cov : CatalogueCover Q)
    (T : Set67) (sup : ∀ i, T i → support Q i) (sz : count T = 11) :
    24 ≤ Exterior41.total (fun i => keep (T i) (2*(degree Q i:Int)-8)) - 2*edges (cut Q T) := by
  let L := lows Q T
  let H := highs Q T
  have sum : count L + count H = 11 := (ElevenLP.split Q T).trans sz
  have eight : MinEight Q :=
    fun _ h => WitnessCore.minimum_degree (f.free.mono (w.1.trans (marked_sub G))) w.2 h
  obtain ⟨p,r,u,valid⟩ := ready (L := L) (H := H) (cov.diamond eight) (fun _ h => h.2) sum
  have left := budget Q L H p
  have bill_sum :
      subtotal L (bill Q L H (light p)) + subtotal H (bill Q L H (heavy p)) ≤
      Exterior41.total (fun i => scale*(2*keep (T i) ((degree Q i:Int)-4) -
          (degree (cut Q T) i:Int))) := by
    unfold subtotal
    rw [← total_add]
    apply total_le
    intro i
    by_cases mem : T i
    · have line := charge valid.1 (permitted f w cov sup sz valid i mem)
      change ElevenLP.score p (count L) (count H) (degree Q i) (degC Q L i) (degC Q H i)
          (edges (cut Q (atN Q L i))) (edges (cut Q (atN Q H i))) (tr Q L H i) ≤ _ at line
      rw [show 2*keep (T i) ((degree Q i:Int)-4) - (degree (cut Q T) i:Int) =
        2*(degree Q i:Int)-8-degC Q L i-degC Q H i by
          have z : degC Q L i + degC Q H i = degree (cut Q T) i := split_degree Q T i mem
          rw [keep,if_pos mem]
          omega]
      by_cases d : degree Q i = 8
      · have li : L i := ⟨mem,d⟩
        have hi : ¬ H i := fun h => h.2 d
        rw [keep,if_pos li,keep,if_neg hi,Int.add_zero]
        rw [ElevenLP.score,if_pos (show (degree Q i:Int)=8 by omega)] at line
        exact line
      have li : ¬ L i := fun h => d h.2
      have hi : H i := ⟨mem,d⟩
      rw [keep,if_neg li,keep,if_pos hi,Int.zero_add]
      rw [ElevenLP.score,if_neg (show ¬ (degree Q i:Int)=8 by omega)] at line
      exact line
    have z : degree (cut Q T) i = 0 := count_empty fun _ h => mem h.2.1
    have li : ¬ L i := fun h => mem h.1
    have hi : ¬ H i := fun h => mem h.1
    simp [keep,mem,z,li,hi]
  rw [total_mul,total_sub,total_mul,sum_degree,twice_edges] at bill_sum
  have pos := valid.1.pos
  have cost := Int.mul_le_mul_of_nonneg_left valid.2.1 (Int.natCast_nonneg p.cap)
  have line (i : V) : keep (T i) (2*(degree Q i:Int)-8) =
      2*keep (T i) ((degree Q i:Int)-4) := by
    by_cases h : T i <;> simp [h,keep]
    omega
  rw [total_congr line,total_mul]
  unfold scale at pos bill_sum
  omega

end Erdos151.Order67.Master
