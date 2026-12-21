import order67_lean.master.SmallPrice20Chart

/-! A degree ten pays at most 128. With two or more heavy neighbours
there are at most eight light charges. Otherwise use the two slopes
through the price at codegree three and parity of the link sum. -/
namespace Erdos151.Order67.Master.PriceSmall
open Reduction Exterior41 PathRank
open scoped Classical
open Price20 (heavy)
open private Price20.upper from order67_lean.master.Ten20
variable {Q : Host} {v : V}

private theorem at_light28 (k : K4Free Q) (m : Minimal Q) (d : 10 ≤ degree Q v)
    {i : V} (vi : Q.adj v i) (di : degree Q i = 8) (s b r : Int)
    (line : ∀ p j : Nat, j ≤ p → p ≤ 4 → price p j + s * p ≤ b + r * j) :
    s * (into Q (Q.adj v) i : Int) - share Q v i ≤ b + r * into Q (heavy Q v) i := by
  have dark : degree Q v ≠ 8 := by omega
  have p : joint Q v i (fun _ => True) = into Q (Q.adj v) i := by
    simp [joint,into]
  have j : joint Q v i (fun z => degree Q z ≠ 8) = into Q (heavy Q v) i := by
    apply congrArg count
    funext z
    exact propext ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
  have pj : into Q (heavy Q v) i ≤ into Q (Q.adj v) i := count_mono fun _ t => ⟨t.1.1,t.2⟩
  have hi : into Q (Q.adj i) v + 4 ≤ degree Q i :=
    (R13.root_strong k m (show support Q i from ⟨_,Q.symm vi⟩)).codegree k (Q.symm vi)
  have eq : into Q (Q.adj i) v = into Q (Q.adj v) i := by
    apply congrArg count
    funext z
    exact propext And.comm
  have := line _ _ pj (by omega)
  simp [share,oriented,dark,di,p,j]
  omega

/-- Summing the light-vertex inequality and cancelling the mixed
ordered pairs leaves only the heavy degrees and heavy-heavy pairs. -/
private theorem line28 (k : K4Free Q) (m : Minimal Q) (d : 10 ≤ degree Q v) (s b r : Int)
    (line : ∀ p j : Nat, j ≤ p → p ≤ 4 → price p j + s * p ≤ b + r * j) :
    s * linkPairs Q v - adjustment Q v + b * count (heavy Q v) +
      r * mass Q (heavy Q v) (heavy Q v) ≤
    b * degree Q v + s * mass Q (heavy Q v) (Q.adj v) +
      r * mass Q (heavy Q v) (Q.adj v) := by
  let S := Q.adj v
  let R := heavy Q v
  conv_rhs =>
    arg 2
    rw [mass_symm Q (heavy Q v) (Q.adj v)]
  rw [link_into]
  change s * mass Q S S - total (fun i => keep (S i) (share Q v i)) + b * (count R : Int) +
      r * mass Q R R ≤ b * (count S : Int) + s * mass Q R S + r * mass Q S R
  unfold mass
  rw [← indicator,← indicator,← total_mul,← total_mul,← total_mul,← total_mul,
    ← total_mul,← total_mul,← total_sub,← total_add,← total_add,← total_add,← total_add]
  apply total_le
  intro i
  by_cases e : Q.adj v i
  · have yes : S i := e
    have iffR : R i ↔ degree Q i ≠ 8 := ⟨fun a => a.2,fun a => ⟨e,a⟩⟩
    by_cases l : degree Q i = 8
    · have no : ¬ R i := fun a => a.2 l
      simp only [keep,if_pos yes,if_neg no,Int.mul_one,Int.mul_zero,Int.add_zero]
      exact at_light28 k m d e l s b r line
    have dark : degree Q v ≠ 8 := by omega
    have zero : share Q v i = 0 := by simp [share,oriented,dark,l]
    simp [keep,yes,iffR,l,zero]
    omega
  have no : ¬ S i := e
  have noR : ¬ R i := fun a => e a.1
  simp [keep,no,noR]

theorem ten28tight (k : K4Free Q) (m : Minimal Q) (d : degree Q v = 10) :
    -128 ≤ adjustment Q v := by
  have hi : mass Q (heavy Q v) (Q.adj v) ≤ 6 * count (heavy Q v) :=
    Price20.upper fun _ e => by
      have t : into Q (Q.adj v) _ + 4 ≤ degree Q v :=
        (R13.root_strong k m (show support Q v from ⟨_,e.1⟩)).codegree k e.1
      omega
  have at10 := line28 k m (v := v) (by omega)
  have flat := at10 0 16 0 (by intro p j _ _; unfold price; split <;> omega)
  have low := at10 (-4) 0 4 (by intro p j _ _; unfold price; split <;> omega)
  have high := at10 4 24 4 (by intro p j _ _; unfold price; split <;> omega)
  have nonneg : 0 ≤ mass Q (heavy Q v) (heavy Q v) := by
    rw [mass_eq]
    exact Int.mul_nonneg (by decide) (Int.natCast_nonneg _)
  have pairs : linkPairs Q v = 2 * edges (cut Q (Q.adj v)) := twice_edges _
  by_cases small : count (heavy Q v) ≤ 1 <;> omega

end Erdos151.Order67.Master.PriceSmall
