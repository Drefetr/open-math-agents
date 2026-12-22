import order67_lean.master.Fee30

/-! Large-root charges at order thirty. At degree ten with only
one heavy neighbour, the two extreme slopes would force the odd
ordered link size 33. Parity supplies the strict saving. -/
namespace Erdos151.Order67.Master.Price30
open Reduction Exterior41 PathRank
open scoped Classical
open Price20 (heavy)
open private Price20.upper from order67_lean.master.Ten20
variable {Q : Host} {v : V}

private noncomputable def lightFee (big : Bool) (Q : Host) (v i : V) :=
  keep (degree Q i = 8)
    (fee big (joint Q v i (fun _ => True)) (joint Q v i (fun z => degree Q z ≠ 8)))

private theorem line (k : K4Free Q) (m : Minimal Q) (big : Bool) (s b r : Int) (nr : 0 ≤ r)
    (atLight : ∀ p j : Nat, p ≤ 4 → fee big p j + s * p ≤ b + r * j) :
    s * linkPairs Q v + neighbours Q (lightFee big Q v) v + b * count (heavy Q v) ≤
    b * degree Q v + s * mass Q (heavy Q v) (Q.adj v) +
      r * mass Q (heavy Q v) (Q.adj v) := by
  let S := Q.adj v
  let R := heavy Q v
  conv_rhs =>
    arg 2
    rw [mass_symm Q (heavy Q v) (Q.adj v)]
  rw [link_into]
  change s * mass Q S S + total (fun i => keep (S i) (lightFee big Q v i)) + b * (count R : Int) ≤
    b * (count S : Int) + s * mass Q R S + r * mass Q S R
  unfold mass
  rw [← indicator,← indicator,← total_mul,← total_mul,← total_mul,← total_mul,
    ← total_mul,← total_add,← total_add,← total_add,← total_add]
  apply total_le
  intro i
  by_cases vi : Q.adj v i
  · have yes : S i := vi
    by_cases di : degree Q i = 8
    · have no : ¬ R i := fun t => t.2 di
      have p : joint Q v i (fun _ => True) = into Q S i := by simp [joint,into,S]
      have j : joint Q v i (fun z => degree Q z ≠ 8) = into Q R i := by
        apply congrArg count
        funext z
        exact propext ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
      have hi : into Q (Q.adj i) v + 4 ≤ degree Q i :=
        (R13.root_strong k m (show support Q i from ⟨_,Q.symm vi⟩)).codegree k (Q.symm vi)
      have eq : into Q (Q.adj i) v = into Q S i := by
        apply congrArg count
        funext z
        exact propext And.comm
      have := atLight (into Q S i) (into Q R i) (by omega)
      simp [lightFee,keep,yes,no,di,p,j]
      omega
    have onR : R i := ⟨vi,di⟩
    have := Int.mul_nonneg nr (Int.natCast_nonneg (into Q R i))
    simp [lightFee,keep,yes,onR,di]
    omega
  have no : ¬ S i := vi
  have noR : ¬ R i := fun a => vi a.1
  simp [keep,no,noR]

theorem large (k : K4Free Q) (m : Minimal Q) (d : 10 ≤ degree Q v) (big : Bool) :
    neighbours Q (fun i => keep (degree Q i = 8)
      (fee big (joint Q v i (fun _ => True)) (joint Q v i (fun z => degree Q z ≠ 8)))) v +
      (if big then (if 11 ≤ degree Q v then 17 else 0) else 2) * (count (heavy Q v) : Int) ≤
    (if big then 100 else 117) * ((degree Q v : Int)-8) - (if big then 72 else 86) -
      (if big && decide (11 ≤ degree Q v) then 41 else 0) := by
  change neighbours Q (lightFee big Q v) v + _ ≤ _
  have slope := line (v := v) k m big
  have size : count (heavy Q v) ≤ degree Q v := count_mono fun _ t => t.1
  have hi (ten : degree Q v = 10) : mass Q (heavy Q v) (Q.adj v) ≤ 6 * count (heavy Q v) :=
    Price20.upper fun _ e => by
      have t : into Q (Q.adj v) _ + 4 ≤ degree Q v :=
        (R13.root_strong k m (show support Q v from ⟨_,e.1⟩)).codegree k e.1
      omega
  have even : linkPairs Q v = 2 * edges (cut Q (Q.adj v)) := twice_edges _
  cases big with
  | false =>
    simp only [Bool.false_and,Bool.false_eq_true,if_false,Int.sub_zero]
    have flat := slope 0 18 0 (by decide) (by intro p j _; unfold fee; split <;> simp)
    by_cases ten : degree Q v = 10
    · have := hi ten
      have low := slope (-4) 2 4 (by decide)
        (by intro p j hp; unfold fee; split <;> simp; omega)
      have high := slope 4 26 4 (by decide)
        (by intro p j hp; unfold fee; split <;> simp; omega)
      omega
    omega
  | true =>
    simp only [Bool.true_and,if_true,decide_eq_true_eq]
    have flat := slope 0 16 0 (by decide) (by intro p j _; unfold fee; split <;> simp)
    by_cases ten : degree Q v = 10
    · have := hi ten
      have low := slope (-4) 0 4 (by decide)
        (by intro p j hp; unfold fee; split <;> simp; omega)
      have high := slope 4 24 4 (by decide)
        (by intro p j hp; unfold fee; split <;> simp; omega)
      split_ifs <;> omega
    split_ifs <;> omega

end Erdos151.Order67.Master.Price30
