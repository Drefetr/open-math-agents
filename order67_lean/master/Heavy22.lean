import order67_lean.master.Ten20

/-! Excess twenty-two prices at large roots. The equality case
with a single heavy neighbour would have an odd ordered link size,
so the two opposite slopes save the remaining six units. -/
namespace Erdos151.Order67.Master.Price22
open Reduction Exterior41 PathRank
open scoped Classical
open Price20 (heavy)
open private Price20.upper from order67_lean.master.Ten20
variable {Q : Host} {v : V}

def fee : Nat → Nat → Int
  | 2,2 => 39
  | 3,0 => 54
  | 3,1 => 60
  | 3,2 => 63
  | 3,3 => 40
  | 4,4 => 39
  | _,_ => 0

private noncomputable def lightFee (Q : Host) (v i : V) :=
  keep (degree Q i = 8)
    (fee (joint Q v i (fun _ => True)) (joint Q v i (fun z => degree Q z ≠ 8)))

private theorem line (k : K4Free Q) (m : Minimal Q) (s b r : Int) (nr : 0 ≤ r)
    (atLight : ∀ p j : Nat, p ≤ 4 → fee p j + s * p ≤ b + r * j) :
    s * linkPairs Q v + neighbours Q (lightFee Q v) v + b * count (heavy Q v) ≤
    b * degree Q v + s * mass Q (heavy Q v) (Q.adj v) +
      r * mass Q (heavy Q v) (Q.adj v) := by
  let S := Q.adj v
  let R := heavy Q v
  conv_rhs =>
    arg 2
    rw [mass_symm Q (heavy Q v) (Q.adj v)]
  rw [link_into]
  change s * mass Q S S + total (fun i => keep (S i) (lightFee Q v i)) + b * (count R : Int) ≤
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

theorem large (k : K4Free Q) (m : Minimal Q) (d : 10 ≤ degree Q v) :
    neighbours Q (fun i => keep (degree Q i = 8)
      (fee (joint Q v i (fun _ => True)) (joint Q v i (fun z => degree Q z ≠ 8)))) v +
      (if 11 ≤ degree Q v then 85 else 24) * (count (heavy Q v) : Int) ≤
    420 * ((degree Q v : Int) - 8) - 300 := by
  change neighbours Q (lightFee Q v) v + _ ≤ _
  have slope := line (v := v) k m
  have flat := slope 0 63 0 (by decide) (by intro p j _; unfold fee; split <;> omega)
  split
  · have size : count (heavy Q v) ≤ degree Q v := count_mono fun _ t => t.1
    omega
  have hi : mass Q (heavy Q v) (Q.adj v) ≤ 6 * count (heavy Q v) :=
    Price20.upper fun _ e => by
      have t : into Q (Q.adj v) _ + 4 ≤ degree Q v :=
        (R13.root_strong k m (show support Q v from ⟨_,e.1⟩)).codegree k e.1
      omega
  have many := slope 0 57 3 (by decide) (by intro p j _; unfold fee; split <;> omega)
  have low := slope (-6) 36 6 (by decide) (by intro p j hp; unfold fee; split <;> omega)
  have high := slope 6 72 6 (by decide) (by intro p j hp; unfold fee; split <;> omega)
  have even : linkPairs Q v = 2 * edges (cut Q (Q.adj v)) := twice_edges _
  by_cases few : count (heavy Q v) ≤ 1 <;> omega

end Erdos151.Order67.Master.Price22
