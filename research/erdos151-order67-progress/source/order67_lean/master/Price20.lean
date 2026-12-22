import order67_lean.master.Price20Rows
import order67_lean.master.Lower

/-! Transport the excess-twenty prices along a chart. For larger links
we sum four affine bounds on each light position, counting the mixed
pairs again from their heavy endpoints. -/
namespace Erdos151.Order67.Master.Price20
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
open private PathRank.transport from order67_lean.pathrank.SeedSlack
variable {Q : Host} {v : V}

noncomputable def tax (Q : Host) (v w : V) : Int :=
  signed (degree Q v == 8) (!(degree Q w == 8))
    (joint Q v w (fun _ => True)) (joint Q v w (fun z => degree Q z ≠ 8))

noncomputable def net (Q : Host) (v : V) := neighbours Q (tax Q v) v

private theorem tax_swap (Q : Host) (v w : V) : tax Q v w + tax Q w v = 0 := by
  unfold tax
  rw [joint_swap Q v w, joint_swap Q v w]
  cases degree Q v == 8 <;> cases degree Q w == 8 <;> simp [signed]

theorem cancel (Q : Host) : total (net Q) = 0 := by
  let f := fun v w => keep (Q.adj v w) (tax Q v w)
  have eq : total (fun v => total (f v)) + total (fun w => total (fun v => f v w)) = 0 := by
    rw [← total_add, ← total_zero]
    apply total_congr
    intro v
    rw [← total_add, ← total_zero]
    apply total_congr
    intro w
    by_cases e : Q.adj v w
    · simpa [f,keep,e,Q.symm e] using tax_swap Q v w
    · have ne : ¬ Q.adj w v := fun a => e (Q.symm a)
      simp [f,keep,e,ne]
  rw [← transpose f] at eq
  change total (fun v => total (f v)) = 0
  omega

private theorem transfer {g : Group} {m : Nat} (a : Chart Q v g m) (lo : MinEight Q) :
    charge g m = net Q v := by
  unfold net charge
  rw [← PathRank.transport a]
  have eq : part g m = tax Q v ∘ a.f := by
    funext i
    have d := lo (a.f i) ⟨v,Q.symm (a.adj i)⟩
    have b : m.testBit i.val = (!(degree Q (a.f i) == 8)) := by
      apply Bool.eq_iff_iff.mpr
      rw [a.heavy]
      simp
      omega
    simp only [part,tax,Function.comp_def]
    rw [a.codegree, a.commonHeavy lo, b]
    simp only [a.size]
  rw [eq]

theorem small (lo : MinEight Q) (cov : CatalogueCover Q) (paths : LightCovered Q)
    (s : support Q v) (d : degree Q v ≤ 9) :
    1380 + 9 * linkPairs Q v ≤
      2167 * ((degree Q v : Int) - 8) + 27 * degree Q v + net Q v := by
  obtain ⟨g,hg,m,hm,a,forces⟩ := cov v s d
  have ok := List.all_eq_true.mp checked g hg
  unfold check at ok
  have t := List.all_eq_true.mp ok m hm
  simp only [a.accepted d lo forces paths,Bool.not_true,Bool.false_or,decide_eq_true_eq] at t
  rw [transfer a lo,a.ordered_transfer,a.size] at t
  exact t

def heavy (Q : Host) (v : V) : Set67 := fun y => Q.adj v y ∧ degree Q y ≠ 8

private theorem at_light (k : K4Free Q) (m : Minimal Q) (d : 10 ≤ degree Q v)
    {i : V} (vi : Q.adj v i) (di : degree Q i = 8) (s b r : Int)
    (line : ∀ p j : Nat, j ≤ p → p ≤ 4 → price p j + s * p ≤ b + r * j) :
    s * (into Q (Q.adj v) i : Int) - tax Q v i ≤ b + r * into Q (heavy Q v) i := by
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
  simp [tax,signed,dark,di,p,j]
  omega

/-- Summing the light-vertex inequality and cancelling the mixed
ordered pairs leaves only the heavy degrees and heavy-heavy pairs. -/
theorem slope (k : K4Free Q) (m : Minimal Q) (d : 10 ≤ degree Q v) (s b r : Int)
    (line : ∀ p j : Nat, j ≤ p → p ≤ 4 → price p j + s * p ≤ b + r * j) :
    s * linkPairs Q v - net Q v + b * count (heavy Q v) +
      r * mass Q (heavy Q v) (heavy Q v) ≤
    b * degree Q v + s * mass Q (heavy Q v) (Q.adj v) +
      r * mass Q (heavy Q v) (Q.adj v) := by
  let S := Q.adj v
  let R := heavy Q v
  conv_rhs =>
    arg 2
    rw [mass_symm Q (heavy Q v) (Q.adj v)]
  rw [link_into]
  change s * mass Q S S - total (fun i => keep (S i) (tax Q v i)) + b * (count R : Int) +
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
      exact at_light k m d e l s b r line
    have dark : degree Q v ≠ 8 := by omega
    have zero : tax Q v i = 0 := by simp [tax,signed,dark,l]
    simp [keep,yes,iffR,l,zero]
    omega
  have no : ¬ S i := e
  have noR : ¬ R i := fun a => e a.1
  simp [keep,no,noR]

end Erdos151.Order67.Master.Price20
