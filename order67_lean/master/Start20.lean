import order67_lean.master.Starts20
import order67_lean.master.Drops20

/-! Soundness of the finite elimination test. An arbitrary surviving
set avoids every mask reached by the forward computation. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank
open scoped Classical
open private fast fast_eq from order67_lean.pathrank.SeedSlack
variable {Q : Host} {x : V} {g : Group} {m : Nat}

private theorem row_bound (d : degree Q x = 9) (a : Chart Q x g m)
    (j : Fin g.rows.length) (P : Set67) (z : Nat)
    (inc : ∀ l : Fin g.rows.length, z.testBit l.val = true → P (a.f l)) :
    fast 9 (g.rows.get j &&& z) ≤ into Q (fun y => Q.adj x y ∧ P y) (a.f j) := by
  let S := fun y => Q.adj x y ∧ Q.adj (a.f j) y ∧
    ∃ l : Fin g.rows.length, a.f l = y ∧ z.testBit l.val = true
  have eq : fast 9 (g.rows.get j &&& z) = count S := by
    rw [fast_eq,← d,← a.size]
    unfold bits
    rw [List.countP_eq_length_filter, ← List.length_map (f := a.f)]
    apply List.Perm.length_eq
    apply a.perm _ _ (fun _ h => h.1)
    intro l
    simp only [Nat.testBit_and,Bool.and_eq_true,a.row,S,a.adj,true_and]
    constructor
    · exact fun h => ⟨h.1,l,rfl,h.2⟩
    rintro ⟨e,i,s,t⟩
    exact ⟨e,a.inj s ▸ t⟩
  rw [eq]
  apply count_mono
  rintro y ⟨xy,jy,l,rfl,h⟩
  exact ⟨⟨xy,inc l h⟩,jy⟩

private def avoids (a : Chart Q x g m) (S : Set67) (z : Nat) : Prop :=
  ∀ j : Fin g.rows.length, z.testBit j.val = true → ¬ S (a.f j)

private theorem add_safe {a : Chart Q x g m} {S : Set67} {z : Nat}
    (ok : avoids a S z) (i : Fin g.rows.length) (no : ¬ S (a.f i)) :
    avoids a S (z ||| (2 ^ i.val)) := by
  intro j h
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h
  rcases h with h|h
  · exact ok j h
  have e : j = i := Fin.ext (by omega)
  exact e.symm ▸ no

private theorem full (d : degree Q x = 9) (a : Chart Q x g m)
    (j : Fin g.rows.length) : Nat.testBit 511 j.val = true := by
  have lt : j.val < 9 := Nat.lt_of_lt_of_eq j.isLt (a.size.trans d)
  exact (Nat.testBit_two_pow_sub_one 9 j.val).trans (decide_eq_true lt)

private theorem eliminate (d : degree Q x = 9)
    (a : Chart Q x g m) (top : ∀ i, degree Q (a.f i) ≤ 10) (S : Set67)
    (sub : ∀ y, S y → Q.adj x y)
    (big : ∀ y, S y → 9 + into Q (fun z => Q.adj x z ∧ ¬ S z) y ≤ degree Q y)
    (z n : Nat) (ok : avoids a S z) (run : close g z n = true) :
    ∀ y, ¬ S y := by
  have done (endOk : avoids a S 511) : ∀ y, ¬ S y := by
    intro y sy
    obtain ⟨i,rfl⟩ := a.onto y (sub y sy)
    exact endOk i (full d a i) sy
  have safe (b) (l : List (Fin g.rows.length)) (hb : avoids a S b) :
      avoids a S (l.foldl (step g) b) := by
    induction l generalizing b with
    | nil => exact hb
    | cons i l ih =>
      rw [List.foldl_cons]
      apply ih
      unfold step
      split
      · exact hb
      split
      · rename_i two
        apply add_safe hb
        intro si
        have := row_bound d a i (fun y => ¬ S y) b hb
        have := big _ si
        have := top i
        omega
      exact hb
  induction n generalizing z with
  | zero =>
    simp only [close,beq_iff_eq] at run
    exact done (run ▸ ok)
  | succ n ih =>
    rw [close] at run
    split at run
    · rename_i e
      exact done (beq_iff_eq.mp e ▸ ok)
    dsimp only at run
    split at run
    · contradiction
    exact ih _ (safe z _ ok) run

theorem failed_local {i : Fin g.rows.length} (k : K4Free Q) (mQ : Minimal Q)
    (d : degree Q x = 9) (a : Chart Q x g m) (top : ∀ i, degree Q (a.f i) ≤ 10)
    (h : start g m i = true) :
    ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x (a.f i)) := by
  simp only [start,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨touch,run⟩ := h
  have light (j : Fin g.rows.length) (hj : (511 ^^^ m).testBit j.val = true) :
      degree Q (a.f j) = 8 := by
    have lo := WitnessCore.minimum_degree k mQ (show support Q (a.f j) from ⟨_,Q.symm (a.adj j)⟩)
    have no : ¬ 9 ≤ degree Q (a.f j) := by
      intro hi
      simp [Nat.testBit_xor,full d a j,(a.heavy j).mpr hi] at hj
    omega
  apply drops k mQ (by omega) (a.adj i)
  · have b := row_bound d a i (fun y => degree Q y = 8) _ light
    apply Classical.byContradiction
    intro no
    have zero : into Q (fun y => Q.adj x y ∧ degree Q y = 8) (a.f i) = 0 :=
      count_empty fun y e => no ⟨y,e.1.1,e.2,e.1.2⟩
    omega
  intro S sub big
  refine eliminate d a top S (fun y sy => (sub y sy).1) big _ 7 ?_ run
  apply add_safe
  · intro j hj sj
    have := light j hj
    have := (sub _ sj).2.2
    omega
  exact fun si => (sub _ si).2.1 rfl

theorem failed_start {i : Fin g.rows.length} (k : K4Free Q) (mQ : Minimal Q)
    (top : ∀ i, degree Q i ≤ 10) (d : degree Q x = 9) (a : Chart Q x g m)
    (h : start g m i = true) :
    ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x (a.f i)) := by
  exact failed_local k mQ d a (fun j => top (a.f j)) h

end Erdos151.Order67.Master.SmallStar
