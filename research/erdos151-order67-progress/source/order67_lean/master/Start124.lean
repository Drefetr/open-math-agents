import order67_lean.master.Test124
import order67_lean.master.Drops22

/-! Propagate forced losses through links with arbitrary upper bounds
on the neighbour degrees. -/
namespace Erdos151.Order67.Master.Price124
open Reduction Exterior41 PathRank
open scoped Classical
open private fast fast_eq from order67_lean.pathrank.SeedSlack
variable {Q : Host} {x : V} {g : Group} {m : Nat}

private theorem row_bound (a : Chart Q x g m)
    (j : Fin g.rows.length) (P : Set67) (z : Nat)
    (inc : ∀ l : Fin g.rows.length, z.testBit l.val = true → P (a.f l)) :
    fast g.rows.length (g.rows.get j &&& z) ≤ into Q (fun y => Q.adj x y ∧ P y) (a.f j) := by
  let S := fun y => Q.adj x y ∧ Q.adj (a.f j) y ∧
    ∃ l : Fin g.rows.length, a.f l = y ∧ z.testBit l.val = true
  have eq : fast g.rows.length (g.rows.get j &&& z) = count S := by
    rw [fast_eq]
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

theorem all_bits (g : Group) (j : Fin g.rows.length) : (full g).testBit j.val = true :=
  (Nat.testBit_two_pow_sub_one g.rows.length j.val).trans (decide_eq_true j.isLt)

theorem one_bit {g : Group} {p : Nat} (h : 1 ≤ fast g.rows.length p) :
    ∃ i : Fin g.rows.length, p.testBit i.val = true := by
  apply Classical.byContradiction
  intro no
  have none (i : Fin g.rows.length) : p.testBit i.val = false :=
    Bool.eq_false_iff.mpr fun t => no ⟨i,t⟩
  simp [fast_eq,bits,none] at h

private theorem eliminate {u : Vec g}
    (a : Chart Q x g m) (top : ∀ i, degree Q (a.f i) ≤ 8+u i) (S : Set67)
    (sub : ∀ y, S y → Q.adj x y)
    (big : ∀ y, S y → 9 + into Q (fun z => Q.adj x z ∧ ¬ S z) y ≤ degree Q y)
    (z n : Nat) (ok : avoids a S z) (run : close g u z n = true) :
    ∀ y, ¬ S y := by
  have done (endOk : avoids a S (full g)) : ∀ y, ¬ S y := by
    intro y sy
    obtain ⟨i,rfl⟩ := a.onto y (sub y sy)
    exact endOk i (all_bits g i) sy
  have safe (b) (l : List (Fin g.rows.length)) (hb : avoids a S b) :
      avoids a S (l.foldl (step g u) b) := by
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
        have := row_bound a i (fun y => ¬ S y) b hb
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

theorem closed {i : Fin g.rows.length} {u : Vec g}
    (k : K4Free Q) (mi : Minimal Q) (d : degree Q x ≤ 9) (a : Chart Q x g m)
    (top : ∀ j, degree Q (a.f j) ≤ 8+u j) (ok : start g m u i = true) :
    ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x (a.f i)) := by
  simp only [start,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨test,run⟩ := ok
  have light (j : Fin g.rows.length) (hj : (full g ^^^ m).testBit j.val = true) :
      degree Q (a.f j) = 8 := by
    have lo := WitnessCore.minimum_degree k mi (show support Q (a.f j) from ⟨_,Q.symm (a.adj j)⟩)
    have no : ¬ 9 ≤ degree Q (a.f j) := by
      intro hi
      simp [Nat.testBit_xor,all_bits g j,(a.heavy j).mpr hi] at hj
    omega
  have empty : ∀ S : Set67, (∀ y, S y → Q.adj x y ∧ y ≠ a.f i ∧ 9 ≤ degree Q y) →
      (∀ y, S y → 9 + into Q (fun z => Q.adj x z ∧ ¬ S z) y ≤ degree Q y) →
      ∀ y, ¬ S y := by
    intro S sub big
    refine eliminate a top S (fun y sy => (sub y sy).1) big _ 9 ?_ run
    apply add_safe
    · intro j hj sj
      have := light j hj
      have := (sub _ sj).2.2
      omega
    exact fun si => (sub _ si).2.1 rfl
  rcases test with eight|touch
  · apply NineStart.forced k mi (a.adj i) _ empty
    intro H sub p sx
    have low := p.eight (v := x) ⟨sx,fun h => h.2.1 rfl⟩
    have lt : degree H x < degree Q x :=
      count_lt (fun _ h => (sub h).1) (a.adj i) (fun h => (sub h).2.2 rfl)
    have := a.size
    omega
  apply SmallStar.drops k mi d (a.adj i) _ empty
  obtain ⟨j,h⟩ := one_bit (g := g) touch
  rw [Nat.testBit_and,Bool.and_eq_true] at h
  exact ⟨a.f j,a.adj j,(a.row i j).mp h.1,light j h.2⟩

end Erdos151.Order67.Master.Price124
