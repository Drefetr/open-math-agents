import order67_lean.master.Drops22

/-! Eliminate the remaining link with distinct loss thresholds at
nine and ten. Interpret every accepted start in the residual graph. -/
namespace Erdos151.Order67.Master.NineStart
open Reduction Exterior41 PathRank
open scoped Classical
open private fast from order67_lean.pathrank.SeedSlack
open private full row_bound avoids add_safe from order67_lean.master.Start20
variable {Q : Host} {x : V} {g : Group} {m t : Nat}

private theorem eliminate (d : degree Q x = 9)
    (a : Chart Q x g m) (top : ∀ i, degree Q (a.f i) ≤ 9 + (t.testBit i.val).toNat) (S : Set67)
    (sub : ∀ y, S y → Q.adj x y)
    (big : ∀ y, S y → 9 + into Q (fun z => Q.adj x z ∧ ¬ S z) y ≤ degree Q y)
    (z n : Nat) (ok : avoids a S z) (run : close g t z n = true) :
    ∀ y, ¬ S y := by
  have done (endOk : avoids a S 511) : ∀ y, ¬ S y := by
    intro y sy
    obtain ⟨i,rfl⟩ := a.onto y (sub y sy)
    exact endOk i (full d a i) sy
  have safe (b) (l : List (Fin g.rows.length)) (hb : avoids a S b) :
      avoids a S (l.foldl (step g t) b) := by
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

theorem failed_start {i : Fin g.rows.length} (k : K4Free Q) (mQ : Minimal Q)
    (d : degree Q x = 9) (a : Chart Q x g m) (top : ∀ i, degree Q (a.f i) ≤ 9 + (t.testBit i.val).toNat)
    (h : start g m t i = true) :
    ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x (a.f i)) := by
  simp only [start,Bool.and_eq_true] at h
  obtain ⟨test,run⟩ := h
  have light (j : Fin g.rows.length) (hj : (511 ^^^ m).testBit j.val = true) :
      degree Q (a.f j) = 8 := by
    have lo := WitnessCore.minimum_degree k mQ (show support Q (a.f j) from ⟨_,Q.symm (a.adj j)⟩)
    have no : ¬ 9 ≤ degree Q (a.f j) := by
      intro hi
      simp [Nat.testBit_xor,full d a j,(a.heavy j).mpr hi] at hj
    omega
  have empty : ∀ S : Set67, (∀ y, S y → Q.adj x y ∧ y ≠ a.f i ∧ 9 ≤ degree Q y) →
      (∀ y, S y → 9 + into Q (fun z => Q.adj x z ∧ ¬ S z) y ≤ degree Q y) →
      ∀ y, ¬ S y := by
    intro S sub big
    refine eliminate d a top S (fun y sy => (sub y sy).1) big _ 9 ?_ run
    apply add_safe
    · intro j hj sj
      have := light j hj
      have := (sub _ sj).2.2
      omega
    exact fun si => (sub _ si).2.1 rfl
  simp only [Bool.or_eq_true,decide_eq_true_eq] at test
  rcases test with (touch|split)|spec
  · apply SmallStar.drops k mQ (by omega) (a.adj i) _ empty
    have b := row_bound d a i (fun y => degree Q y = 8) _ light
    apply Classical.byContradiction
    intro no
    have zero : into Q (fun y => Q.adj x y ∧ degree Q y = 8) (a.f i) = 0 :=
      count_empty fun y e => no ⟨y,e.1.1,e.2,e.1.2⟩
    omega
  · apply forced k mQ (a.adj i) _ empty
    intro H sub p sx
    exact p.strong (v := x) ⟨sx,fun h => h.2.1 rfl⟩ (split_after d a split sub)
  exact forced k mQ (a.adj i) (special_sound a top i spec) empty

end Erdos151.Order67.Master.NineStart
