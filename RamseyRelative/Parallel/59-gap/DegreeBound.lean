import Budget

/-! An application of the extra unit at rank four. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)
open Erdos151.RamseyRelative.Four

open Erdos151.RamseyRelative.Components (BothRows)
variable {α : Type} {d : Enumeration α} {Q : α → α → Prop} {q : Nat}

def cubic (d : Enumeration α) (Q : α → α → Prop) (x : α) : Prop :=
  d.card (Q x) = 3

private def blocked (d : Enumeration α) (Q : α → α → Prop) (S : α → Prop) (u : α) :=
  cubic d Q u ∧ closed Q S u

private theorem small_row (h : Good d q Q) (ext : d.card allV = M q) (hq : 5 ≤ q)
    (x : α) : d.card (fun y => cubic d Q y ∧ Q x y) ≤ 1 := by
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨f, inj, mem⟩ := index_set (k := 2) many
  have ne : f 0 ≠ f 1 := fun eq => (show (0 : Fin 2) ≠ 1 by decide) (inj eq)
  have lb := common_neighbour h ext hq ne (h.1.symm _ _ (mem 0).2) (h.1.symm _ _ (mem 1).2)
  have a : d.card (Q (f 0)) = 3 := (mem 0).1
  have b : d.card (Q (f 1)) = 3 := (mem 1).1
  omega

/-- While choosing four independent vertices, each chosen vertex blocks
at most two degree-three labels and costs at most four labels in total. -/
private theorem select_cubic (h : Good d q Q) (ext : d.card allV = M q) (hq : 5 ≤ q)
    (many : 6 < d.card (cubic d Q)) (k : Nat) (le : k ≤ 4) :
    ∃ S, Independent Q S ∧ d.card S = k ∧ d.card (closed Q S) ≤ 4*k ∧
      d.card (blocked d Q S) ≤ 2*k := by
  induction k with
  | zero =>
    let E : α → Prop := fun _ => False
    have eq : closed Q E = E := by funext x; simp [closed, E]
    have eb : blocked d Q E = E := by funext x; simp [blocked, E, closed]
    refine ⟨E, fun _ _ h => h.elim, card_empty d, ?_, ?_⟩
    · rw [eq]; exact Nat.le_of_eq (card_empty d)
    · rw [eb]; exact Nat.le_of_eq (card_empty d)
  | succ k ih =>
    obtain ⟨S, ind, size, cost, used⟩ := ih (by omega)
    have fresh : ∃ x, cubic d Q x ∧ ¬ closed Q S x := by
      apply Classical.byContradiction
      intro none
      have ub := d.mono (cubic d Q) (blocked d Q S)
        (fun x cx => ⟨cx, Classical.byContradiction (fun free => none ⟨x, cx, free⟩)⟩)
      omega
    obtain ⟨x, deg, free⟩ := fresh
    let T := DegreeThree.Insert x S
    have cover : Inside (closed Q T) (BothRows (DegreeThree.Insert x (Q x)) (closed Q S)) := by
      rintro y ((e|sy)|⟨z, (e|sz), zy⟩)
      · exact .inl (.inl e)
      · exact .inr (.inl sy)
      · exact .inl (.inr (e ▸ zy))
      · exact .inr (.inr ⟨z, sz, zy⟩)
    refine ⟨T, ind_insert h.1.symm x (h.1.irr _) ind
      (fun y sy xy => free (.inr ⟨y, sy, h.1.symm _ _ xy⟩)), ?_, ?_, ?_⟩
    · exact (d.counts x S (fun sx => free (.inl sx))).trans (congrArg Nat.succ size)
    · have sum := Nat.le_trans (d.mono _ _ cover) (d.union_le _ _)
      have one := card_insert_le d x (Q x)
      unfold cubic at deg
      omega
    · let N := fun y => cubic d Q y ∧ Q x y
      have sub : Inside (blocked d Q T)
          (BothRows (DegreeThree.Insert x N) (blocked d Q S)) := by
        intro y b
        rcases cover y b.2 with (e|xy)|sy
        · exact .inl (.inl e)
        · exact .inl (.inr ⟨b.1, xy⟩)
        · exact .inr ⟨b.1, sy⟩
      have sum := Nat.le_trans (d.mono _ _ sub) (d.union_le _ _)
      have one := card_insert_le d x N
      have two : d.card N ≤ 1 := small_row h ext hq x
      omega

theorem at_most_six_cubic (h : Good d q Q) (ext : d.card allV = M q) (hq : 8 ≤ q) :
    d.card (cubic d Q) ≤ 6 := by
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨S, ind, size, cost, _⟩ := select_cubic h ext (by omega) many 4 (by decide)
  have lb := closed_budget h ext ind (by omega)
  unfold budget at lb
  rw [size, Nat.min_eq_left (show 4 ≤ q-4 by omega)] at lb
  omega

end Erdos151.RamseyRelative.Gap
