import order67_lean.master.Relaxed28Path
import order67_lean.master.Relaxed28Rows

/-! The relaxed path estimate recovers the same set of accepted
degree-eight and degree-nine charts at order 28. -/
namespace Erdos151.Order67.Master.Relaxed28
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
open private PriceSmall.bit_eq from order67_lean.master.SmallPrice20Chart
variable {G Q : Host} {v x y z : V} {g : Group} {m : Nat}

private theorem hit_bits (lo : MinEight Q) (c : Chart Q v g m) (sz : g.rows.length = 8)
    (bp : BadPath Q v x y z) (i : Fin g.rows.length) (h : hits Q (c.f i) (pathSet x y z))
    (p : Nat) (eq : ∀ j : Fin g.rows.length, p.testBit j.val = true ↔ pathSet x y z (c.f j)) :
    3 ≤ bits g.rows.length (p &&& (255 ^^^ m)) + bits g.rows.length (p &&& g.rows.get i) := by
  have sub (j : V) (hj : pathSet x y z j) : Q.adj v j := by
    rcases hj with rfl|rfl|rfl
    · exact bp.vx
    · exact bp.vy
    exact bp.vz
  have all (j : Fin g.rows.length) : Nat.testBit 255 j.val = true :=
    (Nat.testBit_two_pow_sub_one 8 j.val).trans
      (decide_eq_true (Nat.lt_of_lt_of_eq j.isLt sz))
  have lights : bits g.rows.length (p &&& (255 ^^^ m)) =
      count (fun j => pathSet x y z j ∧ degree Q j = 8) := by
    unfold bits
    rw [List.countP_eq_length_filter,← List.length_map (f := c.f)]
    apply List.Perm.length_eq
    apply c.perm _ _ (fun j t => sub j t.1)
    intro j
    simp [Nat.testBit_and,Nat.testBit_xor,all j,PriceSmall.bit_eq c lo j,eq j]
  have neighbours : bits g.rows.length (p &&& g.rows.get i) =
      count (fun j => pathSet x y z j ∧ Q.adj (c.f i) j) := by
    unfold bits
    rw [List.countP_eq_length_filter,← List.length_map (f := c.f)]
    apply List.Perm.length_eq
    apply c.perm _ _ (fun j t => sub j t.1)
    intro j
    simp only [Nat.testBit_and,Bool.and_eq_true,c.row,eq j]
  rw [lights,neighbours]
  exact h

theorem accepted (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 28)
    (e : exc Q = 20) (hg : g ∈ book) (hm : m ∈ g.masks) (c : Chart Q v g m)
    (fc : Forces c) : g.accept m = true := by
  have lo := minimum f.free w
  by_cases d : degree Q v = 8
  · have sz := c.size.trans d
    have ok := List.all_eq_true.mp checked g hg
    simp only [check,sz,bne_self_eq_false,Bool.false_or,List.all_eq_true] at ok
    have run : g.paths.all (permits g m) = true := by
      apply List.all_eq_true.mpr
      intro p hp
      obtain ⟨x,y,z,bp,eq⟩ := fc p hp
      apply List.all_eq_true.mpr
      intro i _
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      by_cases t : p.testBit i.val = true ∨ m.testBit i.val = true
      · exact .inl t
      have out : ¬ pathSet x y z (c.f i) := fun h => t (.inl ((eq i).mpr h))
      have light : degree Q (c.f i) = 8 := by
        have := lo _ ⟨_,Q.symm (c.adj i)⟩
        have no : ¬ 9 ≤ degree Q (c.f i) := fun h => t (.inr ((c.heavy i).mpr h))
        omega
      exact .inr (hit_bits lo c sz bp i (missed a f w n e bp (c.adj i) light out).2 p eq)
    simpa [run] using ok m hm
  apply (g.accept_iff m).mpr
  intro p hp i
  obtain ⟨x,y,z,bp,eq⟩ := fc p hp
  rw [c.heavy,eq]
  by_cases hi : 9 ≤ degree Q (c.f i)
  · exact .inl hi
  have := lo _ ⟨_,Q.symm (c.adj i)⟩
  exact .inr (Classical.byContradiction fun out =>
    d (missed a f w n e bp (c.adj i) (by omega) out).1)

end Erdos151.Order67.Master.Relaxed28
