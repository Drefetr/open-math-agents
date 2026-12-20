import order67_lean.exterior41.Exterior41

/-! Round 13 §2. Minimise the retained vertex set for one prescription.
A split with at most one uncut edge restores the deleted vertex without
changing a single old edge colour. -/

namespace Erdos151.Order67.R13
open Reduction Exterior41

/-- The order and cut tests in Gen.cpp, on the edges of Q inside S. -/
def Strong (Q : Host) (S : Set67) : Prop :=
  8 ≤ count S ∧ ¬ WitnessCore.Split Q S

variable {Q : Host} {S T X : Set67} {x v : V}

theorem Strong.mono (h : Strong Q S) (sub : ∀ y, S y → T y) : Strong Q T := by
  refine ⟨Nat.le_trans h.1 (count_mono sub),?_⟩
  rintro ⟨b,one⟩
  exact h.2 ⟨b,fun i j k l si sj ij a sk sl kl d =>
    one (sub i si) (sub j sj) ij a (sub k sk) (sub l sl) kl d⟩

theorem root_strong (k : K4Free Q) (m : Minimal Q) (hx : support Q x) :
    Strong Q (Q.adj x) :=
  ⟨WitnessCore.minimum_degree k m hx, WitnessCore.no_split m hx⟩

/-- If every uncut edge lies in R, two or fewer vertices in R
would give a split with at most one uncut edge. -/
theorem Strong.uncut_three {R : Set67} (h : Strong Q S) (b : V → Bool)
    (loc : ∀ i j, S i → S j → Q.adj i j → b i = b j → R i ∧ R j) :
    3 ≤ count R := by
  apply Nat.le_of_not_gt
  intro small
  apply h.2
  refine ⟨b,?_⟩
  intro i j k l si sj ij a sk sl kl d
  obtain ⟨ri,rj⟩ := loc i j si sj ij a
  obtain ⟨rk,rl⟩ := loc k l sk sl kl d
  let pair := fun z => z = i ∨ z = j
  have ne : j ≠ i := fun e => Q.loopless _ (e ▸ ij)
  have two := count_lt (S := fun z => z = i) (T := pair) (fun _ r => .inl r)
    (Or.inr rfl : pair j) ne
  rw [count_singleton] at two
  have sub : ∀ z, pair z → R z := by rintro z (rfl|rfl) <;> assumption
  have cover (z) (rz : R z) : z = i ∨ z = j := by
    apply Classical.byContradiction
    intro miss
    have := count_lt sub rz miss
    omega
  rcases cover k rk with h₁|h₁ <;> rcases cover l rl with h₂|h₂
  · exact (Q.loopless i (by rw [h₁,h₂] at kl; exact kl)).elim
  · exact Or.inl ⟨h₁.symm,h₂.symm⟩
  · exact Or.inr ⟨h₂.symm,h₁.symm⟩
  · exact (Q.loopless j (by rw [h₁,h₂] at kl; exact kl)).elim

/-- Split the root link by adjacency to y. The common side is independent
and y has no neighbours on its own side, so at least three more positions
must lie on that side. -/
theorem Strong.codegree {y : V} (h : Strong Q (Q.adj x)) (k : K4Free Q) (e : Q.adj x y) :
    count (fun z => Q.adj x z ∧ Q.adj y z) + 4 ≤ degree Q x := by
  classical
  let R := fun z => Q.adj x z ∧ z ≠ y ∧ ¬ Q.adj y z
  let D := fun z => Q.adj x z ∧ ¬ Q.adj y z
  have three := h.uncut_three (R := R) (fun z => decide (Q.adj y z)) (by
    intro i j xi xj ij a
    have iff : Q.adj y i ↔ Q.adj y j := decide_eq_decide.mp a
    have ni : ¬ Q.adj y i := fun yi => k x y i j e xi xj ⟨yi,ij,Q.symm (iff.mp yi)⟩
    have nj := mt iff.mpr ni
    exact ⟨⟨xi,fun eq => nj (eq ▸ ij),ni⟩,⟨xj,fun eq => ni (eq ▸ Q.symm ij),nj⟩⟩)
  have four := count_lt (S := R) (T := D) (fun _ a => ⟨a.1,a.2.2⟩)
    (show D y from ⟨e,Q.loopless y⟩) (fun a => a.2.1 rfl)
  have bound := count_disjoint_le (S := fun z => Q.adj x z ∧ Q.adj y z) (T := D)
    (U := Q.adj x) (fun _ a => a.1) (fun _ a => a.1) (fun _ a b => b.2 a.2)
  unfold degree
  omega

/-- Minimise by number of retained vertices, keeping the entire
prescription including any isolated prescribed vertices. -/
theorem minimal_failure (off : ¬ X v) (bad : ¬ Blue (minus Q v) X) :
    ∃ S : Set67, (∀ i, X i → S i) ∧ ¬ S v ∧ ¬ Blue (cut Q S) X ∧
      ∀ y, S y → ¬ X y → Blue (cut Q (fun i => S i ∧ i ≠ y)) X := by
  let P (S : Set67) := (∀ i, X i → S i) ∧ ¬ S v ∧ ¬ Blue (cut Q S) X
  obtain ⟨S,⟨inc,out,fail⟩,least⟩ :=
    minimise count P (fun i => i ≠ v) ⟨fun _ h e => off (e ▸ h),fun h => h rfl,bad⟩
  refine ⟨S,inc,out,fail,?_⟩
  intro y sy ny
  apply Classical.byContradiction
  intro fail'
  exact least (fun i => S i ∧ i ≠ y)
    ⟨fun i h => ⟨inc i h,fun e => ny (e ▸ h)⟩,fun h => out h.1,fail'⟩
    (count_lt (fun _ h => h.1) sy (fun h => h.2 rfl))

/-- The link is measured in the actual retained subgraph. No global
minimality of Q, or unrestricted colouring of Q, is needed here. -/
theorem retained_strong (k : K4Free Q) (bad : ¬ Blue (cut Q S) X) (off : ¬ X x)
    (old : Blue (cut Q (fun i => S i ∧ i ≠ x)) X) :
    Strong Q (fun z => Q.adj x z ∧ S z) := by
  let L := fun z => Q.adj x z ∧ S z
  have no : ¬ WitnessCore.Split Q L := by
    rintro ⟨b,one⟩
    have split : WitnessCore.Split (cut Q S) ((cut Q S).adj x) :=
      ⟨b,fun _ _ _ _ xi xj ij a xk xl kl d =>
        one ⟨xi.1,xi.2.2⟩ ⟨xj.1,xj.2.2⟩ ij.1 a ⟨xk.1,xk.2.2⟩ ⟨xl.1,xl.2.2⟩ kl.1 d⟩
    have eq : cut Q (fun i => S i ∧ i ≠ x) = WitnessCore.withoutVertex (cut Q S) x :=
      Graph.ext (fun _ _ h => ⟨⟨h.1,h.2.1.1,h.2.2.1⟩,h.2.1.2,h.2.2.2⟩)
        (fun _ _ h => ⟨h.1.1,⟨h.1.2.1,h.2.1⟩,h.1.2.2,h.2.2⟩)
    rw [eq] at old
    obtain ⟨c,good,blue⟩ := old
    obtain ⟨f,hf,same⟩ := WitnessCore.restore_vertex good split
    apply bad
    refine ⟨f,hf,?_⟩
    intro i j hi hj ij
    have e : (WitnessCore.withoutVertex (cut Q S) x).adj i j :=
      ⟨ij,fun e => off (e ▸ hi),fun e => off (e ▸ hj)⟩
    exact (same i j e).trans (blue i j hi hj e)
  have tf : WitnessCore.TriangleFreeOn Q L := fun i j l a b c => k x i j l a.1 b.1 c.1
  exact ⟨Nat.le_of_not_gt fun lt => no (WitnessCore.split_of_le_seven tf (Nat.le_of_lt_succ lt)),no⟩

/-- Each oriented start has its own witness S. -/
theorem retained (k : K4Free Q) (starts : Starts Q) (e : Q.adj x v) :
    ∃ S : Set67, ¬ S v ∧ twice Q - twice (cut Q S) ≤ 116 ∧
      ∀ y, S y → ¬ prescribed Q x v y → Strong Q (fun z => Q.adj y z ∧ S z) := by
  obtain ⟨_,_,bad,bound⟩ := starts x v e
  obtain ⟨S,inc,out,fail,old⟩ := minimal_failure (fun h => Q.loopless v h.1) bad
  exact ⟨S,out,bound S inc out fail,fun y sy ny => retained_strong k fail ny (old y sy ny)⟩

end Erdos151.Order67.R13
