import order67_lean.master.LinkHigh37
import order67_lean.master.StarCore30

/-! A critical graph has incomparable open neighbourhoods. This applies
in both directions to a vertex outside a closed star. A second estimate
counts contacts at two adjacent vertices outside the same star. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank
open scoped Classical
variable {Q : Host} {x y z : V}

theorem incomparable (m : Minimal Q) (s : support Q x) (ne : x ≠ y) :
    ∃ i, Q.adj x i ∧ ¬ Q.adj y i := by
  apply Classical.byContradiction
  intro no
  have sub (i) (e : Q.adj x i) : Q.adj y i :=
    Classical.byContradiction (fun h => no ⟨i,e,h⟩)
  let p := fun i => if i = x then y else i
  have out (i : V) : p i ≠ x := by
    unfold p
    split
    · exact ne.symm
    exact ‹_›
  have adj {i j} (h : Q.adj i j) : (WitnessCore.withoutVertex Q x).adj (p i) (p j) := by
    refine ⟨?_,out i,out j⟩
    by_cases a : i = x
    · subst i
      have b : j ≠ x := fun e => Q.loopless x (e ▸ h)
      simpa [p,b] using sub j h
    by_cases b : j = x
    · subst j
      simpa [p,a] using Q.symm (sub i (Q.symm h))
    simpa [p,a,b]
  obtain ⟨c,g⟩ := WitnessCore.colourable_without_vertex m s
  exact m.1 ⟨fun i j => c (p i) (p j),fun _ _ => g.1 _ _,
    fun _ _ _ a b e => g.2 _ _ _ (adj a) (adj b) (adj e)⟩

theorem outside_pos (m : Minimal Q) (h : PathRank.residual Q x y) :
    1 ≤ into Q (PathRank.residual Q x) y := by
  obtain ⟨i,e,t⟩ := incomparable m h.1 h.2.1
  have r : PathRank.residual Q x i :=
    ⟨⟨_,Q.symm e⟩,fun eq => h.2.2 (eq ▸ Q.symm e),t⟩
  have q : count (fun j => j = i) ≤ into Q (PathRank.residual Q x) y :=
    count_mono (fun _ u => u.symm ▸ ⟨r,e⟩)
  rw [count_singleton] at q
  exact q

theorem outside_partition (h : PathRank.residual Q x y) :
    degree Q y = into Q (Q.adj x) y + into Q (PathRank.residual Q x) y := by
  apply Nat.le_antisymm
  · apply count_cover_le
    intro i e
    by_cases a : Q.adj x i
    · exact .inl ⟨a,e⟩
    exact .inr ⟨⟨⟨_,Q.symm e⟩,fun eq => h.2.2 (eq ▸ Q.symm e),a⟩,e⟩
  exact count_disjoint_le (fun _ a => a.2) (fun _ b => b.2) (fun _ a b => b.1.2.2 a.1)

theorem outside_adjacent (k : K4Free Q) (m : Minimal Q) (d : degree Q x = 8)
    (hy : PathRank.residual Q x y) (hz : PathRank.residual Q x z) (e : Q.adj y z) :
    4 ≤ into Q (PathRank.residual Q x) y + into Q (PathRank.residual Q x) z := by
  let D := fun i => Q.adj x i ∧ Q.adj y i ∧ ¬ Q.adj z i
  have lo : into Q (Q.adj x) y ≤ into Q (Q.adj z) y + count D := by
    apply count_cover_le
    intro i h
    by_cases a : Q.adj z i
    · exact .inl ⟨a,h.2⟩
    exact .inr ⟨h.1,h.2,a⟩
  have hi : count D + into Q (Q.adj x) z ≤ degree Q x :=
    count_disjoint_le (fun _ a => a.1) (fun _ b => b.1) (fun _ a b => a.2.2 b.2)
  have := link_gap k m (Q.symm e)
  have := WitnessCore.minimum_degree k m hz.1
  have := outside_partition hy
  have := outside_partition hz
  omega

end Erdos151.Order67.Master.SmallStar
