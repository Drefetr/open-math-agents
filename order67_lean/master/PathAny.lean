import order67_lean.master.PathPairLift
import order67_lean.master.PathSwitch

/-! With seven residual positions the pivot can be anywhere. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank
open scoped Classical
variable {H : Host} {x y z w : V}

private theorem seven_any (crit : Failure.Critical H (pathSet x y z))
    (xy : H.adj x y) (yz : H.adj y z) (xz : ¬ H.adj x z) (ne : x ≠ z)
    (small : count (residual H w) ≤ 7) : Heads.EqualPair H x y z := by
  have k := crit.four
  have bad := residual_triangle crit w
  by_cases wx : w = x
  · subst w
    exact Heads.endpoint k small bad xy ne
  by_cases wy : w = y
  · subst w
    exact Heads.middle k small bad xy yz
  by_cases wz : w = z
  · subst w
    exact (Heads.endpoint k small bad (H.symm yz) ne.symm).flip
  have off : ¬ pathSet x y z w := fun h => h.elim wx (fun t => t.elim wy wz)
  have rev : ¬ pathSet z y x w := fun h => h.elim wz (fun t => t.elim wy wx)
  have zx : ¬ H.adj z x := fun e => xz (H.symm e)
  have rx : ¬ H.adj w x → residual H w x := fun h => ⟨⟨_,xy⟩,Ne.symm wx,h⟩
  have ry : ¬ H.adj w y → residual H w y := fun h => ⟨⟨_,yz⟩,Ne.symm wy,h⟩
  have rz : ¬ H.adj w z → residual H w z := fun h => ⟨⟨_,H.symm yz⟩,Ne.symm wz,h⟩
  by_cases a : H.adj w x
  · by_cases b : H.adj w y
    · by_cases c : H.adj w z
      · have nonempty : ∃ i, residual H w i := Classical.byContradiction fun no =>
          bad (fun i _ _ hi => (no ⟨i,hi⟩).elim)
        obtain ⟨i,ri⟩ := nonempty
        obtain ⟨h,r,_⟩ := Heads.nohead k small ri
        exact Heads.placed k (r.placement k (by simp [stitch,a,b,c]))
      exact Heads.joined k small a b (rz c) yz ne
    exact Heads.placed k (seven_place k a b off yz xz small)
  by_cases c : H.adj w z
  · by_cases b : H.adj w y
    · exact (Heads.joined k small c b (rx a) (H.symm xy) ne.symm).flip
    exact (Heads.placed k (seven_place k c b rev (H.symm xy) zx small)).flip
  by_cases b : H.adj w y
  · exact Heads.placed k (Heads.two_out k small (rx a) (rz c) xz ne b)
  exact Heads.placed k (Heads.all_out k small (rx a) (ry b) (rz c) xy yz xz ne)

theorem residual_eight (crit : Failure.Critical H (pathSet x y z))
    (xy : H.adj x y) (yz : H.adj y z) (xz : ¬ H.adj x z) (ne : x ≠ z)
    (w : V) : 8 ≤ count (residual H w) := by
  apply Nat.le_of_not_gt
  intro small
  exact crit.bad ((seven_any crit xy yz xz ne (w := w) (by omega)).blue xy yz xz)

end Erdos151.Order67.Master
