import order67_lean.master.PrescribedDiamond

/-! A vertex adjacent to the deleted start drops to eight if it started
at nine and survives. If every common neighbour with the centre was
light, two triangles on their remaining edge give a free diamond. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank
variable {Q H : Host} {x y v : V} {g : Group} {m : Nat}

theorem drops_pivot (d : degree Q x = 9) (e : Q.adj x v)
    (xy : Q.adj x y) (yv : Q.adj y v) (dy : degree Q y ≤ 9)
    (common : ∀ z, Q.adj x z → Q.adj y z → degree Q z ≤ 8)
    (sub : Sub H (minus Q v)) (p : Failure.Critical H (prescribed Q x v)) :
    ¬ support H x := by
  intro sx
  have su : Sub H Q := sub.trans (cut_sub ..)
  have missing (i : V) (iv : Q.adj i v) : degree H i < degree Q i :=
    count_lt (fun _ h => su h) iv (fun h => (sub h).2.2 rfl)
  have hx : Failure.free H (prescribed Q x v) x := ⟨sx,fun h => h.2.1 rfl⟩
  have dx : degree H x = 8 := by
    have := p.eight hx
    have := missing x e
    omega
  have edge : H.adj x y := by
    apply Classical.byContradiction
    intro no
    let X := fun j => Q.adj x j ∧ j ≠ v
    have lo : degree H x < count X := count_lt (fun _ h => ⟨su h,(sub h).2.2⟩)
      ⟨xy,fun eq => Q.loopless v (eq ▸ yv)⟩ no
    have hi : count X < degree Q x := count_lt (fun _ h => h.1) e (fun h => h.2 rfl)
    omega
  have free (i) (xi : H.adj x i) : Failure.free H (prescribed Q x v) i :=
    ⟨⟨_,H.symm xi⟩,fun h => h.2.2 (su xi)⟩
  have hy := free y edge
  have ey : degree H y = 8 := by
    have := p.eight hy
    have := missing y yv
    omega
  have light (z) (xz : H.adj x z) (yz : H.adj y z) : degree H z = 8 :=
    Nat.le_antisymm (Nat.le_trans (degree_mono su z) (common z (su xz) (su yz)))
      (p.eight (free z xz))
  obtain ⟨z,w,ne,xz,yz,xw,yw⟩ := p.two hx.2 edge
  exact PrescribedDiamond.impossible p hx hy (free z xz) (free w xw)
    dx ey (light z xz yz) (light w xw yw) edge xz xw yz yw ne

private theorem touches : ∀ i : Fin 9, 1 ≤ i.val → i.val ≤ 4 →
    Nat.testBit 30 i.val = true := by decide +kernel

private theorem all_light : ∀ i : Fin 9, Nat.testBit 30 i.val = true →
    Nat.testBit 481 i.val = false := by decide +kernel

/-- Position seven has exactly the four light neighbours. Every one
of those four starts forces the centre out of the failed prescription. -/
theorem drops_nine (a : Chart Q x g m)
    (rows : g.rows = [88,448,224,385,161,276,7,30,42]) (mask : m = 481)
    (seven : ∀ j : Fin g.rows.length, j.val = 7 → degree Q (a.f j) ≤ 9)
    (i : Fin g.rows.length) (lo : 1 ≤ i.val) (hi : i.val ≤ 4)
    (sub : Sub H (minus Q (a.f i))) (p : Failure.Critical H (prescribed Q x (a.f i))) :
    ¬ support H x := by
  have size : g.rows.length = 9 := by rw [rows]; rfl
  let j : Fin g.rows.length := ⟨7,by omega⟩
  have row : g.rows.get j = 30 := by
    change g.rows[7]'(by omega) = 30
    simp [rows]
  have adj : Q.adj (a.f j) (a.f i) := by
    apply (a.row j i).mp
    rw [row]
    exact touches ⟨i.val,by omega⟩ lo hi
  refine drops_pivot (a.size.symm.trans size) (a.adj i) (a.adj j) adj (seven j rfl) ?_ sub p
  intro z xz yz
  obtain ⟨k,rfl⟩ := a.onto z xz
  have hit := (a.row j k).mpr yz
  rw [row] at hit
  have low := all_light ⟨k.val,by omega⟩ hit
  apply Nat.le_of_not_gt
  intro h
  have bit := (a.heavy k).mpr h
  rw [mask] at bit
  exact Bool.false_ne_true (low.symm.trans bit)

#print axioms drops_nine
end Erdos151.Order67.Master.SmallStar
