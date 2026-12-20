import order67_lean.pathrank.Relax
import order67_lean.pathrank.Gain
import order67_lean.pathrank.Accounting
import order67_lean.pathrank.Drop
import order67_lean.pathrank.Rank
import order67_lean.pathrank.Pivot

/-! Construct the signed drop inequality from a prescribed failure.
The local link tests, finite pivot extensions and eleven-vertex
constraints are explicit inputs to reject_omission. -/
namespace Erdos151.Order67.PathRank
open Reduction Exterior41 Lower33

variable {G Q H : Host} {u v x y z : V}

theorem PathCore.outside_size (p : PathCore Q H v x y z) :
    count (outsideSet H (pathSet x y z)) + 3 = order H := by
  rw [← p.count_path]
  exact Nat.le_antisymm
    (count_disjoint_le (fun _ t => t.1) p.supp (fun _ t => t.2))
    (count_cover_le fun i h => (Classical.em (pathSet x y z i)).symm.imp_left (fun a => ⟨h,a⟩))

noncomputable def assemble (k : K4Free G) (cap : Cap G) (w : Witness G Q)
    (p : PathCore Q H v x y z) (e : Q.adj v u) (du : degree Q u = 8)
    (out : ¬ pathSet x y z u) (core : 19 ≤ order H) (pivot : 29 ≤ order Q → 20 ≤ order H)
    (diamond : LightDiamond Q) (test : TenLocal H (pathSet x y z))
    : DropData (order Q) (exc Q) := by
  have kq := k.mono (w.1.trans (marked_sub G))
  have eight := Exterior41.minimum k w
  have sx : support H x := ⟨y,p.xy⟩
  have sy : support H y := ⟨z,p.yz⟩
  have sz : support H z := ⟨y,H.symm p.yz⟩
  have vo : omitted Q H v := ⟨⟨u,e⟩,p.centre⟩
  have uo : omitted Q H u := ⟨⟨v,Q.symm e⟩,p.omitted kq e du out⟩
  have a := (p.path_bounds kq).1
  have b := (p.path_bounds kq).2.1
  have c := (p.path_bounds kq).2.2
  have dx := (p.gains kq).1
  have dy := (p.gains kq).2.1
  have dz := (p.gains kq).2.2
  have lx := (kept_bounds k cap w sx p.centre p.path.vx).1
  have ux := (kept_bounds k cap w sx p.centre p.path.vx).2
  have ly := (kept_bounds k cap w sy p.centre p.path.vy).1
  have uy := (kept_bounds k cap w sy p.centre p.path.vy).2
  have lz := (kept_bounds k cap w sz p.centre p.path.vz).1
  have uz := (kept_bounds k cap w sz p.centre p.path.vz).2
  have size := p.outside_size
  have n := omitted_size p.subQ
  refine {
    W := count (outsideSet H (pathSet x y z))
    L := outsideExcess H (pathSet x y z)
    r := count (omitted Q H)
    h := omittedHeavy Q H
    m := omittedEdges Q H
    Δ := loss Q H
    a := ⟨degree H x, keptDegree Q H x, pathCost H (pathSet x y z) x,
      by omega, Int.ofNat_le.mpr (kept_mono p.subQ x), lx, by omega,
      dx⟩
    b := ⟨degree H y, keptDegree Q H y, pathCost H (pathSet x y z) y,
      by omega, Int.ofNat_le.mpr (kept_mono p.subQ y), ly, by omega,
      dy⟩
    c := ⟨degree H z, keptDegree Q H z, pathCost H (pathSet x y z) z,
      by omega, Int.ofNat_le.mpr (kept_mono p.subQ z), lz, by omega,
      dz⟩
    size := by omega
    core := by omega
    pivot := by intro t; have := pivot (by omega); omega
    pair := by have := two_omitted vo uo e; omega
    heavy := by omega
    loss := p.loss_bound_path
    internal := omitted_internal eight H
    turan := omitted_turan kq H
    light := omitted_light eight diamond
    diamond := ?_
    rank := p.price_bound test (Int.le_refl _) (Int.le_refl _) (Int.le_refl _)
  }
  intro r h
  have pair {i j} := pair_diamond (x := i) (y := j) eight diamond e vo uo (by omega) (by omega)
  exact ⟨pair sx sy (fun eq => H.loopless y (eq ▸ p.xy)),
    pair sy sz (fun eq => H.loopless z (eq ▸ p.yz)), pair sx sz p.path.ne⟩

#print axioms assemble

/-- The graph-to-drop reduction for a witness violating the target.
The local tests are kept explicit, in particular the three prescribed
positions are excluded from both the eight-link rows and the diamond. -/
theorem reject_omission (k : K4Free G) (cap : Cap G) (w : Witness G Q)
    (lo : 26 ≤ order Q) (top : order Q ≤ 31) (hi : exc Q ≤ 18)
    (bad : 102 * exc Q < 64 * (order Q : Int))
    (p : PathCore Q H v x y z) (e : Q.adj v u) (du : degree Q u = 8)
    (out : ¬ pathSet x y z u) (diamond : LightDiamond Q)
    (dq : NineLocal Q (fun _ => False)) (dh : TenSmall H (pathSet x y z))
    (tests : PivotTests H x y z) (dhm : OutsideDiamond H (pathSet x y z))
    (eleven : (count (omitted Q H) : Int) = 11 →
      ElevenData (omittedHeavy Q H) (omittedEdges Q H)) : False := by
  have sub := w.1.trans (marked_sub G)
  have kq := k.mono sub
  have capQ (i) := Nat.le_trans (degree_mono sub i) (degree_le k cap i)
  have capH (i) := Nat.le_trans (degree_mono p.subQ i) (capQ i)
  have pivot (n : 29 ≤ order Q) := p.order20 kq capQ tests
    (few_big kq w.2 capQ dq n hi) dhm
  let D := assemble k cap w p e du out (p.order19 kq tests) pivot diamond
    (tenLocal (kq.mono p.subQ) capH dh)
  exact noDrop (by omega) (by omega) hi bad D
    (omitted_ten (H := H) kq (minimum k w) diamond) eleven

#print axioms reject_omission
end Erdos151.Order67.PathRank
