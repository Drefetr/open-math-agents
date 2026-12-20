import order67_lean.master.PathTransfer

/-! The individual rank bound uses only unprescribed prices,
ordinary link words and the pivot placements. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank
variable {G Q H M : Host} {u v x y z : V}

private noncomputable def assembled (k : K4Free G) (cap : Cap G) (w : Witness G Q)
    (p : PathCore Q H v x y z) (e : Q.adj v u) (du : degree Q u = 8)
    (out : ¬ pathSet x y z u) (core : 19 ≤ order H) (pivot : 29 ≤ order Q → 20 ≤ order H)
    (diamond : LightDiamond Q) (ext : PathExtension H M (pathSet x y z)) (tests : LowerDensity.PriceTests M)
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
    a := ⟨degree H x, keptDegree Q H x, gain (degree H x) 1,
      by omega, Int.ofNat_le.mpr (kept_mono p.subQ x), lx, by omega,
      Int.le_refl _⟩
    b := ⟨degree H y, keptDegree Q H y, gain (degree H y) 2,
      by omega, Int.ofNat_le.mpr (kept_mono p.subQ y), ly, by omega,
      Int.le_refl _⟩
    c := ⟨degree H z, keptDegree Q H z, gain (degree H z) 1,
      by omega, Int.ofNat_le.mpr (kept_mono p.subQ z), lz, by omega,
      Int.le_refl _⟩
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
    rank := extension_rank p kq ext tests (fun i => Nat.le_trans
      (degree_mono (p.subQ.trans (w.1.trans (marked_sub G))) i) (degree_le k cap i))
  }
  intro r h
  have pair {i j} := pair_diamond (x := i) (y := j) eight diamond e vo uo (by omega) (by omega)
  exact ⟨pair sx sy (fun eq => H.loopless y (eq ▸ p.xy)),
    pair sy sz (fun eq => H.loopless z (eq ▸ p.yz)), pair sx sz p.path.ne⟩

theorem rankOfShort {G : Host} (k : K4Free G) (cap : Cap G) (census : PathRank.Census)
    (tables : ShortTables) (ten : ∀ M : Host, K4Free M → Minimal M → LowerDensity.TenTest M) :
    Lower33.RankBound G := by
  intro Q w lo top hi
  apply Int.le_of_not_gt
  intro bad
  have kq := k.mono (w.1.trans (marked_sub G))
  have admission (M : Host) (km : K4Free M) (m : Minimal M) := (tables.words M km m).admission census km m
  have cov := (admission Q kq w.2).cover kq w.2.1
  have eight := minimum k w
  refine (Int.not_lt_of_ge (endpoints eight cov ?_)) bad
  intro v d x y z bp u vu du
  apply Classical.byContradiction
  intro out
  obtain ⟨H,p⟩ := bp.core w.2
  have crit := p.critical kq
  have tests := p.of_nine_positions kq ((tables.pivots H x y z p.xy p.yz p.xz p.path.ne crit).test crit)
  have two := two_omitted (Q := Q) (H := H) ⟨⟨_,vu⟩,p.centre⟩
    ⟨⟨_,Q.symm vu⟩,p.omitted kq vu du out⟩ vu
  have size := omitted_size p.subQ
  obtain ⟨M,ext⟩ := extend_path p (kq.mono p.subQ) (by omega)
  have cm := (admission M ext.free ext.minimal).cover ext.free ext.minimal.1
  have di := extended_diamond ext cm
  have prices : LowerDensity.PriceTests M :=
    ⟨cm.nine (fun _ h => WitnessCore.minimum_degree ext.free ext.minimal h), ten M ext.free ext.minimal⟩
  have capQ (i) := Nat.le_trans (degree_mono (w.1.trans (marked_sub G)) i) (degree_le k cap i)
  have pivot (n : 29 ≤ order Q) := p.order20 kq capQ tests (few_big kq w.2 capQ (cov.nine eight) n hi) di
  have diamond := cov.diamond eight
  let D := assembled k cap w p vu du out (p.order19 kq tests) pivot diamond ext prices
  exact noDrop (by omega) (by omega) hi bad D
    (omitted_ten (H := H) kq eight diamond)
    (fun eq11 => elevenData kq eight diamond (cov.pair eight)
      (fun _ eq S sub small => lightLink cov eq S sub small) (by change (count (omitted Q H) : Int) = 11 at eq11; omega))

end Erdos151.Order67.Master

