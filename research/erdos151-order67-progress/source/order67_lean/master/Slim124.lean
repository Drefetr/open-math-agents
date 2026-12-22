import order67_lean.master.Path128

/-! At order 28 and at most 124 edges, each failed path omits at
most three vertices. In the equality case every prescribed position
retains at most seven neighbours in the induced subgraph. -/
namespace Erdos151.Order67.Master.Path125
open Reduction Exterior41 Lower33 PathRank Path128 Fee30
open scoped Classical
open private degree_partition from order67_lean.pathrank.Accounting
open private Relaxed28.light from order67_lean.master.Relaxed28Path
open private ends from order67_lean.pathrank.Drop
open private Fee30.smallEnd Fee30.smallMid from order67_lean.master.PathCost30
variable {Q H : Host} {i v x y z : V}

private theorem priceBound {a b c A B C : Int}
    (sum : 7888 ≤ A + B + C ∧ A ≤ 3020 ∧ B ≤ 2580 ∧ C ≤ 3020 ∨
           10936 ≤ A + B + C ∧ A ≤ 3980 ∧ B ≤ 3716 ∧ C ≤ 3980 ∨
           13984 ≤ A + B + C ∧ A ≤ 5176 ∧ B ≤ 4852 ∧ C ≤ 5176)
    (a8 : 8 ≤ a → A ≤ 2060) (b8 : 8 ≤ b → B ≤ 1680) (c8 : 8 ≤ c → C ≤ 2060) :
    a ≤ 7 ∧ b ≤ 7 ∧ c ≤ 7 := by
  by_cases x : 8 ≤ a
  · have := a8 x; omega
  by_cases y : 8 ≤ b
  · have := b8 y; omega
  by_cases z : 8 ≤ c
  · have := c8 z; omega
  omega

set_option maxHeartbeats 300000 in
private theorem cost124 {r h m W L Δ : Int} (a : Position 1 r) (b : Position 2 r)
    (c : Position 1 r) (size : W+r = 25) (core : 17 ≤ W)
    (heavy : 0 ≤ h) (internal : 8*r+2*h-2*m ≤ Δ) (tur : 3*m ≤ r*r)
    (loss : 24-Δ ≥ L+(a.K-8)+(b.K-8)+(c.K-8))
    (rank : 1524*L ≥ 760*W-(a.g+b.g+c.g))
    (sharp : 1524*L ≥ 312+760*W-(end20 a.k + middle 176 b.k + end20 c.k))
    (drop : 4 ≤ r → (if r = 4 then 24 else 26) ≤ Δ)
    (cases : r = 3 → Trip m h a.K ∧ Trip m h b.K ∧ Trip m h c.K) :
    r ≤ 3 ∧ (r = 3 → a.K ≤ 7 ∧ b.K ≤ 7 ∧ c.K ≤ 7) := by
  constructor
  · have ha := ends a
    have hc := ends c
    have hb : b.net ≤ 6354 := b.bound (j := 4) (by decide) (by decide)
      (Int.le_trans b.minDeg b.sub)
    have total : 1524 * Δ + 760 * W ≤ 1524 * 24 + a.net + b.net + c.net := by
      unfold Position.net
      omega
    by_cases large : 4 ≤ r
    · have := drop large
      split at this <;> omega
    omega
  intro three
  obtain ⟨a5,a6,a7,a8,_⟩ := Fee30.smallEnd a
  obtain ⟨c5,c6,c7,c8,_⟩ := Fee30.smallEnd c
  obtain ⟨b5,b6,b7,b8,_⟩ := Fee30.smallMid b
  have ib := b.induced
  have bb := b5 (by omega)
  obtain ⟨⟨u,v,w⟩,⟨x,y,z⟩,⟨i,j,k⟩⟩ := cases three
  rw [three] at tur
  have first : end20 a.k + 1524 * (8-a.K) + (middle 176 b.k + 1524 * (8-b.K)) +
       (end20 c.k + 1524 * (8-c.K)) ≥ 17032 + 1524 * (Δ - 24) := by omega
  clear loss rank sharp size core drop cases
  refine priceBound ?_ a8 b8 c8
  by_cases all : m = 3
  · by_cases light : h = 0
    · exact .inl ⟨by omega,a7 (v all light),(b7 (y all light)).1,c7 (j all light)⟩
    exact .inr (.inl ⟨by omega,(a6 (u all)).1,b6 (x all),(c6 (i all)).1⟩)
  by_cases two : m = 2 ∧ h = 0
  · exact .inr (.inl ⟨by omega,(a6 (w two.1 two.2)).1,b6 (z two.1 two.2),(c6 (k two.1 two.2)).1⟩)
  exact .inr (.inr ⟨by omega,a5,bb,c5⟩)

theorem kept (eight : MinEight Q) (top : ∀ i, degree Q i ≤ 12) (si : support H i)
    (qi : support Q i) :
    8 - (count (omitted Q H) : Int) ≤ (keptDegree Q H i : Int) ∧ keptDegree Q H i ≤ 12 := by
  have d := eight i qi
  have u := top i
  have sub : into Q (omitted Q H) i ≤ count (omitted Q H) := count_mono fun _ h => h.1
  have add := degree_partition Q H i
  rw [keptDegree,inside_degree si]
  omega

set_option maxHeartbeats 700000 in
theorem bounds124 (a : Local) (kq : K4Free Q) (m : Minimal Q) (n : order Q = 28)
    (M : edges Q ≤ 124) (top : ∀ i, degree Q i ≤ 12) (p : PathCore Q H v x y z) :
    count (omitted Q H) ≤ 3 ∧ (count (omitted Q H) = 3 →
      keptDegree Q H x ≤ 7 ∧ keptDegree Q H y ≤ 7 ∧ keptDegree Q H z ≤ 7) := by
  have e : exc Q ≤ 24 := by unfold exc; rw [twice_edges]; omega
  have tables := a.paths
  have census := path_census
  have ten (M : Host) (km : K4Free M) (m : Minimal M) := (a.density.tests km m).2
  have admission (M : Host) (km : K4Free M) (m : Minimal M) := (tables.words M km m).admission census km m
  have cov := (admission Q kq m).cover kq m.1
  have eight : MinEight Q := fun _ h => WitnessCore.minimum_degree kq m h
  have crit := p.critical kq
  have tests := p.of_nine_positions kq ((tables.pivots H x y z p.xy p.yz p.xz p.path.ne crit).test crit)
  have size := omitted_size p.subQ
  obtain ⟨F,ext⟩ := extend_path p (kq.mono p.subQ) (by omega)
  have cm := (admission F ext.free ext.minimal).cover ext.free ext.minimal.1
  have prices : LowerDensity.PriceTests F :=
    ⟨cm.nine (fun _ h => WitnessCore.minimum_degree ext.free ext.minimal h), ten F ext.free ext.minimal⟩
  have capQ (i) : degree Q i ≤ 13 := Nat.le_trans (top i) (by decide)
  have capH (i) := Nat.le_trans (degree_mono p.subQ i) (capQ i)
  have core := p.order19 kq tests
  have diamond := cov.diamond eight
  have outside := p.outside_size
  have bounds := p.path_bounds kq
  have sx : support H x := ⟨_,p.xy⟩
  have sy : support H y := ⟨_,p.yz⟩
  have sz : support H z := ⟨_,H.symm p.yz⟩
  have lx := kept eight top sx ⟨_,Q.symm p.path.vx⟩
  have ly := kept eight top sy ⟨_,Q.symm p.path.vy⟩
  have lz := kept eight top sz ⟨_,Q.symm p.path.vz⟩
  let r : Int := count (omitted Q H)
  let A : Position 1 r := ⟨degree H x, keptDegree Q H x, PathRank.gain (degree H x) 1,
    by omega, Int.ofNat_le.mpr (kept_mono p.subQ x), lx.1, by omega, Int.le_refl _⟩
  let B : Position 2 r := ⟨degree H y, keptDegree Q H y, PathRank.gain (degree H y) 2,
    by omega, Int.ofNat_le.mpr (kept_mono p.subQ y), ly.1, by omega, Int.le_refl _⟩
  let C : Position 1 r := ⟨degree H z, keptDegree Q H z, PathRank.gain (degree H z) 1,
    by omega, Int.ofNat_le.mpr (kept_mono p.subQ z), lz.1, by omega, Int.le_refl _⟩
  have lossBound := p.loss_bound_path
  have rank := extension_rank p kq ext prices capH
  obtain ⟨sharp,_⟩ := Fee30.rank30 p kq ext prices capH
  have next : 20 ≤ order H := by
    by_cases small : order H ≤ 19
    · obtain ⟨i,si,_,win⟩ := path_window census tables.words crit small p.xy p.yz p.xz p.path.ne
      have di : 9 ≤ degree H i := by unfold PivotWindow at win; omega
      exact (p.fails (tests.nine (by omega) i si.1 si.2 di)).elim
    omega
  have loss : 24-loss Q H ≥ outsideExcess H (pathSet x y z) +
      (A.K-8) + (B.K-8) + (C.K-8) := by
    dsimp only [A,B,C,outsideExcess]
    omega
  have zcost := cost124 A B C (W := count (outsideSet H (pathSet x y z)))
    (L := outsideExcess H (pathSet x y z)) (h := omittedHeavy Q H) (m := omittedEdges Q H)
    (Δ := PathRank.loss Q H) (by unfold r; omega) (by omega)
    (by omega) (omitted_internal eight H) (omitted_turan kq H) loss rank sharp
    (fun big => by
      have t := Path128.drop kq eight cov (H := H) (by unfold r at big; omega) (by omega)
      unfold r
      by_cases five : count (omitted Q H) = 5
      · have bd := omitted_internal eight H
        have tur := omitted_turan kq H
        rw [five] at tur
        by_cases zero : omittedHeavy Q H = 0
        · have b := light_edges diamond (P := omitted Q H)
            (fun _ u => Relaxed28.light eight u zero) (by omega)
          rw [five] at b
          unfold omittedEdges at bd
          split <;> omega
        split <;> omega
      split <;> split at t <;> omega)
    (fun eq => by
      have three : count (omitted Q H) = 3 := by unfold r at eq; omega
      exact ⟨by simpa [Trip,A] using triple kq eight diamond three sx ⟨_,p.path.xy⟩,
        by simpa [Trip,B] using triple kq eight diamond three sy ⟨_,p.path.yz⟩,
        by simpa [Trip,C] using triple kq eight diamond three sz ⟨_,Q.symm p.path.yz⟩⟩)
  dsimp only [A,B,C,r] at zcost
  omega

theorem short124 (a : Local) (k : K4Free Q) (m : Minimal Q) (n : order Q = 28)
    (M : edges Q ≤ 124) (top : ∀ i, degree Q i ≤ 12) (p : PathCore Q H v x y z) :
    count (omitted Q H) ≤ 3 := (bounds124 a k m n M top p).1

theorem triple_bound (a : Local) (k : K4Free Q) (m : Minimal Q) (n : order Q = 28)
    (M : edges Q ≤ 124) (top : ∀ i, degree Q i ≤ 12) (p : PathCore Q H v x y z)
    (r : count (omitted Q H) = 3) :
    keptDegree Q H x ≤ 7 ∧ keptDegree Q H y ≤ 7 ∧ keptDegree Q H z ≤ 7 :=
  (bounds124 a k m n M top p).2 r

end Erdos151.Order67.Master.Path125
#print axioms Erdos151.Order67.Master.Path125.bounds124
