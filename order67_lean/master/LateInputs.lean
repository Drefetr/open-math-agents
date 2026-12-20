import order67_lean.master.PathSender
import order67_lean.review.Order67Review

/-! Reuse the private-group and prescribed-path tests at order 27.
The family bounds refer to a comparison on the actual exterior set.
The row construction works at size 40 without adding a position. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41

variable {G Q H F : Host} {A W X : Set67} {B : V → Set67}

/-- Hall data have the exact independence property used by the earlier
family proof. Both definitions include empty subfamilies. -/
theorem hallFamily (h : LocalHall.GroupData F A W B) : Private41.Family F A W B :=
  ⟨h.triangleFree, fun x y a => h.separate x a y,
    fun x z y a b => h.unique x z a b y, h.indep, h.size,
    fun I sub U => h.extend I U sub⟩

/-- The two exceptional cells (8,17) and (10,6) are already covered by
the private tests. At (10,6) use the excess over three per group. -/
theorem hallTable (c : Private41.Checks) : LocalHall.GroupTable := by
  refine ⟨?_, fun h d => LocalHall.nine h d, ?_, fun h d => LocalHall.eleven h d⟩
  · intro F A W B h d
    have f := hallFamily h
    exact ⟨(Private41.baseLimits f).1 d, Private41.eight17 c f d⟩
  · intro F A W B h d
    have f := hallFamily h
    refine ⟨fun z => Int.le_trans (Private41.ten8_bound f d z) (by decide),
      LocalHall.ten_seven h d, ?_⟩
    intro z
    have := Private41.ten6 c.shapes f d z
    have b := Private41.three_budget A B
    rw [d] at b
    change Private41.budget A B ≤ 33
    omega

theorem hallFromPrivate (c : Private41.Checks) (G : Host) : Hall27 G :=
  LocalHall.hall_of_table (hallTable c) G

open Private41 in
theorem privateForty (checks : Private41.Checks) (k : K4Free G) (cap : Cap G)
    (w : Witness G Q) : Floor125.Private40 G Q := by
  let Y := outside Q
  intro c n good ok v _ _ safe
  have sub : ∀ y, Y y → outside Q y := fun _ e => e
  obtain ⟨W,j,p⟩ := packRoot k cap w sub ok safe
  have s := anchor_slots k cap w sub v
  refine ⟨j,count (gather (Q.adj v) (bareGroup G (Q.adj v) Y)),
    count (gather (Q.adj v) (markGroup G (Q.adj v) Y)),count (five G (Q.adj v) Y),
    count W,p.split,p.half,?_,fun _ => (p.prices _ s).1,p.table _ s (fun _ => checks)⟩
  have size : count (outside Q) + j = count W + reached G Q (outside Q) v := p.size
  omega

open PathRank

/-- Two prescribed edges on at most three vertices give a path. -/
theorem prescribedPath (crit : Failure.Critical H X) (few : count X ≤ 3) :
    ∃ x y z, H.adj x y ∧ H.adj y z ∧ ¬ H.adj x z ∧ x ≠ z ∧ X = pathSet x y z := by
  let K := cut H X
  have high : ∃ y, 1 < degree K y := by
    apply Classical.byContradiction
    intro no
    have d : Exterior41.total (fun y => (degree K y : Int)) ≤
        Exterior41.total (fun y => keep (X y) 1) := by
      apply Exterior41.total_le
      intro y
      by_cases hy : X y
      · have small : degree K y ≤ 1 := Nat.le_of_not_gt fun e => no ⟨y,e⟩
        rw [keep, if_pos hy]
        omega
      rw [keep, if_neg hy, isolated (Q := K) (v := y) (fun ⟨_,e⟩ => hy e.2.1)]
      exact Int.le_refl _
    rw [sum_degree,twice_edges,indicator] at d
    have t : 2 ≤ edges K := crit.prescribed_two
    omega
  obtain ⟨y,dy⟩ := high
  have pair : ∃ x z, K.adj y x ∧ K.adj y z ∧ x ≠ z := by
    apply Classical.byContradiction
    intro no
    by_cases hy : support K y
    · obtain ⟨x,hx⟩ := hy
      have le : degree K y ≤ count (fun i => i = x) :=
        count_mono (fun i hi => Classical.byContradiction (fun h => no ⟨i,x,hi,hx,h⟩))
      rw [count_singleton] at le
      omega
    · rw [isolated hy] at dy
      omega
  obtain ⟨x,z,xy,yz,ne⟩ := pair
  have xx : X x := xy.2.2
  have yy : X y := xy.2.1
  have zz : X z := yz.2.2
  have nx : x ≠ y := fun h => H.loopless y (h ▸ xy.1)
  have nz : y ≠ z := fun h => H.loopless z (h ▸ yz.1)
  have a : count (fun i => i = x) < count (fun i => i = x ∨ i = y) :=
    count_lt (fun _ e => .inl e) (.inr rfl) nx.symm
  have b : count (fun i => i = x ∨ i = y) < count (pathSet x y z) :=
    count_lt (fun _ e => e.imp_right Or.inl) (.inr (.inr rfl)) (fun e => e.elim ne.symm nz.symm)
  rw [count_singleton] at a
  refine ⟨x,y,z,H.symm xy.1,yz.1,fun e => crit.triangle x y z xx yy zz
    ⟨H.symm xy.1,yz.1,H.symm e⟩,ne,?_⟩
  have sub (i) (h : pathSet x y z i) : X i := by
    rcases h with rfl|rfl|rfl <;> assumption
  funext i
  apply propext
  refine ⟨fun hi => Classical.byContradiction fun out => ?_,sub i⟩
  have := count_lt sub hi out
  omega

/-- A failed prescription has a supported vertex outside the prescribed
positions, and each such pivot leaves at most nine positions up to order 18. -/
theorem smallBlue (p : ShortTables) (k : K4Free F) (ok : Colourable F)
    (n : order F ≤ 18) (tf : NoTriangle F X) (few : count X ≤ 3) : Blue F X := by
  apply Classical.byContradiction
  intro no
  obtain ⟨H,sub,crit⟩ := Failure.minimise_fixed k ok tf no
  have size : order H ≤ order F :=
    count_mono fun _ ⟨i,e⟩ => ⟨i,sub e⟩
  obtain ⟨x,y,z,xy,yz,xz,ne,rfl⟩ := prescribedPath crit few
  have pivot : ∃ w, support H w ∧ ¬ pathSet x y z w := by
    apply Classical.byContradiction
    intro none
    apply crit.bad
    refine ⟨fun _ _ => true, ⟨fun _ _ => rfl, ?_⟩, fun _ _ _ _ _ => rfl⟩
    intro i j l ij jl li _
    have inside (i) (s : support H i) : pathSet x y z i :=
      Classical.byContradiction fun o => none ⟨i,s,o⟩
    exact crit.triangle i j l (inside i ⟨j,ij⟩) (inside j ⟨l,jl⟩)
      (inside l ⟨i,li⟩) ⟨ij,jl,li⟩
  obtain ⟨w,hw,out⟩ := pivot
  have d := crit.eight ⟨hw,out⟩
  have := residual_size hw
  have place := p.pivots H x y z xy yz xz ne crit (by omega) w hw out d
    (by omega) (by omega) (residual_triangle crit w) (residual_test crit w)
  exact crit.bad (place.blue crit.four xy yz xz)

theorem remainderFromPivots (p : ShortTables) (k : K4Free Q) :
    Floor125.RemainderInput Q :=
  ⟨fun _ _ s ok n => smallBlue p (k.mono s) ok (by omega)⟩

end Erdos151.Order67.Master
