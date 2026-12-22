import order67_lean.master.Path32

/-! In a light omitted pair, an induced six forces its adjacent position
to retain at least eight neighbours. In a triple no two adjacent positions
can both have induced degree five. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
open private degree_partition six_two from order67_lean.pathrank.Accounting
variable {G Q H : Host} {v u x y z : V}

private theorem adjacent_six (k : K4Free Q) (eight : MinEight Q) (diamond : LightDiamond Q)
    (vu : Q.adj v u) (vo : omitted Q H v) (uo : omitted Q H u)
    (dv : degree Q v = 8) (du : degree Q u = 8)
    (n : count (omitted Q H) = 2) (xy : H.adj x y)
    (qxy : Q.adj x y) (vy : Q.adj v y)
    (six : keptDegree Q H x = 6) : 8 ≤ keptDegree Q H y := by
  obtain ⟨dx,seen⟩ := six_two eight ⟨y,xy⟩ n six
  have uy : ¬ Q.adj u y :=
    fun e => k v u x y vu (seen v vo) vy ⟨seen u uo,qxy,Q.symm e⟩
  have hi : into Q (omitted Q H) y < count (omitted Q H) :=
    count_lt (fun _ e => e.1) uo (fun h => uy (Q.symm h.2))
  have lt : degree Q y ≠ 8 := by
    intro dy
    have eq := diamond v x u y dv dx du dy (seen v vo) vu vy (Q.symm (seen u uo)) qxy
    exact uo.2 (eq.symm ▸ (show support H y from ⟨_,H.symm xy⟩))
  have add := degree_partition Q H y
  have lo := eight y ⟨v,Q.symm vy⟩
  have sy : support H y := ⟨_,H.symm xy⟩
  rw [keptDegree,inside_degree sy]
  omega

theorem pair20 (k : K4Free Q) (eight : MinEight Q) (diamond : LightDiamond Q)
    (p : PathCore Q H v x y z) (vu : Q.adj v u) (du : degree Q u = 8)
    (uo : omitted Q H u) (n : count (omitted Q H) = 2) (h : omittedHeavy Q H = 0) :
    ((keptDegree Q H x : Int) = 6 → 8 ≤ (keptDegree Q H y : Int) ∧ 7 ≤ (keptDegree Q H z : Int)) ∧
    ((keptDegree Q H z : Int) = 6 → 8 ≤ (keptDegree Q H y : Int) ∧ 7 ≤ (keptDegree Q H x : Int)) ∧
    ((keptDegree Q H y : Int) = 6 → 8 ≤ (keptDegree Q H x : Int) ∧ 8 ≤ (keptDegree Q H z : Int)) := by
  have vo : omitted Q H v := ⟨⟨u,vu⟩,p.centre⟩
  have dv : degree Q v = 8 := by
    have := eight v vo.1
    by_cases hi : 9 ≤ degree Q v
    · have t : count (fun j => j = v) ≤ omittedHeavy Q H :=
        count_mono (fun _ eq => eq.symm ▸ (show omitted Q H v ∧ 9 ≤ degree Q v from ⟨vo,hi⟩))
      rw [count_singleton] at t
      omega
    omega
  have sx : support H x := ⟨_,p.xy⟩
  have sz : support H z := ⟨_,H.symm p.yz⟩
  have lo {i} (si : support H i) (vi : Q.adj v i) : 6 ≤ keptDegree Q H i := by
    have := degree_partition Q H i
    have : into Q (omitted Q H) i ≤ count (omitted Q H) := count_mono fun _ h => h.1
    have := eight i ⟨v,Q.symm vi⟩
    rw [keptDegree,inside_degree si]
    omega
  have d := pair_diamond eight diamond vu vo uo n h sx sz p.path.ne
  have next {i j} := adjacent_six (x := i) (y := j) k eight diamond vu vo uo dv du n
  refine ⟨fun s => ?_,fun s => ?_,fun s => ?_⟩
  · have := next p.xy p.path.xy p.path.vy (by omega)
    have := lo sz p.path.vz
    omega
  · have := next (H.symm p.yz) (Q.symm p.path.yz) p.path.vy (by omega)
    have := lo sx p.path.vx
    omega
  · have := next (H.symm p.xy) (Q.symm p.path.xy) p.path.vx (by omega)
    have := next p.yz p.path.yz p.path.vz (by omega)
    omega

theorem triple20 (k : K4Free Q) (eight : MinEight Q)
    (p : PathCore Q H v x y z) (vu : Q.adj v u)
    (uo : omitted Q H u) (n : count (omitted Q H) = 3)
    (mid : (keptDegree Q H y : Int) = 5) :
    6 ≤ (keptDegree Q H x : Int) ∧ 6 ≤ (keptDegree Q H z : Int) := by
  have see {i} (si : support H i) (vi : Q.adj v i) (five : (keptDegree Q H i : Int) < 6) :
      Q.adj u i := by
    have := eight i ⟨v,Q.symm vi⟩
    have := degree_partition Q H i
    rw [keptDegree,inside_degree si] at five
    apply Classical.byContradiction
    intro no
    have : into Q (omitted Q H) i < count (omitted Q H) :=
      count_lt (fun _ h => h.1) uo (fun h => no (Q.symm h.2))
    omega
  have uy := see ⟨_,p.yz⟩ p.path.vy (by omega)
  refine ⟨Int.le_of_not_gt fun h => ?_,Int.le_of_not_gt fun h => ?_⟩
  · exact k v u x y vu p.path.vx p.path.vy
      ⟨see ⟨_,p.xy⟩ p.path.vx h,p.path.xy,Q.symm uy⟩
  · exact k v u y z vu p.path.vy p.path.vz
      ⟨uy,p.path.yz,Q.symm (see ⟨_,H.symm p.yz⟩ p.path.vz h)⟩

theorem add_middle20 (p : PathCore Q H v x y z) (n : count (omitted Q H) = 10)
    (drop : ∀ T, (∀ i, T i → support Q i) → count T = 11 → 24 ≤ removal Q T) :
    24 ≤ loss Q H + 2 * (keptDegree Q H y : Int) - 8 := by
  let T := fun i => omitted Q H i ∨ i = y
  have sy : support H y := ⟨_,p.yz⟩
  have no : ¬ omitted Q H y := fun a => a.2 sy
  have ty : T y := .inr rfl
  obtain ⟨size,del⟩ := ComparisonFloors.erase_identity ty Q
  have eq : ComparisonFloors.without T y = omitted Q H := by
    funext i
    exact propext ⟨fun h => h.1.resolve_right h.2,fun h => ⟨.inl h,fun e => no (e ▸ h)⟩⟩
  rw [eq] at size del
  have part : into Q T y = into Q (omitted Q H) y :=
    Nat.le_antisymm (count_mono fun _ h => ⟨h.1.resolve_right (fun e =>
      Q.loopless y (e ▸ h.2)),h.2⟩) (count_mono fun _ h => ⟨.inl h.1,h.2⟩)
  rw [part,mass_eq,mass_eq] at del
  have sum : Exterior41.total (fun i => keep (T i) (2*(degree Q i:Int)-8)) =
      Exterior41.total (fun i => keep (omitted Q H i) (2*(degree Q i:Int)-8)) +
      (2*(degree Q y:Int)-8) := by
    have sing := total_keep (fun i => i = y) (2*(degree Q y:Int)-8)
    rw [count_singleton] at sing
    change _ = 1 * _ at sing
    rw [Int.one_mul] at sing
    conv => rhs; rhs; rw [← sing]
    rw [← total_add]
    apply total_congr
    intro i
    by_cases h : i = y
    · subst i; simp [keep,ty,no]
    simp [keep,h,T]
  have bound := drop T (fun _ h => h.elim And.left (fun e => e.symm ▸
      (show support Q y from ⟨_,p.path.yz⟩))) (by omega)
  have := degree_partition Q H y
  rw [← removal_loss,keptDegree,inside_degree sy]
  unfold removal at bound ⊢
  omega

end Erdos151.Order67.Master
