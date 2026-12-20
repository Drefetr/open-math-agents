import order67_lean.master.Signing

namespace Erdos151.Order67.Master
open Reduction Exterior41
open scoped Classical
variable {G : Host} {x : V}

/-- A triangle-free marked link on at most four vertices is bipartite.
If a vertex has two neighbours, colour by its neighbourhood. Otherwise
orient each isolated edge by the ambient order. -/
theorem heavy_pure (k : K4Free G) (stop : NoSigning G)
    (small : degree (marked G) x ≤ 4) : degree G x = bareDegree G x := by
  let M := (marked G).adj x
  by_cases edge : ∃ i, M i
  case neg =>
    have : degree (marked G) x = 0 := count_empty fun i e => edge ⟨i,e⟩
    have := degree_split G x
    omega
  have uniq {y a b : V} (hy : M y) (ha : M a) (hb : M b)
      (ya : G.adj y a) (yb : G.adj y b) : a = b := by
    apply Classical.byContradiction
    intro ne
    apply sign_link stop edge (fun i => decide (G.adj y i))
    intro i j hi hj ij same
    have eq : G.adj y i ↔ G.adj y j := by simpa using same
    have ni : ¬ G.adj y i := fun yi => k x y i j hy.1 hi.1 hj.1 ⟨yi,ij,G.symm (eq.mp yi)⟩
    have nj : ¬ G.adj y j := fun yj => ni (eq.mpr yj)
    have iy : i ≠ y := fun e => nj (e ▸ ij)
    have jy : j ≠ y := fun e => ni (e ▸ G.symm ij)
    let A := fun t => M t ∧ t ≠ y
    let B := fun t => A t ∧ ¬ G.adj y t
    let C := fun t => M t ∧ G.adj y t
    have bc : count B + count C ≤ count A :=
      count_disjoint_le (fun _ h => h.1) (fun _ h => ⟨h.1,fun e => G.loopless y (e ▸ h.2)⟩)
        (fun _ p q => p.2 q.2)
    have la : count A < degree (marked G) x := count_lt (fun _ h => h.1) hy (fun h => h.2 rfl)
    have lb : count (fun t => t = i) < count B :=
      count_lt (fun _ e => e.symm ▸ (show B i from ⟨⟨hi,iy⟩,ni⟩))
        (show B j from ⟨⟨hj,jy⟩,nj⟩) (fun e => G.loopless i (e ▸ ij))
    have lc : count (fun t => t = a) < count C :=
      count_lt (fun _ e => e.symm ▸ (show C a from ⟨ha,ya⟩)) (show C b from ⟨hb,yb⟩) (Ne.symm ne)
    rw [count_singleton] at lb lc
    omega
  let col := fun i => decide (∃ j, M j ∧ G.adj i j ∧ i < j)
  have diff (i j : V) (hi : M i) (hj : M j) (ij : G.adj i j) (lt : i < j) : col i ≠ col j := by
    have pos : col i = true := decide_eq_true ⟨j,hj,ij,lt⟩
    intro eq
    obtain ⟨b,hb,jb,jlt⟩ := of_decide_eq_true (show col j = true from eq.symm.trans pos)
    have e := uniq hj hi hb (G.symm ij) jb
    exact (Nat.lt_asymm lt (e.symm ▸ jlt : j < i))
  apply False.elim
  apply sign_link stop edge col
  intro i j hi hj ij
  have ne : i ≠ j := fun e => G.loopless j (e ▸ ij)
  by_cases lt : i < j
  · exact diff i j hi hj ij lt
  exact Ne.symm (diff j i hj hi (G.symm ij)
    (Nat.lt_of_le_of_ne (Nat.le_of_not_gt lt) (fun e => ne (Fin.ext (Eq.symm e)))))

end Erdos151.Order67.Master
