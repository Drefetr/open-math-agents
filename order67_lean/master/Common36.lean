import order67_lean.master.RootZero36

/-! At two active hits, at most 29 live vertices and 130 induced
marks survive. A different witness omitting each vertex would force
minimum degree nine on all 29 vertices. -/
namespace Erdos151.Order67.Master.Spend36
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)
open scoped Classical
variable {G : Host} {P : Set67} {x : V}

private theorem common (f : Facts G) (fl : WitnessCore.OrderFloor G 28)
    (bad : ¬ Colourable (inherited G P))
    (small : count (live G P) ≤ 29) (thin : twice (inherited G (live G P)) ≤ 260) :
    ∃ v, live G P v ∧ Colourable (inherited G (erase P v)) := by
  apply Classical.byContradiction
  intro no
  let L := live G P
  let D := inherited G L
  have all (v) (hv : L v) :
      ∃ Q, Witness G Q ∧ WitnessCore.Supported Q (erase L v) := by
    have n : ¬ Colourable (inherited G (erase P v)) := fun good => no ⟨v,hv,good⟩
    obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp n
    exact ⟨Q,w,fun i t => ⟨⟨Q,w,fun i t => (s i t).1,t⟩,(s i t).2⟩⟩
  have eq : count L = 29 := by
    obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
    obtain ⟨v,t⟩ := WitnessCore.support_nonempty w.2
    have hv : L v := ⟨Q,w,s,t⟩
    obtain ⟨R,u,b⟩ := all v hv
    have le : order R ≤ count (erase L v) := count_mono b
    have : 28 ≤ order R := fl R u
    have := size_step hv
    change count L ≤ 29 at small
    omega
  have nine (i) (hi : L i) : 9 ≤ degree D i := by
    obtain ⟨M,m,s,v,iv⟩ := (show live G P i from hi)
    have hv : L v := ⟨M,m,s,i,M.symm iv⟩
    obtain ⟨Q,w,u⟩ := all v hv
    have t : support Q i := by
      apply Classical.byContradiction
      intro absent
      have lt : order Q < count (erase L v) :=
        count_lt u (show erase L v i from ⟨hi,fun e => M.loopless _ (e ▸ iv)⟩) absent
      have : 28 ≤ order Q := fl Q w
      have := size_step hv
      omega
    have sub : Sub Q D := WitnessCore.sub_inherited_iff.mpr ⟨w.1,fun j b => (u j b).1⟩
    have lt : degree Q i < degree D i :=
      count_lt (fun _ h => sub h) (show D.adj i v from ⟨m.1 iv,hi,hv⟩)
        (fun e => (u v ⟨i,Q.symm e⟩).2 rfl)
    have := minimum f.free w i t
    omega
  have cost : (count L : Int)*9 ≤ twice D := by
    rw [← total_keep,← sum_degree]
    apply Exterior41.total_le
    intro i
    by_cases a : L i
    · rw [keep,if_pos a]
      exact Int.ofNat_le.mpr (nine i a)
    simp [keep,a]
  change twice D ≤ 260 at thin
  rw [eq] at cost
  omega

theorem common_hit (f : Facts G) (p : Exterior G) (fl : WitnessCore.OrderFloor G 28)
    (hi : exc (J G) ≤ 44) (hit : 2 ≤ Selection.r G x)
    (bad : ¬ Colourable (inherited G (highExterior G x))) :
    ∃ v, live G (highExterior G x) v ∧
      Colourable (inherited G (erase (highExterior G x) v)) := by
  let A := fun i => active G i ∧ Reduction.Bare G x i
  let S := fun i => ¬ A i
  let L := live G (highExterior G x)
  have big : 2 ≤ count A := hit
  have sub (i) (b : L i) : S i := fun a => (WitnessCore.live_subset b).2.2 a.2.1
  have small : count L + count A ≤ supportSize G :=
    count_disjoint_le (fun _ ⟨_,w,_,s⟩ => WitnessCore.support_sub_active w s) (fun _ a => a.1) sub
  rw [p.size] at small
  apply common f fl bad (by change count L ≤ 29; omega)
  have low : (count A : Int)*8 ≤ Exterior41.total
      (fun i => keep (¬ S i) (degree (marked G) i : Int)) := by
    rw [← total_keep]
    apply Exterior41.total_le
    intro i
    by_cases a : A i
    · have := minJ f.free i a.1
      rw [p.exactMarks] at this
      simp only [keep,S,a,if_true,not_true_eq_false,not_false_eq_true]
      omega
    simp [keep,S,a]
  have ind (i j) (a : ¬ S i) (b : ¬ S j) : ¬ (marked G).adj i j := by
    have ai : A i := Classical.byContradiction a
    have aj : A j := Classical.byContradiction b
    exact fun e => ai.2.2 ⟨j,G.symm aj.2.1,G.symm e.1⟩
  have loss := independent_edge_loss ind
  have upper := twice_mono (Q := inherited G L) (G := cut (marked G) S)
    (fun i j e => ⟨e.1,sub i e.2.1,sub j e.2.2⟩)
  unfold exc at hi
  rw [orderJ f.free,p.size,p.exactMarks,twice_edges] at hi
  rw [twice_edges (cut _ _)] at upper
  change twice (inherited G L) ≤ 260
  omega

end Erdos151.Order67.Master.Spend36
