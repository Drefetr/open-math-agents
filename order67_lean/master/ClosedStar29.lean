import order67_lean.master.FullStar29

/-! At order 29 the union can contain twenty vertices. Equality in
the five-contact estimate then forces degree four at every deficient
vertex. The common degree and omission counts exclude this case too. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank
open scoped Classical
open private out_sub from order67_lean.master.StarCore20
open private small_sizes from order67_lean.master.OmitLoss
variable {Q : Host} {x : V} {K : V → Host} {S : Set67}

private theorem closed_count29 (a : Local) (k : K4Free Q) (m : Minimal Q) (n : order Q = 29)
    (d : degree Q x = 8) (hi : edges (cut Q (PathRank.residual Q x)) ≤ 70)
    (cost : edges (cut Q (PathRank.residual Q x)) + mass Q (Q.adj x) (PathRank.residual Q x) ≤ 110)
    (sr : ∀ y, S y → PathRank.residual Q x y) (deg : ∀ y, S y → 4 ≤ into Q S y)
    (data : ∀ i, Q.adj x i → Sub (K i) (cut Q S) ∧
      Failure.Critical (K i) (prescribed Q x i) ∧ 65 ≤ edges (K i)) : False := by
  let A := Q.adj x
  let R := PathRank.residual Q x
  let T := diff R S
  have sx : support Q x := WitnessCore.support_iff_degree_pos.mpr (by omega)
  have le : Sub (cut Q S) (cut Q R) := fun i j e => ⟨e.1,sr i e.2.1,sr j e.2.2⟩
  have es := le_edges le
  have lim : edges (cut Q S) ≤ 70 := Int.le_trans es hi
  have contacts : (count A : Int)*4 ≤ mass Q A S := by
    rw [← total_keep]
    apply total_le
    intro i
    by_cases e : A i
    · obtain ⟨sub,r,_⟩ := data i e
      have b := le_edges sub
      have price := width22 k m (order20_path a k) i (sub.trans (le.trans (out_sub e)))
        r (fun _ h => h.1) (by omega)
      have h : count (Failure.inside (K i) (prescribed Q x i)) ≤ into Q S i := by
        apply count_mono
        rintro y ⟨⟨z,h⟩,t⟩
        exact ⟨(sub h).2.1,t.1⟩
      rw [keep,if_pos e,keep,if_pos e]
      omega
    simp [keep,e]
  have charged : (count T : Int)*8 ≤ mass Q T A + mass Q T R := by
    rw [← total_keep,mass,mass,← total_add]
    apply total_le
    intro i
    by_cases p : T i
    · have l := WitnessCore.minimum_degree k m p.1.1
      have u : degree Q i = into Q A i + into Q R i := outside_partition p.1
      simp only [keep,if_pos p]
      omega
    simp [keep,p]
  have positive : (count T : Int) ≤ mass Q T R := by
    rw [← indicator]
    apply total_le
    intro y
    by_cases t : T y
    · simpa [keep,t] using Int.ofNat_le.mpr (outside_pos m t.1)
    simp [keep,t]
  have lost : mass Q T R ≤ 2*(edges (cut Q R) - edges (cut Q S)) := (part_cost Q sr).1
  have card : count S + count T = count R := part_count sr
  have add : mass Q R A = mass Q S A + mass Q T A := part_mass Q sr A
  rw [mass_symm Q R A,mass_symm Q S A] at add
  obtain ⟨i,xi⟩ := sx
  have paid := Int.le_trans (data i xi).2.2 (le_edges (data i xi).1)
  have full := residual_size (show support Q x from ⟨i,xi⟩)
  change count A = 8 at d
  unfold degree at full
  have thin : count (deficient Q S) ≤ 2 := by
    by_cases lower : edges (cut Q S) ≤ 69
    · exact (thin_bound k m d sr deg lower data).1
    have z : mass Q T A + mass Q T R ≥ (count T : Int)*8 := charged
    have size : count S = 20 := by
      unfold R A at *
      omega
    have fee : mass Q (Q.adj x) S ≤ 40 := by
      unfold R A at *
      omega
    exact thin_count k m d deg (by omega) data
      (full_tight29 m d sr size deg (by omega) fee data)
  have bill : (count S : Int)*8 - (count (deficient Q S) : Int)*4 ≤ 2 * edges (cut Q S) := by
    rw [← mass_eq,← total_keep,← total_keep,← total_sub]
    apply total_le
    intro y
    by_cases s : S y
    · have := deg y s
      simp only [keep,deficient,s,true_and,if_true]
      split <;> omega
    simp [keep,s,deficient]
  unfold R A at *
  omega

theorem closed_star29 (a : Local) (k : K4Free Q) (m : Minimal Q) (n : order Q = 29)
    (d : degree Q x = 8) (sz : ∀ i, Q.adj x i → count (prescribed Q x i) ≤ 9)
    (fail : ∀ i, Q.adj x i → ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x i))
    (hi : edges (cut Q (PathRank.residual Q x)) ≤ 70)
    (cost : edges (cut Q (PathRank.residual Q x)) + mass Q (Q.adj x) (PathRank.residual Q x) ≤ 110) :
    False := by
  let R := PathRank.residual Q x
  have pick (i : V) : ∃ K, Q.adj x i → common Q x i K ∧ 65 ≤ edges K := by
    by_cases e : Q.adj x i
    · have tf : NoTriangle (cut Q R) (prescribed Q x i) :=
        fun b c u h j q t => k i b c u h.1 j.1 q.1 (t.mono (cut_sub ..))
      obtain ⟨K,u,r⟩ := Failure.minimise_fixed (k.mono (cut_sub Q R))
        ((unrestricted m e).mono (out_sub e)) tf (fail i e)
      have p := Failure.prescription a.positions a.stars r.four r.colour r.triangle (sz i e) r.bad
      rw [twice_edges] at p
      exact ⟨K,fun _ => ⟨⟨u,r⟩,by omega⟩⟩
    exact ⟨Q,fun h => (e h).elim⟩
  let K := fun i => Classical.choose (pick i)
  have spec (i : V) (e : Q.adj x i) : common Q x i (K i) ∧ 65 ≤ edges (K i) :=
    Classical.choose_spec (pick i) e
  let S := fun y => ∃ i, Q.adj x i ∧ support (K i) y
  have res : ∀ y, S y → R y := by
    rintro y ⟨i,e,z,h⟩
    exact ((spec i e).1.1 h).2.1
  have sub (i) (e : Q.adj x i) : Sub (K i) (cut Q S) :=
    fun b c t => ⟨((spec i e).1.1 t).1,⟨i,e,c,t⟩,⟨i,e,b,(K i).symm t⟩⟩
  refine closed_count29 (K := K) a k m n d hi cost res ?_
    (fun i e => ⟨sub i e,(spec i e).1.2,(spec i e).2⟩)
  rintro y ⟨i,e,s⟩
  rw [← inside_degree (G := Q) (show S y from ⟨i,e,s⟩)]
  exact Nat.le_trans (four (spec i e).1.2 y s) (degree_mono (sub i e) y)

theorem eight_balance29 (cov : CatalogueCover Q) (d : degree Q x = 8) (hi : edges Q ≤ 128) :
    edges (cut Q (PathRank.residual Q x)) + mass Q (Q.adj x) (PathRank.residual Q x) ≤ 110 := by
  have sx : support Q x := WitnessCore.support_iff_degree_pos.mpr (by omega)
  obtain ⟨g,hg,_,_,c,_⟩ := cov x sx (by omega)
  have low := List.all_eq_true.mp small_sizes g hg
  rw [omitTest,Bool.and_eq_true,decide_eq_true_eq,c.ordered_transfer] at low
  have pay := star_budget Q x
  rw [twice_edges] at pay
  omega

end Erdos151.Order67.Master.SmallStar
