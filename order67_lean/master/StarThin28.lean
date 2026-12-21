import order67_lean.master.StarDouble28

/-! Each deficient vertex is missing from at least three starts,
whereas a start cannot omit two vertices from the union. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank
open scoped Classical
open private miss_one from order67_lean.master.StarUnion20
open private lose_one from order67_lean.master.StarUnion22
open private WitnessCore.path_of_no_split WitnessCore.three from order67_lean.witness.SmallLink
variable {Q : Host} {x : V} {S : Set67} {K : V → Host}

private theorem three_missing (m : Minimal Q) (sx : support Q x)
    (U : Set67) (ind : ∀ i j, Q.adj x i → Q.adj x j → U i → U j → ¬ Q.adj i j) :
    3 ≤ count (fun i => Q.adj x i ∧ ¬ U i) := by
  by_contra h
  have loc : ∀ ⦃i j⦄, Q.adj x i → Q.adj x j → Q.adj i j → decide (U i) = decide (U j) →
      (Q.adj x i ∧ ¬ U i) ∧ (Q.adj x j ∧ ¬ U j) := by
    intro i j xi xj e eq
    have he : U i ↔ U j := by simpa using eq
    have no : ¬ U i := fun u => ind i j xi xj u (he.mp u) e
    exact ⟨⟨xi,no⟩,xj,mt he.mpr no⟩
  obtain ⟨i,j,r,a,b,c,ji,jr,ne⟩ := WitnessCore.path_of_no_split
    (R := fun i => Q.adj x i ∧ ¬ U i) (WitnessCore.no_split m sx)
    (by omega) (fun i => decide (U i)) loc
  have ij : i ≠ j := fun h => Q.loopless j (h ▸ ji)
  have neq : j ≠ r := fun h => Q.loopless r (h ▸ jr)
  have := (WitnessCore.three (R := fun i => Q.adj x i ∧ ¬ U i) a b c ij ne neq).1
  omega

def deficient (Q : Host) (S : Set67) : Set67 :=
  fun y => S y ∧ into Q S y < 8

theorem thin_count (k : K4Free Q) (m : Minimal Q) (d : degree Q x = 8)
    (deg : ∀ y, S y → 4 ≤ into Q S y) (hi : edges (cut Q S) ≤ 71)
    (data : ∀ i, Q.adj x i → Sub (K i) (cut Q S) ∧
      Failure.Critical (K i) (prescribed Q x i) ∧ 65 ≤ edges (K i))
    (tight : ∀ y, deficient Q S y → degree (cut Q S) y ≤ 4) :
    count (deficient Q S) ≤ 2 := by
  have sx : support Q x := WitnessCore.support_iff_degree_pos.mpr (by omega)
  have independent (y : V) (h : deficient Q S y) (i j : V)
      (a : Q.adj x i) (b : Q.adj x j) (s : support (K i) y) (t : support (K j) y) :
      ¬ Q.adj i j := by
    intro e
    obtain ⟨si,ci,_⟩ := data i a
    obtain ⟨sj,cj,_⟩ := data j b
    have yi : Q.adj i y := by
      by_contra no
      have := ci.eight (v := y) ⟨s,fun q => no q.1⟩
      have := degree_mono si y
      have := (tight y h)
      omega
    have yj : Q.adj j y := by
      by_contra no
      have := cj.eight (v := y) ⟨t,fun q => no q.1⟩
      have := degree_mono sj y
      have := (tight y h)
      omega
    exact separate_four (k.mono (cut_sub Q S)) (tight y h) si sj ci cj s t
      (fun r u yr yu ir iu ru => k i y r u yi ir.1 iu.1 ⟨yr.1,ru.1,Q.symm yu.1⟩)
      (fun r u yr yu jr ju ru => k j y r u yj jr.1 ju.1 ⟨yr.1,ru.1,Q.symm yu.1⟩)
      (fun r yr ir jr => k y i j r (Q.symm yi) (Q.symm yj) yr.1 ⟨e,jr.1,Q.symm ir.1⟩)
  let T := fun y i => deficient Q S y ∧ Q.adj x i ∧ ¬ support (K i) y
  have left (y : V) : keep (deficient Q S y) 3 ≤ Exterior41.total (fun i => keep (T y i) 1) := by
    rw [indicator]
    by_cases h : deficient Q S y
    · have := three_missing m sx (fun i => support (K i) y) (independent y h)
      simpa [T,keep,h] using Int.ofNat_le.mpr this
    simp [keep,h]
  have right (i : V) : Exterior41.total (fun y => keep (T y i) 1) ≤ keep (Q.adj x i) 1 := by
    rw [indicator]
    by_cases pos : ∃ y, T y i
    · obtain ⟨y,hy,e,no⟩ := pos
      obtain ⟨sub,_,lo⟩ := data i e
      have le : count (fun z => T z i) ≤ count (fun z => z = y) := by
        refine count_mono fun z hz => ?_
        by_contra ne
        have := (miss_one (miss_one sub hy.1 no).1 ⟨hz.1.1,ne⟩ hz.2.2).2
        have := shrink hy.1 Q
        have := lose_one Q S y z
        have := deg y hy.1
        have := deg z hz.1.1
        omega
      rw [count_singleton] at le
      simpa [keep,e] using Int.ofNat_le.mpr le
    rw [count_empty (fun y h => pos ⟨y,h⟩),keep]
    split <;> simp
  have a := total_le left
  have b := total_le right
  rw [total_keep,transpose] at a
  rw [indicator] at b
  unfold degree at d
  omega

theorem thin_bound (k : K4Free Q) (m : Minimal Q) (d : degree Q x = 8)
    (res : ∀ y, S y → PathRank.residual Q x y)
    (deg : ∀ y, S y → 4 ≤ into Q S y) (hi : edges (cut Q S) ≤ 69)
    (data : ∀ i, Q.adj x i → Sub (K i) (cut Q S) ∧
      Failure.Critical (K i) (prescribed Q x i) ∧ 65 ≤ edges (K i)) :
    count (deficient Q S) ≤ 2 ∧ (count (deficient Q S) = 0 ∨ edges (cut Q S) = 69) := by
  have sx : support Q x := WitnessCore.support_iff_degree_pos.mpr (by omega)
  have tight (y : V) (h : deficient Q S y) :
      degree (cut Q S) y ≤ 4 ∧ edges (cut Q S) = 69 := by
    obtain ⟨i,xi,no⟩ := incomparable m sx (res y h.1).2.1.symm
    obtain ⟨sub,r,lo⟩ := data i xi
    have abs : ¬ support (K i) y := by
      intro s
      have := r.eight (v := y) ⟨s,fun q => no (Q.symm q.1)⟩
      have b := degree_mono sub y
      rw [inside_degree (G := Q) h.1] at b
      exact Nat.not_lt_of_ge (Nat.le_trans this b) h.2
    have := (miss_one sub h.1 abs).2
    have := deg y h.1
    rw [inside_degree (G := Q) h.1]
    omega
  refine ⟨thin_count k m d deg (by omega) data (fun y h => (tight y h).1),?_⟩
  by_cases nil : ∃ y, deficient Q S y
  · obtain ⟨y,h⟩ := nil
    exact .inr (tight y h).2
  exact .inl (count_empty fun _ h => nil ⟨_,h⟩)

end Erdos151.Order67.Master.SmallStar
