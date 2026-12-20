import order67_lean.hall27.EightDensity
import order67_lean.hall27.Nine

/-! A lower bound independent of the two-triple calculation at eight
anchors. A degree-four vertex has at most two neighbours of degree four.
At the 38-edge boundary the nine such vertices induce a 2-regular graph. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

namespace Eight

variable {F : Host} {W : Set67} {v : V}

/-- Three degree-four neighbours would have disjoint masks on the
twelve non-neighbours, contradicting the nine-anchor calculation. -/
theorem at_most_two (tf : ∀ i j k, ¬ Tri F i j k) (a : SmallAlpha F W 5)
    (size : count W = 17) (fv : fours F W v) : into F (fours F W) v ≤ 2 := by
  apply Classical.byContradiction
  intro high
  let D := remSet F W v
  have sizeD : count D = 12 := by
    have t := rem_count (F := F) fv.1
    rw [size,fv.2] at t
    change count (remSet F W v) = 12
    omega
  obtain ⟨T,sub,n⟩ := select (P := L F (fours F W) v) (k := 3)
    (show 3 ≤ into F (fours F W) v by omega)
  apply NineData.impossible (F := F) (W := D) (T := T)
  refine ⟨tf,rem_small (r := 4) fv.1 a,?_,n,?_,by omega⟩
  · intro C U ct ud ind no
    exact union_cap a (fun _ e => (sub _ (ct _ e)).1.1) (fun _ p => (ud _ p).1)
      (fun _ e p => (ud _ p).2.2 (sub _ (ct _ e)).2)
      (fun i j p q e => tf v i j ⟨(sub i (ct i p)).2,e,F.symm (sub j (ct j q)).2⟩) ind no
  · rintro ⟨y,dy,repeatHit⟩
    obtain ⟨i,ti,yi⟩ := NineData.elem (R := L F T y) (show 1 ≤ into F T y by omega)
    obtain ⟨j,tj,yj,ij⟩ : ∃ j, T j ∧ F.adj y j ∧ i ≠ j := by
      apply Classical.byContradiction
      intro no
      have l : into F T y ≤ count (fun j => j = i) :=
        count_mono (fun j e => Classical.byContradiction
          fun ne => no ⟨j,e.1,e.2,Ne.symm ne⟩)
      rw [count_singleton] at l
      omega
    have fi := (sub i ti).1
    have fj := (sub j tj).1
    have core := pair_base tf a size fv.1 fi fj (sub i ti).2 (sub j tj).2 ij
    have wj : remSet F W i j :=
      ⟨fj.1,ij.symm,fun e => tf v i j ⟨(sub i ti).2,e,F.symm (sub j tj).2⟩⟩
    have p := rem_count (F := F) fi.1
    have q := rem_count (F := F) wj
    rw [fi.2,size] at p
    rw [core] at q
    have sep : into F (remSet F W i) j + into F (L F W i) j ≤ into F W j :=
      far_neighbors F W i j
    rw [fj.2] at sep
    have eq := one (A := L F (L F W i) j) (x := v) (y := y)
      (show into F (L F W i) j ≤ 1 by omega)
      ⟨⟨fv.1,F.symm (sub i ti).2⟩,F.symm (sub j tj).2⟩
      ⟨⟨dy.1,F.symm yi⟩,F.symm yj⟩
    exact dy.2.1 eq.symm

theorem density_local (tf : ∀ i j k, ¬ Tri F i j k) (a : SmallAlpha F W 5)
    (size : count W = 17) (fv : fours F W v) :
    80 ≤ twice (cut F W) + 2*(into F (fours F W) v : Int) := by
  have lower : (count (L F W v) : Int)*5 ≤ mass F (L F W v) W +
      (into F (fours F W) v : Int) := by
    unfold into mass
    rw [← total_keep,← indicator,← total_add]
    apply total_le
    intro i
    by_cases wi : W i
    · have := degree17 tf a size wi
      by_cases e : F.adj v i
      · simp only [keep,L,fours,wi,e,true_and,and_true,if_true]
        split <;> omega
      · simp [keep,L,e]
    · simp [keep,L,fours,wi]
  rw [show count (L F W v) = 4 from fv.2] at lower
  have n := rem_count (F := F) fv.1
  rw [size,fv.2] at n
  have cut := rem_edges tf W v
  have d := density12 tf (rem_small (r := 4) fv.1 a) (by omega)
  omega

end Eight

theorem density76 {F : Host} {W : Set67} (tf : ∀ i j k, ¬ Tri F i j k)
    (a : SmallAlpha F W 5) (size : count W = 17) :
    76 ≤ twice (cut F W) ∧
    (twice (cut F W) = 76 → count (fours F W) = 9 ∧
      ∀ v, fours F W v → into F (fours F W) v = 2) := by
  have total := Eight.fours_count (W := W) (fun _ w => Eight.degree17 tf a size w)
    (fun i wi => (alpha_step (r := 4) (n := 13) tf (alpha_four tf) a i wi).2)
  rw [size] at total
  constructor
  · by_cases many : 1 ≤ count (fours F W)
    · obtain ⟨v,fv⟩ := NineData.elem many
      have := Eight.at_most_two tf a size fv
      have := Eight.density_local tf a size fv
      omega
    · omega
  · intro e
    refine ⟨by omega,?_⟩
    intro v fv
    have := Eight.at_most_two tf a size fv
    have := Eight.density_local tf a size fv
    omega

theorem narrow_star {F : Host} {W : Set67} {v u a : V}
    (h : FourStar F W v u a) (bad : ¬ 80 ≤ twice (cut F W)) :
    (edges (cut F W) = 38 ∧ count (fours F W) = 9 ∧
      ∀ i, fours F W i → into F (fours F W) i = 2) ∨
    (edges (cut F W) = 39 ∧ count (fours F W) = 7 ∧
      ∀ i, fours F W i → 1 ≤ into F (fours F W) i ∧ into F (fours F W) i ≤ 2) := by
  have floor := density76 h.tf h.alpha h.size
  have total := Eight.fours_count h.lo h.hi
  rw [h.size] at total
  have eq := twice_edges (cut F W)
  by_cases b : twice (cut F W) = 76
  · exact .inl ⟨by omega,floor.2 b⟩
  · exact .inr ⟨by omega,by omega,fun i fi =>
      ⟨h.meet i fi,Eight.at_most_two h.tf h.alpha h.size fi⟩⟩

end Erdos151.Order67.LocalHall
