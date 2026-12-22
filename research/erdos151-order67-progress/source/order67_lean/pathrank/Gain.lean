import order67_lean.pathrank.Rank

/-! Small path links can be priced analytically. Only an endpoint of
degree five and a middle of degree four need improvement over Mantel.
A link pivot with three neighbours would give a forbidden cut. -/

namespace Erdos151.Order67.PathRank
open Reduction Exterior41
open scoped Classical

variable {Q H : Host} {v x y z w t : V}

private theorem pair_size {S : Set67} {i j : V} (a : S i) (b : S j) (ne : i ≠ j) :
    2 ≤ count S := by
  have s := count_disjoint_le (U := S) (S := fun u => u = i) (T := fun u => u = j)
    (fun _ e => e.symm ▸ a) (fun _ e => e.symm ▸ b)
    (fun _ e f => ne (e.symm.trans f))
  rw [count_singleton,count_singleton] at s
  exact s

/-- Partition the link into the neighbours of t and their complement.
With ≥3 neighbours the complement has size at most two, and includes t,
which sees none of it. Thus both classes are independent. In the four-link
case the complement is a singleton. Independence of the prescribed positions
forces those positions into one class in that case too. -/
theorem PathCore.spoke_cap (p : PathCore Q H v x y z) (k : K4Free Q)
    (hw : pathSet x y z w) (wt : H.adj w t)
    (small : degree H w = 4 ∨
      (degree H w = 5 ∧ degree (cut H (pathSet x y z)) w = 1)) :
    into H (H.adj w) t ≤ 2 := by
  apply Nat.le_of_not_gt
  intro big
  let X := pathSet x y z
  let A := fun i => H.adj w i ∧ H.adj t i
  let B := fun i => H.adj w i ∧ ¬ H.adj t i
  let P := ∃ i, A i ∧ X i
  have ta : B t := ⟨wt,H.loopless _⟩
  have sum : count A + count B ≤ degree H w :=
    count_disjoint_le (fun _ e => e.1) (fun _ e => e.1) (fun _ a b => b.2 a.2)
  change 2 < count A at big
  have fixed (i : V) (wi : H.adj w i) (hi : X i) : H.adj t i ↔ P := by
    refine ⟨fun ti => ⟨i,⟨wi,ti⟩,hi⟩,?_⟩
    rintro ⟨j,⟨wj,tj⟩,hj⟩
    apply Classical.byContradiction
    intro ti
    have ij : i ≠ j := fun eq => ti (eq.symm ▸ tj)
    rcases small with four | ⟨_,one⟩
    · have it : i ≠ t := by
        rintro rfl
        have spoke : ∀ a, X a → Q.adj v a := by
          rintro a (rfl|rfl|rfl)
          · exact p.path.vx
          · exact p.path.vy
          · exact p.path.vz
        exact k v w i j (spoke w hw) (spoke i hi) (spoke j hj)
          ⟨p.subQ wi,p.subQ tj,p.subQ (H.symm wj)⟩
      have := pair_size (S := B) ⟨wi,ti⟩ ta it
      omega
    · have h : 2 ≤ degree (cut H (pathSet x y z)) w :=
        pair_size (S := (cut H (pathSet x y z)).adj w) ⟨wi,hw,hi⟩ ⟨wj,hw,hj⟩ ij
      omega
  apply p.no_cut hw (fun i => decide (H.adj t i ↔ P))
      (fun i wi hi => decide_eq_true (fixed i wi hi))
  intro i j wi wj ij same
  have e : H.adj t i ↔ H.adj t j := by
    have eq : (H.adj t i ↔ P) ↔ (H.adj t j ↔ P) := decide_eq_decide.mp same
    by_cases h : P
    · simpa [h] using eq
    simp [h] at eq
    exact ⟨fun a => Classical.byContradiction fun b => (eq.mpr b) a,
      fun b => Classical.byContradiction fun a => (eq.mp a) b⟩
  have ti : ¬ H.adj t i := fun a =>
    (k.mono p.subQ) w t i j wt wi wj ⟨a,ij,H.symm (e.mp a)⟩
  have tj := mt e.mpr ti
  have it : i ≠ t := fun h => tj (h ▸ ij)
  have jt : j ≠ t := fun h => ti (h ▸ H.symm ij)
  let C := fun a => B a ∧ a ≠ t
  have n := pair_size (S := C) ⟨⟨wi,ti⟩,it⟩ ⟨⟨wj,tj⟩,jt⟩
    (fun h => H.loopless _ (h ▸ ij))
  have lt : count C < count B := count_lt (fun _ h => h.1) ta (fun h => h.2 rfl)
  omega

private theorem max_fee_two (a b : Nat) (sm : a ≤ 2) : tenPrice a b ≤ 77 := by
  unfold tenPrice
  split <;> omega

private theorem small_cost {X : Set67} (hw : X w)
    (cap : ∀ t, H.adj w t → into H (H.adj w) t ≤ 2) :
    pathCost H X w ≤ 104 * (degree H w : Int) -
      79 * ((degree H w : Int) - degree (cut H X) w) := by
  have links : linkPairs H w ≤ (degree H w : Int) * 2 := by
    rw [link_into,← neighbours_const]
    exact neighbours_le fun t e => Int.ofNat_le.mpr (cap t e)
  have sum : neighbours H (fun i => keep (X i) 77) w =
      (degree (cut H X) w : Int) * 77 := by
    unfold neighbours degree
    rw [← total_keep]
    apply total_congr
    intro i
    change keep (H.adj w i) (keep (X i) 77) = keep (H.adj w i ∧ X w ∧ X i) 77
    by_cases h : H.adj w i <;> simp [keep,h,hw]
  have bd : neighbours H (fun i => keep (X i) 77 + (-77)) w ≤ tenAdjustment H X w := by
    apply neighbours_le
    intro i e
    have a : ¬ outsideLight H X w := fun h => h.1 hw
    by_cases b : X i
    · have c : ¬ outsideLight H X i := fun h => h.1 b
      simp [keep,b,tenSigned,a,c]
    · have : tenFee H X w i ≤ 77 := max_fee_two _ _ (cap i e)
      by_cases c : outsideLight H X i <;> simp [keep,b,tenSigned,a,c] <;> omega
  rw [neighbours_add,neighbours_const,sum] at bd
  unfold pathCost
  omega

theorem PathCore.gain_bound (p : PathCore Q H v x y z) (k : K4Free Q)
    (hw : pathSet x y z w) :
    pathCost H (pathSet x y z) w ≤
      gain (degree H w) (degree (cut H (pathSet x y z)) w) := by
  have hi : degree (cut H (pathSet x y z)) w ≤ 2 := by
    obtain ⟨a,b,c⟩ := p.cut_degrees
    rcases hw with rfl | rfl | rfl <;> omega
  unfold gain
  split
  · have bound := small_cost hw (H := H) (fun _ e => p.spoke_cap k hw e (.inl (by omega)))
    omega
  split
  · have bound := small_cost hw (H := H)
      (fun _ e => p.spoke_cap k hw e (.inr ⟨by omega,by omega⟩))
    omega
  exact basicPathCost (k.mono p.subQ) hw

theorem PathCore.gains (p : PathCore Q H v x y z) (k : K4Free Q) :
    pathCost H (pathSet x y z) x ≤ gain (degree H x) 1 ∧
    pathCost H (pathSet x y z) y ≤ gain (degree H y) 2 ∧
    pathCost H (pathSet x y z) z ≤ gain (degree H z) 1 := by
  obtain ⟨a,b,c⟩ := p.cut_degrees
  exact ⟨by simpa only [a,Int.natCast_one] using p.gain_bound k (w := x) (.inl rfl),
    by simpa [b] using p.gain_bound k (w := y) (.inr (.inl rfl)),
    by simpa only [c,Int.natCast_one] using p.gain_bound k (w := z) (.inr (.inr rfl))⟩

#print axioms PathCore.spoke_cap
#print axioms PathCore.gains

end Erdos151.Order67.PathRank
