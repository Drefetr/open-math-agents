import Order67G11CoreEightHigh

/-! Apply the two finite inequalities to the very same physical links
and degree partition used in the triangle charge sums. -/
namespace Erdos151.Order67.G11Core.Eight
open Finset SimpleGraph Excess Six
open scoped Classical
variable {m n : Nat} {G Q : SimpleGraph (Fin n)} {v : Fin n}

theorem at_light (cov : Coverage 8) (core : Critical G Q) (clean : NoDiamond Q)
    (hv : Q.degree v = 8) :
    2 * score Q v + (∑ h ∈ active Q, paid Q h v) ≤
      34 + (∑ h ∈ active Q, fee Q h v) := by
  have av : v ∈ active Q := mem_filter.mpr ⟨mem_univ _,by omega⟩
  obtain ⟨ch,get⟩ := verified_chart core av hv (by decide) cov
  have lv : mark Q v = false := by simp [mark,hv]
  let H := tags ch
  let A := adj ch
  have low (i) (hi : H i = false) : Q.degree (ch.f i) = 8 := by
    have := core.positive _ (active_of_adj (ch.adj i))
    have nh : ¬ 9 ≤ Q.degree (ch.f i) := of_decide_eq_false hi
    omega
  have sparse : sparseAt A H = true := by
    apply List.all_eq_true.mpr
    intro i _
    by_cases h : H i = true
    · simp [h]
    have hi := low i (Bool.eq_false_iff.mpr h)
    apply Bool.or_eq_true_iff.mpr
    right
    apply decide_eq_true
    rw [count_eq]
    refine card_le_one.mpr ?_
    intro j hj k hk
    obtain ⟨ij,jh⟩ := Bool.and_eq_true_iff.mp (mem_filter.mp hj).2
    obtain ⟨ik,kh⟩ := Bool.and_eq_true_iff.mp (mem_filter.mp hk).2
    have lj := low j (by simpa using jh)
    have lk := low k (by simpa using kh)
    by_contra ne
    exact clean hv hi lj lk (ch.adj i) (ch.adj j) (ch.adj k)
      (of_decide_eq_true ij) (of_decide_eq_true ik) (fun e => ne (ch.inj e))

  have localCap : ((List.finRange 8).all fun i => H i || decide (deg A i ≤ 3)) = true := by
    refine List.all_eq_true.mpr fun i _ => Bool.or_eq_true_iff.mpr ?_
    by_cases h : H i = true
    · exact .inl h
    exact .inr (decide_eq_true ((ch.degree i).trans_le
      (lowcap core (ch.adj i) hv (Bool.eq_false_iff.mpr h))))
  obtain ⟨s,hs,p⟩ := bits H
  have cert := List.all_eq_true.mp get s (List.mem_range.mpr hs)
  change short A (fun i => s.testBit i.val) = true at cert
  rw [p,short,sparse,localCap,Bool.not_true,Bool.false_or,Bool.false_or,decide_eq_true_eq] at cert
  rw [← paid_low ch lv,← fee_low ch lv,← ch.total]
  exact cert

theorem fee_cap (A : Net m) (H : Fin m → Bool) : fees A H ≤ 4 * count H := by
  rw [fees,← List.sum_toFinset _ (List.nodup_finRange m),List.toFinset_finRange,count_eq,
    mul_comm,← smul_eq_mul,← sum_const, sum_filter]
  apply sum_le_sum
  intro i _
  unfold weight
  split_ifs <;> decide

theorem at_nine (cov : Coverage 9) (core : Critical G Q) (hv : Q.degree v = 9) :
    2 * score Q v + (∑ x ∈ active Q, fee Q v x) ≤
      88 + (∑ x ∈ active Q, paid Q v x) := by
  have av : v ∈ active Q := mem_filter.mpr ⟨mem_univ _,by omega⟩
  obtain ⟨ch,get⟩ := verified_chart core av hv le_rfl cov
  have high : mark Q v = true := by simp [mark,hv]
  let H := tags ch
  let A := adj ch
  have localCap : ((List.finRange 9).all fun i => H i || decide (deg A i ≤ 4)) = true := by
    refine List.all_eq_true.mpr fun i _ => Bool.or_eq_true_iff.mpr ?_
    by_cases h : H i = true
    · exact .inl h
    exact .inr (decide_eq_true ((ch.degree i).trans_le
      (cap core (ch.adj i) (Bool.eq_false_iff.mpr h))))
  obtain ⟨s,hs,p⟩ := bits H
  have cert := List.all_eq_true.mp get s (List.mem_range.mpr hs)
  change tall A (fun i => s.testBit i.val) = true at cert
  rw [p] at cert
  simp only [tall,localCap,Bool.not_true,Bool.or_false,Bool.or_eq_true,decide_eq_true_eq] at cert
  rw [← fee_high ch high,← ch.total]
  rcases cert with u|u
  · exact (Nat.add_le_add_left (fee_cap A (fun i => !(H i))) _).trans
      (u.trans (Nat.le_add_right _ _))
  · exact u.trans (Nat.add_le_add_left (paid_high ch high) _)

#print axioms at_light
#print axioms at_nine
end Erdos151.Order67.G11Core.Eight
