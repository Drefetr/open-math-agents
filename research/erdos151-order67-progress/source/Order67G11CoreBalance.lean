import Order67G11CoreCover
import Order67G11Deletion

/-! Double-count the ordered core edges whose second endpoint was
omitted by the first endpoint's choice of a maximum independent set. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {n s : Nat} {G Q : SimpleGraph (Fin n)} (core : Critical G Q)
  (X : ∀ v, SharedRoot G v s)

private theorem missed_exchange :
    (∑ v ∈ active Q, (Q.neighborFinset v \ (X v).I).card) =
      ∑ y ∈ active Q, ((active Q).filter fun v => Q.Adj v y ∧ y ∉ (X v).I).card := by
  have row (v : Fin n) :
      Q.neighborFinset v \ (X v).I =
        (active Q).filter fun y => Q.Adj v y ∧ y ∉ (X v).I := by
    ext y
    simp only [mem_sdiff,mem_neighborFinset,mem_filter]
    refine ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [← Q.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨v,(Q.mem_neighborFinset _ _).mpr h.1.symm⟩
  simp_rw [row,card_filter]
  exact sum_comm

include core in
private theorem missed_at (y : Fin n) :
    ((active Q).filter fun v => Q.Adj v y ∧ y ∉ (X v).I).card +
      received (fun x => (X x).I) y ≤ G.degree y - bareDegree G y := by
  let R := univ.filter fun v => y ∈ (X v).I
  let D := (active Q).filter fun v => Q.Adj v y ∧ y ∉ (X v).I
  have sub : R ⊆ markedNbrs G y := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,((X v).selected y (mem_filter.mp hv).2).symm⟩
  have small : D ⊆ markedNbrs G y \ R := by
    intro v hv
    obtain ⟨ad,skipped⟩ := (mem_filter.mp hv).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,core.sub ad.symm⟩,
      fun h => skipped (mem_filter.mp h).2⟩
  rw [original_partition G y,Nat.add_sub_cancel_left]
  exact (Nat.add_le_add_right (card_le_card small) R.card).trans_eq
    (card_sdiff_add_card_eq_card sub)

include core in
theorem Critical.balance_strong :
    0 ≤ ∑ v ∈ active Q,
      (Int.ofNat (G.degree v-bareDegree G v) - received (fun x => (X x).I) v -
        Int.ofNat (max 4 (8-(X v).I.card))) := by
  have per (v : Fin n) (hv : v ∈ active Q) :
      max 4 (8-(X v).I.card) ≤ (Q.neighborFinset v \ (X v).I).card := by
    apply max_le (core.unselected_ge_four hv (X v))
    have h := card_le_card (show Q.neighborFinset v ⊆
        (Q.neighborFinset v \ (X v).I) ∪ (X v).I by
      intro x hx
      by_cases hi : x ∈ (X v).I
      · exact mem_union_right _ hi
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hi⟩))
    rw [Q.card_neighborFinset_eq_degree] at h
    have := core.positive v hv
    have := card_union_le (Q.neighborFinset v \ (X v).I) (X v).I
    omega
  have demand := sum_le_sum per
  rw [missed_exchange X] at demand
  have supply := sum_le_sum (s := active Q) (fun y _ => missed_at core X y)
  rw [sum_add_distrib] at supply
  simp only [sum_sub_distrib,Int.ofNat_eq_natCast,← Nat.cast_sum]
  omega

include core in
theorem Critical.balance :
    0 ≤ ∑ v ∈ active Q, (Int.ofNat (G.degree v-bareDegree G v) + (X v).I.card -
      received (fun x => (X x).I) v - 8) := by
  refine (core.balance_strong X).trans (sum_le_sum ?_)
  intro v _
  simp only [Int.ofNat_eq_natCast]
  omega

include core in
theorem Critical.bonus (a b c : Nat) :
    (15 : Int)*a + b ≤ ∑ v ∈ active Q, ((a : Int) +
      (if 9 ≤ G.degree v-bareDegree G v then (b : Int) else 0) +
      (c : Int)*(Int.ofNat (G.degree v-bareDegree G v) + (X v).I.card -
        received (fun x => (X x).I) v - 8)) := by
  obtain ⟨v,hv,large⟩ := core.large
  have count : 1 ≤ ((active Q).filter fun y => 9 ≤ G.degree y-bareDegree G y).card :=
    card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,large.trans (core.degree_le v)⟩⟩
  have ha := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr core.order) (Int.natCast_nonneg a)
  have hb := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr count) (Int.natCast_nonneg b)
  have hc := mul_nonneg (Int.natCast_nonneg c) (core.balance X)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,← mul_sum]
  simpa only [Int.ofNat_eq_natCast,Nat.cast_ofNat,Nat.cast_one,one_mul,add_zero] using
    add_le_add (add_le_add ha hb) hc

include core in
theorem Critical.active_marked : ∀ v ∈ active Q, 8 ≤ (markedNbrs G v ∩ active Q).card := by
  intro v hv
  have h := core.positive v hv
  rw [← Q.card_neighborFinset_eq_degree] at h
  refine h.trans (card_le_card ?_)
  intro y hy
  have vy := (Q.mem_neighborFinset _ _).mp hy
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,core.sub vy⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rw [← Q.card_neighborFinset_eq_degree]
  exact card_pos.mpr ⟨v,(Q.mem_neighborFinset _ _).mpr vy.symm⟩

#print axioms Critical.active_marked
#print axioms Critical.balance_strong
#print axioms Critical.balance
#print axioms Critical.bonus
end Erdos151.Order67.G11Core
