import General93Witness
import General94Profile
import GeneralCap14ActiveRank

/-!
# Adding the three link inequalities on a witness of order 23

An ordered edge in a link and its root form an ordered triangle.
Interchanging the first two positions cancels the typed triangle terms.
The rank lower bound is taken on the witness itself.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q : SimpleGraph (Fin n)}

private theorem typed_neighbours (Q : SimpleGraph (Fin n))
    (p : Fin n → Prop) [DecidablePred p] (x : Fin n) :
    ((sites Q).filter p).filter (Q.Adj x) = (Q.neighborFinset x).filter p := by
  rw [← site_neighbors]
  ext y
  simp only [mem_filter]
  tauto

/-- The third vertex is adjacent to both of the interchanged positions. -/
private theorem typed_triangle_swap (Q : SimpleGraph (Fin n)) (A B C : Finset (Fin n)) :
    (∑ x ∈ A, cutMass Q (B.filter (Q.Adj x)) (C.filter (Q.Adj x))) =
      ∑ y ∈ B, cutMass Q (A.filter (Q.Adj y)) (C.filter (Q.Adj y)) := by
  unfold cutMass
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  by_cases e : Q.Adj x y
  · rw [if_pos e, if_pos e.symm, into_card, into_card]
    have eq : (C.filter (Q.Adj x)).filter (Q.Adj y) =
        (C.filter (Q.Adj y)).filter (Q.Adj x) := by
      ext z
      simp only [mem_filter]
      tauto
    rw [eq]
  · rw [if_neg e, if_neg (show ¬ Q.Adj y x from fun h => e h.symm)]

private theorem link_rank_lower (k : Q.CliqueFree 4) (m : Minimal Q) :
    6 * (Q.edgeFinset.card : ℤ) ≤ ∑ x ∈ sites Q, mass Q (Q.neighborFinset x) := by
  have core := DirectBand.critical_of_witness k (self_witness_of_minimal m)
  obtain ⟨r, le, tot⟩ := Order67.G11Core.Excess.score_total core
  have eq : sites Q = Order67.G11Core.active Q := by
    ext x
    simp [sites, Order67.G11Core.active, Q.degree_pos_iff_mem_support, Q.mem_support]
  have row (x : Fin n) (_ : x ∈ sites Q) :
      mass Q (Q.neighborFinset x) = (Order67.G11Core.Excess.score Q x : ℤ) := by
    unfold mass Order67.G11Core.Excess.score Order67.G11Core.Excess.cd
    rw [Nat.cast_sum]
    exact sum_congr rfl (fun y _ => into_card Q _ y)
  rw [sum_congr rfl row, ← Nat.cast_sum, eq, tot]
  omega

private theorem split_link_sites (k : Q.CliqueFree 4) (m : Minimal Q)
    (top : ∀ x ∈ sites Q, Q.degree x ≤ 10) (f : Fin n → ℤ) :
    (∑ x ∈ sites Q, f x) = (∑ x ∈ lights Q (sites Q), f x) +
      (∑ x ∈ (sites Q).filter (fun y => Q.degree y = 9), f x) +
      (∑ x ∈ large Q (sites Q), f x) := by
  unfold lights large
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have := minimum k m hx
  have := top x hx
  split_ifs <;> omega

/-- No support of order 23 with at most 106 edges and maximum degree ten
can satisfy the three local link bounds simultaneously. The internal
ten-edge count is ordered, hence its coefficient is fifteen. -/
theorem sum_links_93 {R : SimpleGraph (Fin 67)} (k : R.CliqueFree 4) (m : Minimal R)
    (q : order R = 23) (top : ∀ i ∈ sites R, R.degree i ≤ 10)
    (small : R.edgeFinset.card ≤ 106)
    (eight : ∀ i ∈ sites R, R.degree i = 8 →
      let H := R.neighborFinset i
      mass R H + 54 ≤ 2*cutMass R (H.filter (fun y => R.degree y = 9)) (large R H) +
        15*mass R (large R H))
    (nine : ∀ i ∈ sites R, R.degree i = 9 →
      let H := R.neighborFinset i
      mass R H + 2*cutMass R (lights R H) (large R H) ≤ 12 + 4*((large R H).card : ℤ))
    (ten : ∀ i ∈ sites R, R.degree i = 10 →
      let H := R.neighborFinset i
      mass R H + 4*((H.filter (fun y => R.degree y = 9)).card : ℤ) +
        15*cutMass R (lights R H) (large R H) ≤ 80) : False := by
  let L := lights R (sites R)
  let N := (sites R).filter fun i => R.degree i = 9
  let T := large R (sites R)
  let H (x : Fin 67) := R.neighborFinset x
  let l (x) := lights R (H x)
  let b (x) := (H x).filter fun i => R.degree i = 9
  let t (x) := large R (H x)
  have nt : (∑ x ∈ L, cutMass R (b x) (t x)) = ∑ x ∈ N, cutMass R (l x) (t x) := by
    have h := typed_triangle_swap R L N T
    dsimp only [L, N, T, lights, large] at h
    simp_rw [typed_neighbours] at h
    exact h
  have tt : (∑ x ∈ L, mass R (t x)) = ∑ x ∈ T, cutMass R (l x) (t x) := by
    have h := typed_triangle_swap R L T T
    dsimp only [L, T, lights, large] at h
    simp_rw [typed_neighbours] at h
    exact h
  have cross : (∑ x ∈ N, ((t x).card : ℤ)) = ∑ x ∈ T, ((b x).card : ℤ) := by
    have h := cross_comm R N T
    dsimp only [N, T, large, cutMass] at h
    simp_rw [into_card, typed_neighbours] at h
    exact h
  have d8 (x) (hx : x ∈ L) : R.degree x = 8 := (mem_filter.mp hx).2
  have d9 (x) (hx : x ∈ N) : R.degree x = 9 := (mem_filter.mp hx).2
  have d10 (x) (hx : x ∈ T) : R.degree x = 10 :=
    le_antisymm (top x (mem_filter.mp hx).1) (mem_filter.mp hx).2
  have li (x) (hx : x ∈ L) :
      mass R (H x) + 54 ≤ 2*cutMass R (b x) (t x) + 15*mass R (t x) :=
    eight x (mem_filter.mp hx).1 (d8 x hx)
  have ni (x) (hx : x ∈ N) :
      mass R (H x) + 2*cutMass R (l x) (t x) ≤ 12 + 4*((t x).card : ℤ) :=
    nine x (mem_filter.mp hx).1 (d9 x hx)
  have ti (x) (hx : x ∈ T) :
      mass R (H x) + 4*((b x).card : ℤ) + 15*cutMass R (l x) (t x) ≤ 80 :=
    ten x (mem_filter.mp hx).1 (d10 x hx)
  have e8 := sum_le_sum li
  have e9 := sum_le_sum ni
  have e10 := sum_le_sum ti
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at e8 e9 e10
  rw [nt, tt] at e8
  rw [cross] at e9
  have rank := link_rank_lower k m
  rw [split_link_sites k m top (fun x => mass R (R.neighborFinset x))] at rank
  have total : 6*(R.edgeFinset.card : ℤ) + 54*(L.card : ℤ) ≤
      12*(N.card : ℤ) + 80*(T.card : ℤ) := by
    linarith only [rank, e8, e9, e10]
  have count := split_link_sites k m top (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, sites_card, q] at count
  change ((23 : ℕ) : ℤ) = (L.card : ℤ) + (N.card : ℤ) + (T.card : ℤ) at count
  have degrees := split_link_sites k m top (fun x => (R.degree x : ℤ))
  rw [← Nat.cast_sum, sum_sites, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    sum_congr rfl d8, sum_congr rfl d9, sum_congr rfl d10] at degrees
  simp only [sum_const, smul_eq_mul] at degrees
  change ((2*R.edgeFinset.card : ℕ) : ℤ) =
    ((L.card*8 : ℕ) : ℤ) + ((N.card*9 : ℕ) : ℤ) + ((T.card*10 : ℕ) : ℤ) at degrees
  have lower : 1794 ≤ 63*N.card + 128*T.card := by omega
  have upper : 63*N.card + 128*T.card ≤ 1792 := by omega
  omega

end
end Erdos151.GeneralLower.Order27
