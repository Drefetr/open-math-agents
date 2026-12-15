import Order67G11PoolData
import Order67G11LivePool

/-! Count the incidences with high marked degree twice. This pays for
the excess at an unavailable vertex on both sides, which improves the
choice count even when the total excess of the graph is large. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph
open scoped Classical

variable {n : Nat} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))

noncomputable def densePool : Finset (Fin n) := live G R \ lightPool G R

theorem mem_dense {x : Fin n} :
    x ∈ densePool G R ↔ x ∈ live G R ∧ 9 ≤ G.degree x - bareDegree G x := by
  by_cases hx : x ∈ live G R <;> simp [densePool,lightPool,hx]
  omega

theorem pool_mass_eq : poolMass G = 8 * (densePool G univ).card + poolExcess G := by
  have card : 8 * (densePool G univ).card =
      ∑ v ∈ live G univ, (if v ∈ densePool G univ then 8 else 0) := by
    have sub : densePool G univ ⊆ live G univ := sdiff_subset
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,smul_eq_mul,mul_comm]
  unfold poolMass poolExcess
  rw [card,← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  simp only [mem_dense,hv,true_and]
  split <;> omega

theorem offers_cancellation (hd : ∀ x, G.degree x ≤ 13) :
    7 * (live G R).card ≤ 8 * (densePool G univ).card + 12 * (offers G R 2).card := by
  let L := live G R
  let H := densePool G R
  let A := offers G R 2
  have hH : H ⊆ L := sdiff_subset
  have hA : A ⊆ L := filter_subset _ _
  have sub : H ⊆ densePool G univ := by
    intro x hx
    obtain ⟨hy,high⟩ := (mem_dense G R).mp hx
    exact (mem_dense G _).mpr ⟨live_mono G (subset_univ _) hy,high⟩
  have one (v : Fin n) (hv : v ∈ L) :
      7 + (if v ∈ H then insideMarked G L v else 0) ≤
      insideMarked G H v + (if v ∈ H then 8 else 0) + (if v ∈ A then 12 else 0) := by
    have lo : 8 ≤ insideMarked G L v := live_degree hv
    have hi := insideMarked_mono G (subset_univ L) v
    rw [insideMarked_univ] at hi
    have upper := hd v
    by_cases a : v ∈ A
    · rw [if_pos a]
      split <;> omega
    have low : ¬ 2 ≤ insideMarked G (lightPool G R) v :=
      fun h => a (mem_filter.mpr ⟨hv,h⟩)
    have eq : insideMarked G H v + insideMarked G (lightPool G R) v =
        insideMarked G L v := insideMarked_sdiff G L (show lightPool G R ⊆ L from filter_subset _ _) v
    rw [if_neg a]
    split <;> omega
  have all := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr hH,filter_mem_eq_inter,inter_eq_right.mpr hA,
    insideMarked_cross G H L,sum_const,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at all
  have := card_le_card sub
  change 7 * L.card ≤ 8 * (densePool G univ).card + 12 * A.card
  omega

theorem poolCount_mono {t t' u E r : Nat} (ht : t ≤ t') :
    poolCount r t u E ≤ poolCount r t' u E := by
  unfold poolCount
  split <;> omega

theorem poolCount_le (hd : ∀ x, G.degree x ≤ 13) {r : Nat} (hr : r = 0 ∨ r = 2) :
    poolCount r (live G R).card (densePool G univ).card (poolExcess G) ≤
      (offers G R r).card := by
  rcases hr with rfl|rfl
  · simpa [poolCount,unavailable] using offers_many G R 0 (by decide)
  have paid := offers_many G R 2 (by decide)
  rw [pool_mass_eq,unavailable,if_neg (by decide : 2 ≠ 0)] at paid
  have := offers_cancellation G R hd
  rw [poolCount,if_neg (by decide : 2 ≠ 0)]
  omega

#print axioms pool_mass_eq
#print axioms offers_cancellation
#print axioms poolCount_le
end Erdos151.Order67.G11Core
