import Order67ThirteenHighTwelveCoherentTripleFibresDivisible
import Order67BarePacking

/-! At most two ring/exterior nonbare edges force all twelve unique triangles exterior. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical
variable {B : SimpleGraph (Fin 17)}

theorem twelve_unique_triangles_no_mixed_of_cross_budget
    (Y N : Finset (Fin 17)) (hY : Y.card = 12) (hDis : Disjoint Y N)
    (f : Fin 17 → Finset (Fin 17))
    (hTri : ∀ y ∈ Y, B.IsNClique 3 (f y) ∧ y ∈ f y)
    (hUnique : ∀ y ∈ Y, ∀ T : Finset (Fin 17), B.IsNClique 3 T → y ∈ T → T = f y)
    (hCover : ∀ y ∈ Y, f y ⊆ Y ∪ N)
    (hCross : (∑ y ∈ Y, (N.filter fun n => B.Adj y n ∧ ¬ Bare B y n).card) ≤ 2) :
    ∀ y ∈ Y, f y ⊆ Y := by
  let A := Y.filter fun y => ¬ f y ⊆ Y
  let Q := Y.filter fun y => 0 < (N.filter fun n => B.Adj y n ∧ ¬ Bare B y n).card
  have hASub : A ⊆ Q := by
    intro y hyA
    have hyY := (mem_filter.mp hyA).1
    have hNot := (mem_filter.mp hyA).2
    have hNotSub : ∃ n ∈ f y, n ∉ Y := by
      by_contra hn
      apply hNot
      intro n hnT
      by_contra hnY
      exact hn ⟨n,hnT,hnY⟩
    obtain ⟨n,hnT,hnY⟩ := hNotSub
    have hnN : n ∈ N := by
      rcases mem_union.mp (hCover y hyY hnT) with hnY' | hnN
      · exact (hnY hnY').elim
      · exact hnN
    have hyT := (hTri y hyY).2
    have hClique := (hTri y hyY).1.1
    have hCard := (hTri y hyY).1.2
    have hyn : y ≠ n := fun heq => hnY (heq ▸ hyY)
    have hnEr : n ∈ (f y).erase y := mem_erase.mpr ⟨hyn.symm,hnT⟩
    have hRemain : (((f y).erase y).erase n).card = 1 := by
      rw [card_erase_of_mem hnEr,card_erase_of_mem hyT,hCard]
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (((f y).erase y).erase n).card by omega)
    have htNeN := (mem_erase.mp ht).1
    have htEr := (mem_erase.mp ht).2
    have htNeY := (mem_erase.mp htEr).1
    have htT := (mem_erase.mp htEr).2
    have hynAdj : B.Adj y n := hClique hyT hnT hyn
    have htn : B.Adj t n := hClique htT hnT htNeN
    have hty : B.Adj t y := hClique htT hyT htNeY
    have hNotBare : ¬ Bare B y n := fun hh => hh.2 ⟨t,hty,htn⟩
    have hp : 0 < (N.filter fun n => B.Adj y n ∧ ¬ Bare B y n).card :=
      card_pos.mpr ⟨n,mem_filter.mpr ⟨hnN,hynAdj,hNotBare⟩⟩
    exact mem_filter.mpr ⟨hyY,hp⟩
  have hQsum : Q.card ≤ ∑ y ∈ Y, (N.filter fun n => B.Adj y n ∧ ¬ Bare B y n).card := by
    have hh := sum_le_sum (s := Q) (f := fun _ => 1) (fun y hy => (mem_filter.mp hy).2)
    simp only [sum_const,smul_eq_mul,mul_one] at hh
    exact hh.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  have hA2 : A.card ≤ 2 := by have hh := card_le_card hASub; omega
  have hCoh (x : Fin 17) (hx : x ∈ Y) (y : Fin 17) (hy : y ∈ f x) (hyY : y ∈ Y) : f y = f x :=
    (hUnique y hyY (f x) (hTri x hx).1 hy).symm
  exact twelve_coherent_triples_no_at_most_two_mixed_vertices Y hY f
    (fun y hy => (hTri y hy).2) (fun y hy => (hTri y hy).1.2) hCoh hA2

#print axioms twelve_unique_triangles_no_mixed_of_cross_budget
end Erdos151.Order67.AfterIsolation
