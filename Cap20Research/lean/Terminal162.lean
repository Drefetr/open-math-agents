import Comparison20
import LoadLedger

/-!
Expose the terminal comparison degrees and their two groups on exactly
the remainder of the adaptive route. Z is the negative of the deficiency
in cert.py, so its sum is nonnegative.
-/
namespace Erdos151.Cap20
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralAllowance Erdos151.Adaptive
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {G : SimpleGraph (Fin 162)} {F : Finset (Fin 162)} {k : ℕ} {p a U : ℤ}

def Z (k d : ℕ) : ℤ :=
  ((162-1-k:ℕ):ℤ)*d - 2*((d:ℤ)*d + flo19 (162-1-k-d-1))

structure Terminal162 (G : SimpleGraph (Fin 162)) (F : Finset (Fin 162))
    (k : ℕ) (p a U : ℤ) (z : Bool → Fin 162 → ℕ) : Prop where
  degree : ∀ i y, z i y ≤ 20
  deficiency : 0 ≤ ∑ i : Bool, ∑ y ∈ F, Z k (z i y)
  total : (∑ i : Bool, ∑ y ∈ F, (z i y : ℤ)) = graphWidth G - p - 2*a
  inactive : (∑ i : Bool, ∑ y ∈ univ \ activeSet G, (z i y : ℤ)) =
    loadOn G univ (univ \ activeSet G) - U
  inactive_card : (univ \ activeSet G).card = 162 - supportSize G
  active_card : (F ∩ activeSet G).card = supportSize G - (k+1)
  inside : univ \ activeSet G ⊆ F
  size : F.card = 162-1-k

private theorem side_degrees {H : SimpleGraph (Fin 162)}
    (sz : F.card = 162-1-k) (tf : H.CliqueFree 3)
    (sub : ∀ ⦃x y⦄, H.Adj x y → x ∈ F ∧ y ∈ F)
    (cap : ∀ A : Finset (Fin 162), A ⊆ F → H.IsIndepSet A → A.card ≤ 20) :
    (∀ y, graphDegree H y ≤ 20) ∧
    (0 ≤ ∑ y ∈ F, Z k (graphDegree H y)) ∧
    (∑ y ∈ F, (graphDegree H y : ℤ)) = 2*graphEdgeCount H := by
  let m := 162-1-k
  let fee (x : Fin 162) := (graphDegree H x : ℤ)*graphDegree H x + flo19 (m-graphDegree H x-1)
  have closed (d : ℕ) (_ : d ≤ 20) (_ : d < m) :
      ComparisonEdgeFloor (N := 162) 19 (m-d-1) (flo19 (m-d-1)) := floor19 _
  have degree : (∑ y ∈ F, (graphDegree H y : ℤ)) = 2*graphEdgeCount H := by
    rw [← supported_mass sub]
    exact sum_congr rfl fun y _ => (supported_degree sub y).symm
  refine ⟨?_,?_,degree⟩
  · intro y
    by_cases hy : y ∈ F
    · exact (comparison_closed_charge (b := fun d => flo19 (m-d-1))
        sz tf sub cap hy closed).1
    have off : ∀ v, ¬ H.Adj y v := fun _ e => hy (sub e).1
    simp [graphDegree,off]
  · have bound : (∑ x ∈ F, fee x) ≤ (m : ℤ)*graphEdgeCount H := by
      simpa only [zero_mul, mul_zero, zero_add, add_zero] using
        comparison_supporting_line_with_bonus (slope := 0) (intercept := 0)
          (b := fun d => flo19 (m-d-1)) sz tf sub cap closed fee
          (fun x _ _ _ => by simp only [fee,zero_mul, zero_add, le_refl])
    change 0 ≤ ∑ y ∈ F, ((m:ℤ)*graphDegree H y - 2*fee y)
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, degree]
    linarith only [bound]

theorem terminal162 (h4 : G.CliqueFree 4) (cap : graphCap G 20)
    (ledger : Ledger 20 20 16 G F k p a U) :
    ∃ z : Bool → Fin 162 → ℕ, Terminal162 G F k p a U z := by
  obtain ⟨c,ok⟩ := ledger.good
  have w := ledger.walk
  have sz : F.card = 162-1-k := by have := (accounting w).1; omega
  have inside : univ \ activeSet G ⊆ F := by
    intro y hy
    by_contra miss
    exact (mem_sdiff.mp hy).2 (walk_erased_sub w (mem_sdiff.mpr ⟨mem_univ _,miss⟩))
  have data (i : Bool) := side_degrees sz (side_triangleFree (untrimmed ok) i)
    (fun {_ _} e => e.2) (side_cap_of (untrimmed ok) i cap)
  have both (f : Bool → ℤ) : (∑ i, f i) = f false + f true := by
    rw [Fintype.sum_bool,add_comm]
  refine ⟨fun i => graphDegree (side (untrimmed ok) i),
    fun i => (data i).1, ?_, ?_, ?_, ?_, ?_, inside, sz⟩
  · exact sum_nonneg fun i _ => (data i).2.1
  · rw [both, (data false).2.2, (data true).2.2, raw_terminal_width w ok]
    omega
  · have load := walk_inactive_load w ok
    rw [both, ← ledger.bill, load]
    omega
  · rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    rfl
  · have := (walk_bare_mass h4 w).1
    omega

#print axioms terminal162
end
end Erdos151.Cap20
