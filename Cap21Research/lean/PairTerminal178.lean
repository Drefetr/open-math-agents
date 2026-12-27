import PairFit178
import GroupPrice21

/-! Pair the two terminal degrees at the same surviving vertex. The
    inactive sum uses a separate, one-sided bound on each of the two sides. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap19 (Bounds)
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section
open Erdos151.GeneralAllowance

private theorem sideDegrees {n : ℕ} {F : Finset (Fin n)} {k : ℕ} {H : SimpleGraph (Fin n)}
    (sz : F.card = 179-1-k) (tf : H.CliqueFree 3)
    (sub : ∀ ⦃x y⦄, H.Adj x y → x ∈ F ∧ y ∈ F)
    (cap : ∀ A : Finset (Fin n), A ⊆ F → H.IsIndepSet A → A.card ≤ 21) :
    (∀ y, graphDegree H y ≤ 21) ∧
    (0 ≤ ∑ y ∈ F, Z k (graphDegree H y)) ∧
    (∑ y ∈ F, (graphDegree H y : ℤ)) = 2*graphEdgeCount H := by
  let m := 179-1-k
  let fee (x : Fin n) := (graphDegree H x : ℤ)*graphDegree H x + flo20 (m-graphDegree H x-1)
  have closed (d : ℕ) (_ : d ≤ 21) (_ : d < m) :
      ComparisonEdgeFloor (N := n) 20 (m-d-1) (flo20 (m-d-1)) := floor20 _
  have degree : (∑ y ∈ F, (graphDegree H y : ℤ)) = 2*graphEdgeCount H := by
    rw [← supported_mass sub]
    exact sum_congr rfl fun y _ => (supported_degree sub y).symm
  refine ⟨?_,?_,degree⟩
  · intro y
    by_cases hy : y ∈ F
    · exact (comparison_closed_charge (b := fun d => flo20 (m-d-1))
        sz tf sub cap hy closed).1
    have off : ∀ v, ¬ H.Adj y v := fun _ e => hy (sub e).1
    simp [graphDegree,off]
  · have bound : (∑ x ∈ F, fee x) ≤ (m : ℤ)*graphEdgeCount H := by
      simpa only [zero_mul, mul_zero, zero_add, add_zero] using
        comparison_supporting_line_with_bonus (slope := 0) (intercept := 0)
          (b := fun d => flo20 (m-d-1)) sz tf sub cap closed fee
          (fun x _ _ _ => by simp only [fee,zero_mul, zero_add, le_refl])
    change 0 ≤ ∑ y ∈ F, ((m:ℤ)*graphDegree H y - 2*fee y)
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, degree]
    linarith only [bound]

variable {G : SimpleGraph (Fin 178)} {T : Finset (Fin 178)} {z : Fin 178}
  {D : Fin 178 → Finset (Fin 178)} {k : ℕ} {p a U m : ℤ}
  {d : Direction} {l : Bounds}

set_option maxHeartbeats 1800000 in
theorem terminal (s : Series 21 20 16 G T z D univ k p)
    (L : Ledger 21 20 16 G (T.erase z) k p a U) (cap : graphCap G 21) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (fit : Fits d (supportSize G) k m l) :
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) ≤
      2*((178-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ liveSet G univ, d.cost (cutRow G y)) +
      (d.penalty:ℤ)*(Trial.record G T z D
        (fun i => graphDegree (side (untrimmed good) i))).seven.bare := by
  let F := T.erase z
  let I := univ \ activeSet G
  let S := F ∩ activeSet G
  let v := fun i => graphDegree (side (untrimmed good) i)
  have sz : F.card = 179-1-(k+1) := by
    have := (accounting L.walk).1
    unfold F
    omega
  have data (i : Bool) := sideDegrees sz (side_triangleFree (untrimmed good) i)
    (fun {_ _} e => e.2) (side_cap_of (untrimmed good) i cap)
  have degree (i : Bool) (y) : v i y ≤ 21 := (data i).1 y
  have inside : I ⊆ F := s.inactiveRemain
  have split : I ∪ S = F := by
    ext y
    by_cases hy : y ∈ activeSet G
    · simp [I,S,hy]
    · have keep := inside (mem_sdiff.mpr ⟨mem_univ y,hy⟩)
      simp [I,S,hy,keep]
  have apart : Disjoint I S := disjoint_left.mpr fun _ i u => (mem_sdiff.mp i).2 (mem_inter.mp u).2
  have combine (f : Fin 178 → ℤ) : ∑ y ∈ F, f y = (∑ y ∈ I, f y) + ∑ y ∈ S, f y := by
    rw [← sum_union apart, split]
  have mass : (∑ y ∈ F, (v false y : ℤ)) + (∑ y ∈ F, (v true y : ℤ)) =
      graphWidth G - p - 2*a := by
    unfold v
    rw [(data false).2.2,(data true).2.2,raw_terminal_width L.walk good]
    omega
  have load : (∑ y ∈ I, (v false y : ℤ)) + (∑ y ∈ I, (v true y : ℤ)) =
      loadOn G univ (univ \ activeSet G)-U := by
    unfold v I
    rw [← L.bill,walk_inactive_load L.walk good]
    omega
  have positive (i : Bool) : 0 ≤ (d.b.z:ℤ) * ∑ y ∈ F, Z (k+1) (v i y) :=
    mul_nonneg (Int.natCast_nonneg _) (data i).2.1
  have idle (i : Bool) := sum_le_sum (s := I) fun y _ => fit.idle (v i y) (degree i y)
  have tagged := sum_le_sum (s := S) fun y hy => by
    have ready := Trial.ready s good
    obtain ⟨keep,onSet⟩ := mem_inter.mp hy
    obtain ⟨ne,mem⟩ := mem_erase.mp keep
    have on := (row_live179 G y).mpr (by rw [root_live]; exact onSet)
    have w := (ready.survivorBounds y (fun h => (mem_sdiff.mp h).2 mem) ne).2
    exact fit.pair _ on (v false y) (v true y) (degree false y) (degree true y) w
  obtain ⟨ni,ns⟩ := class_counts s
  rw [root_live] at ni ns
  change I.card = _ at ni
  change S.card = _ at ns
  rw [root_live]
  simp only [Trial.seven,Trial.sevenTotals,Trial.tagged_record]
  change _ ≤ _ + (∑ y ∈ S, d.cost (cutRow G y)) +
    (d.penalty:ℤ)*(∑ y ∈ S, Trial.bareGap (cutRow G y) ((v false y:ℤ) + v true y))
  have i0 := idle false
  have i1 := idle true
  simp only [Bid.line,if_true,Bool.false_eq_true,if_false,sub_zero,sum_add_distrib,
    sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,ni,ns] at i0 i1 tagged
  have pos0 := positive false
  have pos1 := positive true
  rw [combine,combine] at mass
  rw [combine] at pos0 pos1
  rw [← mass,← load]
  linarith only [pos0,pos1,i0,i1,tagged]

#print axioms terminal
end
end Erdos151.Cap21.Paired
