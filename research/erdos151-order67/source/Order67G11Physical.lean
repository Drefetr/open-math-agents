import Order67G11Dual
import Order67G11RootSums
import Order67G11CoreCharge
import Order67G11SmallIndependence

/-! Specialize the weighted population bound to a graph at arbitrary order. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph Generalisation12.Luna G12
open scoped Classical

variable {n s H D j : Nat} {p : Table} {a : Dual}
  (G : SimpleGraph (Fin n)) (X : ∀ v, SharedRoot G v s)

theorem charge_bound_sum (hs : s ≤ 13) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s) :
    0 ≤ ∑ v, chargeBound s n (G.degree v) (bareDegree G v) (X v).low := by
  let F := fun v => (X v).link
  let L := fun v => strongContactFloorAt n s (G.degree v) (bareDegree G v)
  have h := contact_floor_sum_le G univ L
    (fun v _ => strongContactFloorAt_le_lambdaSum G v h4 cap hs)
  have clip : contactLambdaSum2 G univ ≤
      ∑ t ∈ clipPairs G univ, (2 * contactB G t.1 t.2 + contactU G t.1 t.2) :=
    sum_le_sum fun _ _ => contactLambda2_le _ _
  have raw := raw_all_le G F
    (fun v => (X v).tri.comap (X v).iso.toCopy.isContained) (fun v => (X v).extendsG)
  have bound : (∑ v, L v) ≤ 2 * ∑ v,
      ((G.degree v-1)*bareDegree G v +
        ((G.degree v-bareDegree G v)*(G.degree v-bareDegree G v-1)/2 - (X v).low)) := by
    refine (h.trans (clip.trans raw)).trans (Nat.mul_le_mul_left _ (sum_le_sum fun v _ => ?_))
    rw [degree_sub_bare G v,Nat.choose_two_right]
    exact Nat.add_le_add_left (Nat.sub_le_sub_left (X v).lower _) _
  unfold chargeBound
  rw [sum_sub_distrib,← mul_sum,sub_nonneg]
  simp only [Int.ofNat_eq_natCast]
  exact_mod_cast bound

private theorem core_mul {r c : Nat} (h : r = 0 ∨ 15 ≤ c) :
    15 * (r : Int) ≤ (c : Int) * r := by
  rcases h with rfl|enough
  · simp only [Nat.cast_zero,mul_zero,le_refl]
  · exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr enough) (Int.natCast_nonneg _)

theorem physical_bound (hs : s ≤ 13) (hu : p.j ≤ 100) (prev : p.Sound H D (s-1))
    (scan : scanDual p a D s n j = true)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hH : Erdos151.Order67.highCount G ≤ H) (hD : ∀ v, bareDegree G v ≤ D)
    (core : a.core = 0 ∨ 15 ≤ (univ.filter fun v => 8 ≤ G.degree v - bareDegree G v).card) :
    total a H n ≤ 2 * a.scale * scaledPotential 100 j (labelOriginal G) := by
  obtain ⟨X⟩ := (show Nonempty (∀ v, SharedRoot G v s) from
    ⟨fun v => Classical.choice (shared_root_exists G v s h4 cap)⟩)
  refine population_bound (p := p) (a := a) (j := j) (s := s) (H := H) (n := n)
    (fun v => G.degree v) (bareDegree G)
    (fun v => (X v).I.card) (fun v => (X v).low) (received (fun v => (X v).I))
    (scaledPotential 100 j (labelOriginal G)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hH
  · exact core_mul core
  · exact charge_bound_sum G X hs h4 cap
  · exact sum_received (fun v => (X v).I)
  · exact physical_deletion G X hu prev h4 hH hD
  · exact degree_identity G j
  · intro v
    have hd : G.degree v ≤ s := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
    have part := original_partition G v
    exact score_le scan hd (by omega : bareDegree G v ≤ G.degree v) (hD v) (retention_le G X v)
      (count_le G X v) (retained_ge_four (X v)) (X v).lookup (child_price G X prev h4 hH hD v).1

#print axioms charge_bound_sum
#print axioms physical_bound
end Erdos151.Order67.G11
